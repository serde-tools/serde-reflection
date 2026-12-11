/**
 * Copyright (c) Facebook, Inc. and its affiliates
 * SPDX-License-Identifier: MIT OR Apache-2.0
 */

import type { Deserializer } from "./deserializer.ts";

export abstract class BinaryDeserializer implements Deserializer {
  private static readonly BIG_64: bigint = 64n;
  private static readonly textDecoder = new TextDecoder(undefined, {
    fatal: true,
    ignoreBOM: true,
  });
  public bytes: Uint8Array;
  public offset: number;
  private containerDepthBudget: number;

  constructor(
    data: Uint8Array,
    maxContainerDepth: number = Number.MAX_SAFE_INTEGER,
  ) {
    // copies data to prevent outside mutation of buffer.
    this.bytes = data.slice();
    this.offset = 0;
    this.containerDepthBudget = maxContainerDepth;
  }

  public increaseContainerDepth(): void {
    if (this.containerDepthBudget === 0) {
      throw new Error("Exceeded maximum container depth");
    }
    this.containerDepthBudget -= 1;
  }

  public decreaseContainerDepth(): void {
    this.containerDepthBudget += 1;
  }

  private read(length: number): Uint8Array {
    if (length < 0 || this.offset + length > this.bytes.byteLength) {
      throw new Error("Input buffer is too small");
    }
    const bytes = this.bytes.slice(this.offset, this.offset + length);
    this.offset += length;
    return bytes;
  }

  abstract deserializeLen(): number;

  abstract deserializeVariantIndex(): number;

  abstract checkThatKeySlicesAreIncreasing(
    key1: [number, number],
    key2: [number, number],
  ): void;

  public deserializeStr(): string {
    const value = this.deserializeBytes();
    try {
      return BinaryDeserializer.textDecoder.decode(value);
    } catch {
      throw new Error("Invalid UTF-8 string");
    }
  }

  public deserializeBytes(): Uint8Array {
    const len = this.deserializeLen();
    if (len < 0) {
      throw new Error("Length of a bytes array can't be negative");
    }
    return this.read(len);
  }

  public deserializeBool(): boolean {
    switch (this.read(1)[0]) {
      case 0:
        return false;
      case 1:
        return true;
      default:
        throw new Error("Invalid boolean value");
    }
  }

  public deserializeUnit(): null {
    return null;
  }

  public deserializeU8(): number {
    return this.read(1)[0];
  }

  public deserializeU16(): number {
    return new DataView(this.read(2).buffer).getUint16(0, true);
  }

  public deserializeU32(): number {
    return new DataView(this.read(4).buffer).getUint32(0, true);
  }

  public deserializeU64(): bigint {
    return new DataView(this.read(8).buffer).getBigUint64(0, true);
  }

  public deserializeU128(): bigint {
    const low = this.deserializeU64();
    const high = this.deserializeU64();

    // combine the two 64-bit values and return (little endian)
    return (high << BinaryDeserializer.BIG_64) | low;
  }

  public deserializeI8(): number {
    return new DataView(this.read(1).buffer).getInt8(0);
  }

  public deserializeI16(): number {
    return new DataView(this.read(2).buffer).getInt16(0, true);
  }

  public deserializeI32(): number {
    return new DataView(this.read(4).buffer).getInt32(0, true);
  }

  public deserializeI64(): bigint {
    return new DataView(this.read(8).buffer).getBigInt64(0, true);
  }

  public deserializeI128(): bigint {
    const low = this.deserializeU64(); // sign bit is in the high word
    const high = this.deserializeI64();

    // combine the two 64-bit values and return (little endian)
    return (high << BinaryDeserializer.BIG_64) | low;
  }

  public deserializeOptionTag(): boolean {
    return this.deserializeBool();
  }

  public getBufferOffset(): number {
    return this.offset;
  }

  public deserializeChar(): string {
    throw new Error("Method deserializeChar not implemented.");
  }

  public deserializeF32(): number {
    return new DataView(this.read(4).buffer).getFloat32(0, true);
  }

  public deserializeF64(): number {
    return new DataView(this.read(8).buffer).getFloat64(0, true);
  }
}
