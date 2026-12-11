/**
 * Copyright (c) Facebook, Inc. and its affiliates
 * SPDX-License-Identifier: MIT OR Apache-2.0
 */

import type { Serializer } from "./serializer.ts";

export abstract class BinarySerializer implements Serializer {
  private static readonly BIG_64: bigint = 64n;

  private static readonly BIG_64Fs: bigint = 18446744073709551615n;

  private static readonly textEncoder = new TextEncoder();

  private bytes: Uint8Array;
  private offset: number;
  private containerDepthBudget: number;

  constructor(maxContainerDepth: number = Number.MAX_SAFE_INTEGER) {
    this.bytes = new Uint8Array(64);
    this.offset = 0;
    this.containerDepthBudget = maxContainerDepth;
  }

  public increaseContainerDepth(): void {
    if (this.containerDepthBudget === 0) {
      throw new Error("Maximum container depth exceeded");
    }
    this.containerDepthBudget -= 1;
  }

  public decreaseContainerDepth(): void {
    this.containerDepthBudget += 1;
  }

  private ensureBufferWillHandleSize(bytes: number) {
    while (this.bytes.byteLength < this.offset + bytes) {
      const newBuffer = new Uint8Array(this.bytes.byteLength * 2);
      newBuffer.set(this.bytes);
      this.bytes = newBuffer;
    }
  }

  protected serialize(values: Uint8Array) {
    this.ensureBufferWillHandleSize(values.length);
    this.bytes.set(values, this.offset);
    this.offset += values.length;
  }

  abstract serializeLen(value: number): void;

  abstract serializeVariantIndex(value: number): void;

  abstract sortMapEntries(offsets: number[]): void;

  public serializeStr(value: string): void {
    this.serializeBytes(BinarySerializer.textEncoder.encode(value));
  }

  public serializeBytes(value: Uint8Array): void {
    this.serializeLen(value.length);
    this.serialize(value);
  }

  public serializeBool(value: boolean): void {
    const byteValue = value ? 1 : 0;
    this.serialize(new Uint8Array([byteValue]));
  }

  // eslint-disable-next-line @typescript-eslint/no-unused-vars,@typescript-eslint/explicit-module-boundary-types
  public serializeUnit(_value: null): void {
    return;
  }

  private serializeWithFunction<T extends number | bigint>(
    fn: (byteOffset: number, value: T, littleEndian: boolean) => void,
    bytesLength: number,
    value: T,
  ) {
    this.ensureBufferWillHandleSize(bytesLength);
    const dv = new DataView(this.bytes.buffer, this.offset);
    fn.apply(dv, [0, value, true]);
    this.offset += bytesLength;
  }

  public serializeU8(value: number): void {
    this.serialize(new Uint8Array([value]));
  }

  public serializeU16(value: number): void {
    this.serializeWithFunction(DataView.prototype.setUint16, 2, value);
  }

  public serializeU32(value: number): void {
    this.serializeWithFunction(DataView.prototype.setUint32, 4, value);
  }

  public serializeU64(value: bigint | number): void {
    const valueAsBigInt = typeof value === "number" ? BigInt(value) : value;
    this.serializeWithFunction(
      DataView.prototype.setBigUint64,
      8,
      valueAsBigInt,
    );
  }

  public serializeU128(value: bigint | number): void {
    const valueAsBigInt = typeof value === "number" ? BigInt(value) : value;
    const low = valueAsBigInt & BinarySerializer.BIG_64Fs;
    const high = valueAsBigInt >> BinarySerializer.BIG_64;

    // write little endian number
    this.serializeU64(low);
    this.serializeU64(high);
  }

  public serializeI8(value: number): void {
    this.serializeWithFunction(DataView.prototype.setInt8, 1, value);
  }

  public serializeI16(value: number): void {
    this.serializeWithFunction(DataView.prototype.setInt16, 2, value);
  }

  public serializeI32(value: number): void {
    this.serializeWithFunction(DataView.prototype.setInt32, 4, value);
  }

  public serializeI64(value: bigint | number): void {
    const valueAsBigInt = typeof value === "number" ? BigInt(value) : value;
    this.serializeWithFunction(
      DataView.prototype.setBigInt64,
      8,
      valueAsBigInt,
    );
  }

  public serializeI128(value: bigint | number): void {
    const valueAsBigInt = typeof value === "number" ? BigInt(value) : value;
    const low = valueAsBigInt & BinarySerializer.BIG_64Fs;
    const high = valueAsBigInt >> BinarySerializer.BIG_64;

    // write little endian number
    this.serializeI64(low);
    this.serializeI64(high);
  }

  public serializeOptionTag(value: boolean): void {
    this.serializeBool(value);
  }

  public getBufferOffset(): number {
    return this.offset;
  }

  public getBufferView(): Uint8Array {
    return this.bytes.subarray(0, this.offset);
  }

  public getBytes(): Uint8Array {
    return this.bytes.slice(0, this.offset);
  }

  public serializeChar(_value: string): void {
    throw new Error("Method serializeChar not implemented.");
  }

  public serializeF32(value: number): void {
    this.serializeWithFunction(DataView.prototype.setFloat32, 4, value);
  }

  public serializeF64(value: number): void {
    this.serializeWithFunction(DataView.prototype.setFloat64, 8, value);
  }
}
