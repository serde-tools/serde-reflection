/**
 * Copyright (c) Facebook, Inc. and its affiliates
 * SPDX-License-Identifier: MIT OR Apache-2.0
 */

import { BinaryDeserializer } from "../serde/binaryDeserializer.ts";
import { BcsSerializer } from "./bcsSerializer.ts";

export class BcsDeserializer extends BinaryDeserializer {
  private static readonly MAX_UINT_32 = 0xffffffff;

  constructor(data: Uint8Array) {
    super(data, BcsSerializer.MAX_CONTAINER_DEPTH);
  }

  public deserializeUleb128AsU32(): number {
    let value = 0;
    for (let shift = 0; shift < 32; shift += 7) {
      const x = this.deserializeU8();
      const digit = x & 0x7f;
      value += digit * 2 ** shift;
      if (value > BcsDeserializer.MAX_UINT_32) {
        throw new Error("Overflow while parsing uleb128-encoded uint32 value");
      }
      if (digit == x) {
        if (shift > 0 && digit == 0) {
          throw new Error("Invalid uleb128 number (unexpected zero digit)");
        }
        return value;
      }
    }
    throw new Error("Overflow while parsing uleb128-encoded uint32 value");
  }

  deserializeLen(): number {
    const value = this.deserializeUleb128AsU32();
    if (value > BcsSerializer.MAX_LENGTH) {
      throw new Error("Length exceeds the maximum supported value");
    }
    return value;
  }

  public deserializeVariantIndex(): number {
    return this.deserializeUleb128AsU32();
  }

  public checkThatKeySlicesAreIncreasing(
    [start1, end1]: [number, number],
    [start2, end2]: [number, number],
  ): void {
    const bytes = this.bytes;
    const length = Math.min(end1 - start1, end2 - start2);
    let order = 0;
    for (let i = 0; i < length; i++) {
      const byte1 = bytes[start1 + i];
      const byte2 = bytes[start2 + i];
      if (byte1 !== byte2) {
        order = byte1 < byte2 ? -1 : 1;
        break;
      }
    }
    if (order === 0) {
      // `key1` is a strict prefix of `key2`.
      order = end1 - start1 - (end2 - start2);
    }
    if (order >= 0) {
      throw new Error(
        "Error while decoding map: keys are not serialized in the expected order",
      );
    }
  }
}
