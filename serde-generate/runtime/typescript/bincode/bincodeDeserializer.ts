/**
 * Copyright (c) Facebook, Inc. and its affiliates
 * SPDX-License-Identifier: MIT OR Apache-2.0
 */

import { BinaryDeserializer } from "../serde/binaryDeserializer.ts";

export class BincodeDeserializer extends BinaryDeserializer {
  deserializeLen(): number {
    const value = this.deserializeU64();
    if (value > BigInt(Number.MAX_SAFE_INTEGER)) {
      throw new Error("Length exceeds the maximum supported value");
    }
    return Number(value);
  }

  public deserializeVariantIndex(): number {
    return this.deserializeU32();
  }

  // Bincode doesn't require sorted map keys.
  checkThatKeySlicesAreIncreasing(
    _key1: [number, number],
    _key2: [number, number],
  ): void {
    return;
  }
}
