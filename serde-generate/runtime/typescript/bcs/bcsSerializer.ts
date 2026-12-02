/**
 * Copyright (c) Facebook, Inc. and its affiliates
 * SPDX-License-Identifier: MIT OR Apache-2.0
 */

import { BinarySerializer } from "../serde/binarySerializer.ts";

export class BcsSerializer extends BinarySerializer {
  public static readonly MAX_CONTAINER_DEPTH: number = 500;
  public static readonly MAX_LENGTH: number = 0x7fffffff; // 2 ** 31 - 1

  constructor() {
    super(BcsSerializer.MAX_CONTAINER_DEPTH);
  }

  public serializeU32AsUleb128(value: number): void {
    const valueArray = [];
    while (value >>> 7 != 0) {
      valueArray.push((value & 0x7f) | 0x80);
      value = value >>> 7;
    }
    valueArray.push(value);
    this.serialize(new Uint8Array(valueArray));
  }

  serializeLen(value: number): void {
    if (value < 0 || value > BcsSerializer.MAX_LENGTH) {
      throw new Error("Length is too large");
    }
    this.serializeU32AsUleb128(value);
  }

  public serializeVariantIndex(value: number): void {
    this.serializeU32AsUleb128(value);
  }

  /**
   * BCS requires map entries be sorted in lexicographic order.
   */
  public sortMapEntries(offsets: number[]): void {
    if (offsets.length <= 1) {
      return;
    }
    const bufferView = this.getBufferView();
    const end = this.getBufferOffset();
    const slices: Array<[number, number]> = offsets.map((start, i) => [
      start,
      i + 1 < offsets.length ? offsets[i + 1] : end,
    ]);

    slices.sort((slice1, slice2) =>
      BcsSerializer.compareBytes(bufferView, slice1, slice2),
    );

    let firstPosition = offsets[0];
    let position = firstPosition;
    const prevBufferView = bufferView.slice(firstPosition, end);
    for (const [start, stop] of slices) {
      bufferView.set(
        prevBufferView.subarray(start - firstPosition, stop - firstPosition),
        position,
      );
      position += stop - start;
    }
  }

  private static compareBytes(
    content: Uint8Array,
    [start1, end1]: [number, number],
    [start2, end2]: [number, number],
  ): number {
    const length = Math.min(end1 - start1, end2 - start2);
    for (let i = 0; i < length; i++) {
      const byte1 = content[start1 + i];
      const byte2 = content[start2 + i];
      if (byte1 !== byte2) {
        return byte1 < byte2 ? -1 : 1;
      }
    }
    return end1 - start1 - (end2 - start2);
  }
}
