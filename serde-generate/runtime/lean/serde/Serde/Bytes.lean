/-
Copyright (c) Zefchain Labs, Inc.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Serde.Int128

/-!
Little-endian reading and writing of fixed-width integers in byte arrays.

Readers do not check bounds: callers must make sure that enough bytes are available. They use
`ByteArray.get!` rather than `b[i]!`, which compiles to more efficient code.
-/

instance : Repr ByteArray where
  reprPrec b _ := "ByteArray.mk " ++ repr b.data

namespace Serde.Bytes

@[inline] def pushUInt16LE (b : ByteArray) (x : UInt16) : ByteArray :=
  (b.push x.toUInt8).push (x >>> 8).toUInt8

@[inline] def pushUInt32LE (b : ByteArray) (x : UInt32) : ByteArray :=
  (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

@[inline] def pushUInt64LE (b : ByteArray) (x : UInt64) : ByteArray :=
  pushUInt32LE (pushUInt32LE b x.toUInt32) (x >>> 32).toUInt32

@[inline] def pushUInt128LE (b : ByteArray) (x : UInt128) : ByteArray :=
  pushUInt64LE (pushUInt64LE b x.lo) x.hi

private theorem uget_bound {b : ByteArray} {pos n : Nat}
    (hb : pos + n ≤ b.size) (hlt : pos + n < 0x80000000) (k : Nat) (hk : k < n) :
    (pos.toUSize + USize.ofNat k).toNat < b.size := by
  have hsize : 0x80000000 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hpos : pos.toUSize.toNat = pos := USize.toNat_ofNat_of_lt' (by rw [USize.size]; omega)
  have hk' : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt' (by rw [USize.size]; omega)
  rw [USize.toNat_add, hpos, hk', Nat.mod_eq_of_lt (by omega)]
  omega

@[inline] def getUInt16LE (b : ByteArray) (pos : Nat) : UInt16 :=
  (b.get! pos).toUInt16 + (b.get! (pos + 1)).toUInt16 * 0x100

@[inline] def getUInt32LE (b : ByteArray) (pos : Nat) : UInt32 :=
  (b.get! pos).toUInt32 + (b.get! (pos + 1)).toUInt32 * 0x100 +
    (b.get! (pos + 2)).toUInt32 * 0x10000 + (b.get! (pos + 3)).toUInt32 * 0x1000000

@[inline] def getUInt64LE (b : ByteArray) (pos : Nat) : UInt64 :=
  (getUInt32LE b pos).toUInt64 + (getUInt32LE b (pos + 4)).toUInt64 * 0x100000000

@[inline] def getUInt128LE (b : ByteArray) (pos : Nat) : UInt128 :=
  UInt128.ofHalves (getUInt64LE b pos) (getUInt64LE b (pos + 8))

@[inline] def getUInt16LEChecked (b : ByteArray) (pos : Nat)
    (h : pos + 2 ≤ b.size) : UInt16 :=
  if hlt : pos + 2 < 0x80000000 then
    let p := pos.toUSize
    (b.uget (p + USize.ofNat 0) (uget_bound h hlt 0 (by omega))).toUInt16 +
      (b.uget (p + USize.ofNat 1) (uget_bound h hlt 1 (by omega))).toUInt16 * 0x100
  else
    getUInt16LE b pos

@[inline] def getUInt32LEChecked (b : ByteArray) (pos : Nat)
    (h : pos + 4 ≤ b.size) : UInt32 :=
  if hlt : pos + 4 < 0x80000000 then
    let p := pos.toUSize
    (b.uget (p + USize.ofNat 0) (uget_bound h hlt 0 (by omega))).toUInt32 +
      (b.uget (p + USize.ofNat 1) (uget_bound h hlt 1 (by omega))).toUInt32 * 0x100 +
      (b.uget (p + USize.ofNat 2) (uget_bound h hlt 2 (by omega))).toUInt32 * 0x10000 +
      (b.uget (p + USize.ofNat 3) (uget_bound h hlt 3 (by omega))).toUInt32 * 0x1000000
  else
    getUInt32LE b pos

@[inline] def getUInt64LEChecked (b : ByteArray) (pos : Nat)
    (h : pos + 8 ≤ b.size) : UInt64 :=
  if hlt : pos + 8 < 0x80000000 then
    let p := pos.toUSize
    let lo : UInt32 :=
      (b.uget (p + USize.ofNat 0) (uget_bound h hlt 0 (by omega))).toUInt32 +
        (b.uget (p + USize.ofNat 1) (uget_bound h hlt 1 (by omega))).toUInt32 * 0x100 +
        (b.uget (p + USize.ofNat 2) (uget_bound h hlt 2 (by omega))).toUInt32 * 0x10000 +
        (b.uget (p + USize.ofNat 3) (uget_bound h hlt 3 (by omega))).toUInt32 * 0x1000000
    let hi : UInt32 :=
      (b.uget (p + USize.ofNat 4) (uget_bound h hlt 4 (by omega))).toUInt32 +
        (b.uget (p + USize.ofNat 5) (uget_bound h hlt 5 (by omega))).toUInt32 * 0x100 +
        (b.uget (p + USize.ofNat 6) (uget_bound h hlt 6 (by omega))).toUInt32 * 0x10000 +
        (b.uget (p + USize.ofNat 7) (uget_bound h hlt 7 (by omega))).toUInt32 * 0x1000000
    lo.toUInt64 + hi.toUInt64 * 0x100000000
  else
    getUInt64LE b pos

@[inline] def getUInt128LEChecked (b : ByteArray) (pos : Nat)
    (h : pos + 16 ≤ b.size) : UInt128 :=
  UInt128.ofHalves (getUInt64LEChecked b pos (by omega)) (getUInt64LEChecked b (pos + 8) (by omega))

end Serde.Bytes
