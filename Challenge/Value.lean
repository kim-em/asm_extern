/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

/-! # The exact value of a binary32

Everything here is read off the bit fields of `Float32.toBits`, so it means the same thing whatever
`Float32`'s other operations do.

In Lean's logic a `Float32` is a `Float32.Model`: a `UInt32` together with a proof that, if it
encodes a NaN, it is the one canonical NaN `0x7fc00000`. So `toBits` is injective, and
`Float32.ofBits` is the identity on every encoding that is not a NaN (and sends every NaN encoding,
of either sign, to `0x7fc00000`).
-/

@[expose] public section

namespace Challenge

/-- The value of a nonnegative binary32 with exponent field `e` and fraction field `f`:
`f · 2^-149` if `e = 0` (zero and the subnormals), and `(2^23 + f) · 2^(e - 150)` otherwise.

For `e = 255, f = 0` (the encoding of `+∞`) this is `2^128`. -/
def finiteValue (e f : Nat) : Rat :=
  if e = 0 then mkRat f (2 ^ 149) else mkRat ((2 ^ 23 + f) * 2 ^ e) (2 ^ 150)

/-- The value of the nonnegative encoding `n` (`n < 2^31`): `finiteValue` of its fields. -/
def encodingValue (n : Nat) : Rat :=
  finiteValue (n / 2 ^ 23) (n % 2 ^ 23)

end Challenge

namespace Float32

/-- The sign bit (bit 31) of `x.toBits`. -/
def signField (x : Float32) : Bool :=
  decide (2 ^ 31 ≤ x.toBits.toNat)

/-- The exponent field (bits 23 to 30) of `x.toBits`. -/
def expField (x : Float32) : Nat :=
  x.toBits.toNat / 2 ^ 23 % 2 ^ 8

/-- The fraction field (bits 0 to 22) of `x.toBits`. -/
def fracField (x : Float32) : Nat :=
  x.toBits.toNat % 2 ^ 23

/-- `x` is finite: its exponent field is not 255. (Lean's `Float32.isFinite` agrees,
`Float32.isFiniteBits_eq_isFinite`.) -/
def isFiniteBits (x : Float32) : Bool :=
  x.expField != 255

/-- `x` is a positive normal number: the sign bit is clear and the exponent field is neither 0
nor 255. -/
def isPositiveNormal (x : Float32) : Bool :=
  !x.signField && x.expField != 0 && x.expField != 255

/-- The exact value of `x`, if it is finite: `none` for the infinities and NaN, and both zeros
have value `0`. -/
def toRat? (x : Float32) : Option Rat :=
  if x.expField = 255 then none
  else
    let v := Challenge.finiteValue x.expField x.fracField
    some (if x.signField then -v else v)

/-! ## Basic facts -/

theorem toRat?_isSome_iff (x : Float32) : x.toRat?.isSome ↔ x.isFiniteBits := by
  unfold toRat? isFiniteBits
  split <;> simp_all

/-- The bit-field definition of finiteness agrees with Lean's `Float32.isFinite`. -/
theorem isFiniteBits_eq_isFinite (x : Float32) : x.isFiniteBits = x.isFinite := by
  open Float.Model in
  have key : UnpackedFloat.unpackExponent (spec := Format.binary32) x.toModel.toBits.toBitVec =
      -1#8 ↔ x.toModel.toBits.toNat / 2 ^ 23 % 2 ^ 8 = 255 := by
    rw [← BitVec.toNat_inj]
    simp [UnpackedFloat.unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [Float32.isFinite, Float32.Model.isFinite, Float32.Model.unpack,
    Float.Model.UnpackedFloat.unpack, isFiniteBits, expField, Float32.toBits]
  split
  · rename_i h
    rw [key] at h
    split <;> simp [h, Float.Model.UnpackedFloat.isFinite]
  · rename_i h
    rw [key] at h
    split
    · split <;> simp [h, Float.Model.UnpackedFloat.isFinite]
    · simp [h, Float.Model.UnpackedFloat.isFinite]

theorem isFiniteBits_of_isPositiveNormal {x : Float32} (h : x.isPositiveNormal) :
    x.isFiniteBits := by
  simp only [isPositiveNormal, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  simp [isFiniteBits, h.2]

end Float32

/-! ## Sanity checks on concrete encodings -/

namespace Challenge.Checks

example : (1 : Float32).toBits = 0x3f800000 := by decide
example : (8 : Float32).toBits = 0x41000000 := by decide
example : (-27 : Float32).toBits = 0xc1d80000 := by decide
example : (Float32.ofBits 0x7f800000).toRat? = none := by decide
example : (Float32.ofBits 0xff800000).toRat? = none := by decide
example : (Float32.ofBits 0x7fc00000).toRat? = none := by decide
-- Every NaN encoding, of either sign, is the canonical NaN.
example : (Float32.ofBits 0xffc00001).toBits = 0x7fc00000 := by decide

example : (Float32.ofBits 0x3f800000).toRat? = some 1 := by decide +kernel
example : (Float32.ofBits 0x41000000).toRat? = some 8 := by decide +kernel
example : (Float32.ofBits 0xc1d80000).toRat? = some (-27) := by decide +kernel
example : (Float32.ofBits 0x3f000000).toRat? = some (1 / 2) := by decide +kernel
example : (Float32.ofBits 0x00000000).toRat? = some 0 := by decide +kernel
example : (Float32.ofBits 0x80000000).toRat? = some 0 := by decide +kernel
-- The smallest positive subnormal, the largest subnormal, and the smallest positive normal.
example : (Float32.ofBits 0x00000001).toRat? = some (mkRat 1 (2 ^ 149)) := by decide +kernel
example : (Float32.ofBits 0x007fffff).toRat? = some (mkRat (2 ^ 23 - 1) (2 ^ 149)) := by
  decide +kernel
example : (Float32.ofBits 0x00800000).toRat? = some (mkRat 1 (2 ^ 126)) := by decide +kernel
-- The largest finite value.
example : (Float32.ofBits 0x7f7fffff).toRat? = some (((2 ^ 24 - 1) * 2 ^ 104 : Nat) : Rat) := by decide +kernel

example : (Float32.ofBits 0x3f800000).isPositiveNormal := by decide
example : (Float32.ofBits 0x00800000).isPositiveNormal := by decide
example : (Float32.ofBits 0x7f7fffff).isPositiveNormal := by decide
example : ¬ (Float32.ofBits 0x007fffff).isPositiveNormal := by decide
example : ¬ (Float32.ofBits 0x00000000).isPositiveNormal := by decide
example : ¬ (Float32.ofBits 0x7f800000).isPositiveNormal := by decide
example : ¬ (Float32.ofBits 0x7fc00000).isPositiveNormal := by decide
example : ¬ (Float32.ofBits 0xbf800000).isPositiveNormal := by decide

example : (Float32.ofBits 0x7f7fffff).isFiniteBits := by decide
example : (Float32.ofBits 0x80000001).isFiniteBits := by decide
example : ¬ (Float32.ofBits 0xff800000).isFiniteBits := by decide

end Challenge.Checks
