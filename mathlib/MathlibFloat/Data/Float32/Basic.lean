/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.Data.BinaryFloat.Basic

/-!
# The real value of a `Float32`

Lean core's `Float32` is, in the logic, a `Float32.Model`: a `UInt32` bit pattern in the IEEE 754
`binary32` format, in which every NaN is the canonical NaN `0x7fc00000`. This file reads its value
off the bits.

## Main definitions

* `Float32.toReal`: the real value of a finite `Float32` (`0` for the infinities and NaN).
* `Float32.IsFinite`, `Float32.IsPositiveNormal`: classification by the bit fields.
* `Float32.emax`: the largest exponent of a finite `Float32`, `127` (`Float32.emax_eq`).

## Main statements

* `Float32.isFinite_eq_true_iff`: `Float32.IsFinite` agrees with core's `Float32.isFinite`.
* `Float32.ofBits_toBits`, `Float32.toBits_ofBits`: `Float32.ofBits` is a left inverse of
  `Float32.toBits`, and a right inverse on the bit patterns that are not NaNs.
* `Float32.isPositiveNormal_iff`: `x` is a positive normal number iff it is finite and its value
  is at least `2 ^ (-126)`.

## Implementation notes

Everything is read off `Float32.toBits`, so it means the same whatever `Float32`'s arithmetic
operations do. Both zeros have value `0`; `toReal` is only meaningful together with `IsFinite`.
-/

@[expose] public section

open Float.Model

namespace Float32

/-- The real value of a finite `Float32`, read off its bits. Both zeros have value `0`, and the
infinities and NaN are sent to `0`. -/
noncomputable def toReal (x : Float32) : ℝ :=
  Format.binary32.toReal x.toBits.toNat

/-- `x` is finite: its biased exponent field is not all ones. -/
def IsFinite (x : Float32) : Prop :=
  Format.binary32.IsFinite x.toBits.toNat

/-- `x` is a positive normal number: its sign bit is clear, and its biased exponent field is
neither all zeros nor all ones. -/
def IsPositiveNormal (x : Float32) : Prop :=
  Format.binary32.sign x.toBits.toNat = 0 ∧ Format.binary32.IsNormal x.toBits.toNat

/-- The largest exponent of a finite `Float32`, IEEE 754's `emax` for `binary32`: the exponent
bias. The largest finite value is below `2 ^ (emax + 1)`. It is irreducible, as `Float.emax` is,
so that powers of two written with it are not evaluated. -/
@[irreducible] def emax : ℕ := Format.binary32.exponentBias

theorem emax_def : emax = Format.binary32.exponentBias := by unfold emax; rfl

theorem emax_eq : emax = 127 := by unfold emax; rfl

instance (x : Float32) : Decidable x.IsFinite := inferInstanceAs (Decidable (_ ≠ _))
instance (x : Float32) : Decidable x.IsPositiveNormal := inferInstanceAs (Decidable (_ ∧ _))

theorem isFinite_iff_bits (x : Float32) : x.IsFinite ↔ x.toBits.toNat / 2 ^ 23 % 2 ^ 8 ≠ 255 :=
  Iff.rfl

theorem isPositiveNormal_iff_bits (x : Float32) :
    x.IsPositiveNormal ↔ x.toBits.toNat < 2 ^ 31 ∧ x.toBits.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0 ∧
      x.toBits.toNat / 2 ^ 23 % 2 ^ 8 ≠ 255 := by
  have := x.toBits.toNat_lt
  simp only [IsPositiveNormal, Format.sign, Format.IsNormal, Format.biasedExp]
  norm_num
  omega

theorem IsPositiveNormal.isFinite {x : Float32} (h : x.IsPositiveNormal) : x.IsFinite :=
  h.2.2

/-- `Float32.IsFinite` agrees with core's `Float32.isFinite`. -/
theorem isFinite_eq_true_iff (x : Float32) : x.isFinite = true ↔ x.IsFinite := by
  have key : UnpackedFloat.unpackExponent (spec := Format.binary32) x.toModel.toBits.toBitVec =
      -1#8 ↔ x.toModel.toBits.toNat / 2 ^ 23 % 2 ^ 8 = 255 := by
    rw [← BitVec.toNat_inj]
    simp [UnpackedFloat.unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [isFinite_iff_bits]
  simp only [Float32.isFinite, Float32.Model.isFinite, Float32.Model.unpack,
    UnpackedFloat.unpack, Float32.toBits]
  split
  · rename_i h
    rw [key] at h
    norm_num at h
    split <;> simp [h, UnpackedFloat.isFinite]
  · rename_i h
    rw [key] at h
    norm_num at h
    split
    · split <;> simp [h, UnpackedFloat.isFinite]
    · simp [h, UnpackedFloat.isFinite]

/-! ### Bits -/

open UnpackedFloat in
private theorem toNat_packComponents (s : Sign) (e : BitVec 8) (m : BitVec 23) :
    (packComponents Format.binary32 s e m).toNat =
      s.toBitVec.toNat * 2 ^ 31 + e.toNat * 2 ^ 23 + m.toNat := by
  simp only [packComponents, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt, ← Nat.shiftLeft_add_eq_or_of_lt]
  · simp only [Nat.shiftLeft_eq]; ring
  · exact e.isLt
  · simpa using m.isLt

open UnpackedFloat in
/-- Unpacking and packing a `binary32` bit pattern that is not a NaN gives it back. -/
private theorem pack_unpack (v : BitVec 32)
    (h : ¬ (v.toNat / 2 ^ 23 % 2 ^ 8 = 255 ∧ v.toNat % 2 ^ 23 ≠ 0)) :
    UnpackedFloat.pack Format.binary32 (UnpackedFloat.unpack Format.binary32 v) = v := by
  have hs : ∀ b : BitVec 1, (Sign.ofBitVec b).toBitVec = b := by decide
  have hE : (unpackExponent (spec := Format.binary32) v).toNat = v.toNat / 2 ^ 23 % 2 ^ 8 := by
    simp [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hM : (unpackMantissa (spec := Format.binary32) v).toNat = v.toNat % 2 ^ 23 := by
    simp [unpackMantissa, BitVec.extractLsb'_toNat]
  have hS : (unpackSign (spec := Format.binary32) v).toNat = v.toNat / 2 ^ 31 % 2 := by
    simp [unpackSign, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hv : v.toNat < 2 ^ 32 := v.isLt
  have hbias : Format.binary32.exponentBias = 127 := rfl
  have hmb : Format.binary32.mantissaBits = 24 := rfl
  have hm23 : v.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  apply BitVec.eq_of_toNat_eq
  simp only [UnpackedFloat.unpack]
  split_ifs with h1 h2 h3 h4
  · replace h1 := congrArg BitVec.toNat h1
    replace h2 := congrArg BitVec.toNat h2
    simp only [hE, hM, BitVec.toNat_neg, BitVec.toNat_ofNat] at h1 h2
    simp only [UnpackedFloat.pack, packedInfinity, toNat_packComponents, hs, hS]
    simp; omega
  · simp only [← BitVec.toNat_inj, hE, hM, BitVec.toNat_neg, BitVec.toNat_ofNat] at h1 h2
    omega
  · replace h3 := congrArg BitVec.toNat h3
    replace h4 := congrArg BitVec.toNat h4
    simp only [hE, hM, BitVec.toNat_ofNat] at h3 h4
    simp only [UnpackedFloat.pack, packedZero, toNat_packComponents, hs, hS]
    simp; omega
  · simp only [← BitVec.toNat_inj, hE, hM, BitVec.toNat_neg, BitVec.toNat_ofNat] at h1 h3 h4
    have hlog : (v.toNat % 2 ^ 23).log2 < 23 := (Nat.log2_lt (by omega)).2 hm23
    simp only [UnpackedFloat.pack, hbias, hmb, hM, hE]
    split_ifs
    · omega
    · omega
    · rw [toNat_packComponents, hs, hS]; simp; omega
  · simp only [← BitVec.toNat_inj, hE, BitVec.toNat_neg, BitVec.toNat_ofNat] at h1 h3
    have hn : (1#1 ++ unpackMantissa (spec := Format.binary32) v).toNat =
        2 ^ 23 + v.toNat % 2 ^ 23 := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [hM]; exact hm23), hM]
      simp [Nat.shiftLeft_eq]
    have hlog : (2 ^ 23 + v.toNat % 2 ^ 23).log2 = 23 := by
      rw [Nat.log2_eq_iff (by omega)]; omega
    simp only [UnpackedFloat.pack, hbias, hmb, hn, hlog, hE]
    split_ifs
    · omega
    · rw [toNat_packComponents, hs, hS]; simp; omega

/-- `Float32.ofBits` is the identity on bit patterns that are not NaNs. (Every NaN bit pattern
is sent to the canonical NaN.) -/
theorem toBits_ofBits (b : UInt32) (h : ¬ Format.binary32.IsNaN b.toNat) :
    (Float32.ofBits b).toBits = b := by
  apply UInt32.toBitVec_inj.1
  simp only [Float32.ofBits, Float32.toBits, Float32.Model.ofBits, Float32.Model.pack,
    UInt32.toBitVec_ofBitVec]
  refine pack_unpack _ ?_
  simpa [Format.IsNaN, Format.biasedExp, Format.trailingSig] using h

theorem toBits_injective : Function.Injective Float32.toBits := by
  rintro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ h
  cases h
  rfl

theorem toBits_inj {x y : Float32} : x.toBits = y.toBits ↔ x = y :=
  toBits_injective.eq_iff

@[simp]
theorem ofBits_toBits (x : Float32) : Float32.ofBits x.toBits = x := by
  apply toBits_injective
  by_cases h : Format.binary32.IsNaN x.toBits.toNat
  · obtain ⟨⟨b, hb⟩⟩ := x
    have hE : UnpackedFloat.unpackExponent (spec := Format.binary32) b.toBitVec = -1#8 := by
      rw [← BitVec.toNat_inj]
      simpa [UnpackedFloat.unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Format.IsNaN, Format.biasedExp, Float32.toBits] using h.1
    have hM : UnpackedFloat.unpackMantissa (spec := Format.binary32) b.toBitVec ≠ 0#23 := by
      rw [ne_eq, ← BitVec.toNat_inj]
      simpa [UnpackedFloat.unpackMantissa, BitVec.extractLsb'_toNat, Format.IsNaN,
        Format.trailingSig, Float32.toBits] using h.2
    apply UInt32.toBitVec_inj.1
    simp only [Float32.ofBits, Float32.toBits, Float32.Model.ofBits, Float32.Model.pack,
      UInt32.toBitVec_ofBitVec, UnpackedFloat.unpack, hE, hM, ↓reduceIte]
    exact (hb.eq_packedNaN hE hM).symm
  · exact toBits_ofBits _ h

/-! ### Values -/

@[simp]
theorem toReal_zero : (0 : Float32).toReal = 0 := by
  rw [toReal, show (0 : Float32).toBits = 0 by decide]
  norm_num [Format.toReal, Format.IsFinite, Format.absValue, Format.biasedExp,
    Format.trailingSig, Format.sign, Format.exponentBias]

@[simp]
theorem toReal_one : (1 : Float32).toReal = 1 := by
  rw [toReal, show (1 : Float32).toBits = 0x3f800000 by decide]
  norm_num [Format.toReal, Format.IsFinite, Format.absValue, Format.biasedExp,
    Format.trailingSig, Format.sign, Format.exponentBias]

theorem toReal_of_isPositiveNormal {x : Float32} (h : x.IsPositiveNormal) :
    x.toReal = Format.binary32.absValue x.toBits.toNat :=
  Format.toReal_of_sign_eq_zero h.isFinite h.1

/-- A positive normal `Float32` has a positive value. -/
theorem IsPositiveNormal.toReal_pos {x : Float32} (h : x.IsPositiveNormal) : 0 < x.toReal := by
  rw [toReal_of_isPositiveNormal h]
  exact (zpow_pos (by norm_num) _).trans_le (Format.two_zpow_le_absValue h.2.1)

/-- `x` is a positive normal number iff it is finite with value at least `2 ^ (-126)`, the
smallest positive normal value. -/
theorem isPositiveNormal_iff (x : Float32) :
    x.IsPositiveNormal ↔ x.IsFinite ∧ (2 : ℝ) ^ (-126 : ℤ) ≤ x.toReal := by
  have hb : (1 - Format.binary32.exponentBias : ℤ) = -126 := rfl
  refine ⟨fun h => ⟨h.isFinite, ?_⟩, fun ⟨hf, hle⟩ => ?_⟩
  · rw [toReal_of_isPositiveNormal h, ← hb]
    exact Format.two_zpow_le_absValue h.2.1
  · have hpos : (0 : ℝ) < 2 ^ (-126 : ℤ) := zpow_pos (by norm_num) _
    have hs : Format.binary32.sign x.toBits.toNat = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Format.sign_le_one (F := Format.binary32)
        x.toBits.toNat) with h | h
      · exact h
      · have := Format.absValue_nonneg (F := Format.binary32) x.toBits.toNat
        rw [toReal, Format.toReal_of_sign_eq_one hf h] at hle
        linarith
    refine ⟨hs, fun he => ?_, hf⟩
    have := Format.absValue_lt_two_zpow (F := Format.binary32) he
    rw [toReal, Format.toReal_of_sign_eq_zero hf hs, ← hb] at hle
    linarith

end Float32
