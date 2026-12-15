/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.Data.BinaryFloat.Basic

/-!
# The real value of a `Float`

Lean core's `Float` is, in the logic, a `Float.Model`: a `UInt64` bit pattern in the IEEE 754
`binary64` format, in which every NaN is the canonical NaN `0x7ff8000000000000`. This file reads
its value off the bits. It is the binary64 counterpart of `MathlibFloat.Data.Float32.Basic`.

## Main definitions

* `Float.toReal`: the real value of a finite `Float` (`0` for the infinities and NaN).
* `Float.IsFinite`, `Float.IsPositiveNormal`: classification by the bit fields.
* `Float.emax`: the largest exponent of a finite `Float`, `1023` (`Float.emax_eq`).

## Main statements

* `Float.isFinite_eq_true_iff`: `Float.IsFinite` agrees with core's `Float.isFinite`.
* `Float.ofBits_toBits`, `Float.toBits_ofBits`: `Float.ofBits` is a left inverse of
  `Float.toBits`, and a right inverse on the bit patterns that are not NaNs.
* `Float.isPositiveNormal_iff`: `x` is a positive normal number iff it is finite and its value
  is at least `2 ^ (1 - emax)`, that is `2 ^ (-1022)`.

## Implementation notes

Everything is read off `Float.toBits`, so it means the same whatever `Float`'s arithmetic
operations do. Both zeros have value `0`; `toReal` is only meaningful together with `IsFinite`.

The powers of two at the ends of `Float`'s range are written with `Float.emax` in the exponent,
as `2 ^ (1 - emax : ℤ)` or `2 ^ (emax + 1)`. Their literal forms, such as `2 ^ 1024`, have
exponents above `exponentiation.threshold`, and reducing a comparison `r < 2 ^ n` of real numbers
to weak head normal form (as elaborating `h` against the type of `h` can) evaluates the power,
which exceeds `maxRecDepth` already for `n = 100`. `Float.emax` is irreducible, so that the power
stays unevaluated; `Float.emax_eq` evaluates it where that is wanted.
-/

@[expose] public section

open Float.Model

namespace Float

/-- The real value of a finite `Float`, read off its bits. Both zeros have value `0`, and the
infinities and NaN are sent to `0`. -/
noncomputable def toReal (x : Float) : ℝ :=
  Format.binary64.toReal x.toBits.toNat

/-- `x` is finite: its biased exponent field is not all ones. -/
def IsFinite (x : Float) : Prop :=
  Format.binary64.IsFinite x.toBits.toNat

/-- `x` is a positive normal number: its sign bit is clear, and its biased exponent field is
neither all zeros nor all ones. -/
def IsPositiveNormal (x : Float) : Prop :=
  Format.binary64.sign x.toBits.toNat = 0 ∧ Format.binary64.IsNormal x.toBits.toNat

/-- The largest exponent of a finite `Float`, IEEE 754's `emax` for `binary64`: the exponent
bias. The largest finite value is below `2 ^ (emax + 1)`, and the smallest positive normal value
is `2 ^ (1 - emax)`. It is irreducible, so that these powers are not evaluated (see the
implementation notes). -/
@[irreducible] def emax : ℕ := Format.binary64.exponentBias

theorem emax_def : emax = Format.binary64.exponentBias := by unfold emax; rfl

theorem emax_eq : emax = 1023 := by unfold emax; rfl

instance (x : Float) : Decidable x.IsFinite := inferInstanceAs (Decidable (_ ≠ _))
instance (x : Float) : Decidable x.IsPositiveNormal := inferInstanceAs (Decidable (_ ∧ _))

theorem isFinite_iff_bits (x : Float) : x.IsFinite ↔ x.toBits.toNat / 2 ^ 52 % 2 ^ 11 ≠ 2047 :=
  Iff.rfl

theorem isPositiveNormal_iff_bits (x : Float) :
    x.IsPositiveNormal ↔ x.toBits.toNat < 2 ^ 63 ∧ x.toBits.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0 ∧
      x.toBits.toNat / 2 ^ 52 % 2 ^ 11 ≠ 2047 := by
  have := x.toBits.toNat_lt
  simp only [IsPositiveNormal, Format.sign, Format.IsNormal, Format.biasedExp]
  norm_num
  omega

theorem IsPositiveNormal.isFinite {x : Float} (h : x.IsPositiveNormal) : x.IsFinite :=
  h.2.2

/-- `Float.IsFinite` agrees with core's `Float.isFinite`. -/
theorem isFinite_eq_true_iff (x : Float) : x.isFinite = true ↔ x.IsFinite := by
  have key : UnpackedFloat.unpackExponent (spec := Format.binary64) x.toModel.toBits.toBitVec =
      -1#11 ↔ x.toModel.toBits.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := by
    rw [← BitVec.toNat_inj]
    simp [UnpackedFloat.unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [isFinite_iff_bits]
  simp only [Float.isFinite, Float.Model.isFinite, Float.Model.unpack,
    UnpackedFloat.unpack, Float.toBits]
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
private theorem toNat_packComponents (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    (packComponents Format.binary64 s e m).toNat =
      s.toBitVec.toNat * 2 ^ 63 + e.toNat * 2 ^ 52 + m.toNat := by
  simp only [packComponents, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt, ← Nat.shiftLeft_add_eq_or_of_lt]
  · simp only [Nat.shiftLeft_eq]; ring
  · exact e.isLt
  · simpa using m.isLt

open UnpackedFloat in
/-- Unpacking and packing a `binary64` bit pattern that is not a NaN gives it back. -/
private theorem pack_unpack (v : BitVec 64)
    (h : ¬ (v.toNat / 2 ^ 52 % 2 ^ 11 = 2047 ∧ v.toNat % 2 ^ 52 ≠ 0)) :
    UnpackedFloat.pack Format.binary64 (UnpackedFloat.unpack Format.binary64 v) = v := by
  have hs : ∀ b : BitVec 1, (Sign.ofBitVec b).toBitVec = b := by decide
  have hE : (unpackExponent (spec := Format.binary64) v).toNat = v.toNat / 2 ^ 52 % 2 ^ 11 := by
    simp [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hM : (unpackMantissa (spec := Format.binary64) v).toNat = v.toNat % 2 ^ 52 := by
    simp [unpackMantissa, BitVec.extractLsb'_toNat]
  have hS : (unpackSign (spec := Format.binary64) v).toNat = v.toNat / 2 ^ 63 % 2 := by
    simp [unpackSign, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  have hbias : Format.binary64.exponentBias = 1023 := rfl
  have hmb : Format.binary64.mantissaBits = 53 := rfl
  have hm52 : v.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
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
    have hlog : (v.toNat % 2 ^ 52).log2 < 52 := (Nat.log2_lt (by omega)).2 hm52
    simp only [UnpackedFloat.pack, hbias, hmb, hM, hE]
    split_ifs
    · omega
    · omega
    · rw [toNat_packComponents, hs, hS]; simp; omega
  · simp only [← BitVec.toNat_inj, hE, BitVec.toNat_neg, BitVec.toNat_ofNat] at h1 h3
    have hn : (1#1 ++ unpackMantissa (spec := Format.binary64) v).toNat =
        2 ^ 52 + v.toNat % 2 ^ 52 := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [hM]; exact hm52), hM]
      simp [Nat.shiftLeft_eq]
    have hlog : (2 ^ 52 + v.toNat % 2 ^ 52).log2 = 52 := by
      rw [Nat.log2_eq_iff (by omega)]; omega
    simp only [UnpackedFloat.pack, hbias, hmb, hn, hlog, hE]
    split_ifs
    · omega
    · rw [toNat_packComponents, hs, hS]; simp; omega

/-- `Float.ofBits` is the identity on bit patterns that are not NaNs. (Every NaN bit pattern
is sent to the canonical NaN.) -/
theorem toBits_ofBits (b : UInt64) (h : ¬ Format.binary64.IsNaN b.toNat) :
    (Float.ofBits b).toBits = b := by
  apply UInt64.toBitVec_inj.1
  simp only [Float.ofBits, Float.toBits, Float.Model.ofBits, Float.Model.pack,
    UInt64.toBitVec_ofBitVec]
  refine pack_unpack _ ?_
  simpa [Format.IsNaN, Format.biasedExp, Format.trailingSig] using h

theorem toBits_injective : Function.Injective Float.toBits := by
  rintro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ h
  cases h
  rfl

theorem toBits_inj {x y : Float} : x.toBits = y.toBits ↔ x = y :=
  toBits_injective.eq_iff

@[simp]
theorem ofBits_toBits (x : Float) : Float.ofBits x.toBits = x := by
  apply toBits_injective
  by_cases h : Format.binary64.IsNaN x.toBits.toNat
  · obtain ⟨⟨b, hb⟩⟩ := x
    have hE : UnpackedFloat.unpackExponent (spec := Format.binary64) b.toBitVec = -1#11 := by
      rw [← BitVec.toNat_inj]
      simpa [UnpackedFloat.unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Format.IsNaN, Format.biasedExp, Float.toBits] using h.1
    have hM : UnpackedFloat.unpackMantissa (spec := Format.binary64) b.toBitVec ≠ 0#52 := by
      rw [ne_eq, ← BitVec.toNat_inj]
      simpa [UnpackedFloat.unpackMantissa, BitVec.extractLsb'_toNat, Format.IsNaN,
        Format.trailingSig, Float.toBits] using h.2
    apply UInt64.toBitVec_inj.1
    simp only [Float.ofBits, Float.toBits, Float.Model.ofBits, Float.Model.pack,
      UInt64.toBitVec_ofBitVec, UnpackedFloat.unpack, hE, hM, ↓reduceIte]
    exact (hb.eq_packedNaN hE hM).symm
  · exact toBits_ofBits _ h

/-! ### Values -/

@[simp]
theorem toReal_zero : (0 : Float).toReal = 0 := by
  rw [toReal, show (0 : Float).toBits = 0 by decide]
  norm_num [Format.toReal, Format.IsFinite, Format.absValue, Format.biasedExp,
    Format.trailingSig, Format.sign, Format.exponentBias]

@[simp]
theorem toReal_one : (1 : Float).toReal = 1 := by
  rw [toReal, show (1 : Float).toBits = 0x3ff0000000000000 by decide]
  norm_num [Format.toReal, Format.IsFinite, Format.absValue, Format.biasedExp,
    Format.trailingSig, Format.sign, Format.exponentBias]

theorem toReal_of_isPositiveNormal {x : Float} (h : x.IsPositiveNormal) :
    x.toReal = Format.binary64.absValue x.toBits.toNat :=
  Format.toReal_of_sign_eq_zero h.isFinite h.1

/-- A positive normal `Float` has a positive value. -/
theorem IsPositiveNormal.toReal_pos {x : Float} (h : x.IsPositiveNormal) : 0 < x.toReal := by
  rw [toReal_of_isPositiveNormal h]
  exact (zpow_pos (by norm_num) _).trans_le (Format.two_zpow_le_absValue h.2.1)

/-- `x` is a positive normal number iff it is finite with value at least `2 ^ (1 - emax)`
(`2 ^ (-1022)`), the smallest positive normal value. -/
theorem isPositiveNormal_iff (x : Float) :
    x.IsPositiveNormal ↔ x.IsFinite ∧ (2 : ℝ) ^ (1 - emax : ℤ) ≤ x.toReal := by
  have hb : (1 - Format.binary64.exponentBias : ℤ) = 1 - emax := by rw [emax_def]
  refine ⟨fun h => ⟨h.isFinite, ?_⟩, fun ⟨hf, hle⟩ => ?_⟩
  · rw [toReal_of_isPositiveNormal h, ← hb]
    exact Format.two_zpow_le_absValue h.2.1
  · have hpos : (0 : ℝ) < 2 ^ (1 - emax : ℤ) := zpow_pos (by norm_num) _
    have hs : Format.binary64.sign x.toBits.toNat = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Format.sign_le_one (F := Format.binary64)
        x.toBits.toNat) with h | h
      · exact h
      · have := Format.absValue_nonneg (F := Format.binary64) x.toBits.toNat
        rw [toReal, Format.toReal_of_sign_eq_one hf h] at hle
        linarith
    refine ⟨hs, fun he => ?_, hf⟩
    have := Format.absValue_lt_two_zpow (F := Format.binary64) he
    rw [toReal, Format.toReal_of_sign_eq_zero hf hs, ← hb] at hle
    linarith

end Float
