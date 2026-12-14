/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.Data.BinaryFloat.Round
public import MathlibFloat.Data.Float32.Basic

/-!
# Rounding a real number to the nearest `Float32`

## Main definitions

* `Real.toNearestFloat32`: a real number rounded to nearest `binary32`, ties to even (IEEE 754
  `roundTiesToEven`), overflowing to `±∞`.

## Main statements

* `Real.toBits_toNearestFloat32`: the bits of `r.toNearestFloat32` are
  `r.toNearest Float.Model.Format.binary32`.
* `Real.toNearestFloat32_toReal`: every finite `Float32` other than `-0` is the rounding of its
  value.
* `Real.toReal_toNearestFloat32_le`: rounding is monotone where the results are finite.
* `Real.toNearestFloat32_isFinite_iff`: `r.toNearestFloat32` is finite iff
  `|r| < 2 ^ 128 - 2 ^ 103`.
* `Real.toNearestFloat32_zero`, `Real.toNearestFloat32_one`: two values.

## Implementation notes

The result is never a NaN. A negative real that rounds to zero gives `-0`, and `0` gives `+0`.
-/

@[expose] public section

open Float.Model

namespace Real

/-- The real number `r` rounded to the nearest `Float32`, ties to even (IEEE 754
`roundTiesToEven`), overflowing to `±∞`. A negative `r` that rounds to zero gives `-0`. -/
noncomputable def toNearestFloat32 (r : ℝ) : Float32 :=
  Float32.ofBits (UInt32.ofNat (Real.toNearest Format.binary32 r))

theorem toNearest_binary32_lt (r : ℝ) : Real.toNearest Format.binary32 r < 2 ^ 32 := by
  have h₁ := Real.toNearestAbs_lt (F := Format.binary32) (-r)
  have h₂ := Real.toNearestAbs_lt (F := Format.binary32) r
  have h : (2 : ℕ) ^ (Format.binary32.exponentBits + Format.binary32.mantissaBitsWithoutImplicit)
      = 2 ^ 31 := rfl
  rw [h] at h₁ h₂
  unfold Real.toNearest
  split_ifs
  · rw [h]; omega
  · omega

@[simp]
theorem toBits_toNearestFloat32 (r : ℝ) :
    (toNearestFloat32 r).toBits.toNat = Real.toNearest Format.binary32 r := by
  have hlt := toNearest_binary32_lt r
  have hnan :
      ¬ Format.binary32.IsNaN (UInt32.ofNat (Real.toNearest Format.binary32 r)).toNat := by
    rw [UInt32.toNat_ofNat_of_lt' hlt]
    exact Format.not_isNaN_toNearest r
  rw [toNearestFloat32, Float32.toBits_ofBits _ hnan, UInt32.toNat_ofNat_of_lt' hlt]

theorem toReal_toNearestFloat32 (r : ℝ) :
    (toNearestFloat32 r).toReal = Format.binary32.toReal (Real.toNearest Format.binary32 r) := by
  rw [Float32.toReal, toBits_toNearestFloat32]

theorem isFinite_toNearestFloat32_iff' (r : ℝ) :
    (toNearestFloat32 r).IsFinite ↔ Format.binary32.IsFinite (Real.toNearest Format.binary32 r) :=
  by rw [Float32.IsFinite, toBits_toNearestFloat32]

/-- `toNearestFloat32 r` is finite iff `|r| < 2 ^ 128 - 2 ^ 103`, the midpoint between the
largest finite `Float32` value `2 ^ 128 - 2 ^ 104` and `2 ^ 128`. -/
theorem toNearestFloat32_isFinite_iff (r : ℝ) :
    (toNearestFloat32 r).IsFinite ↔ |r| < 2 ^ 128 - 2 ^ 103 := by
  rw [isFinite_toNearestFloat32_iff', Format.isFinite_toNearest_iff,
    Real.toNearestAbs_lt_infEnc_iff]
  have h₁ : Format.binary32.absValue (Format.binary32.infEnc - 1) = 2 ^ 128 - 2 ^ 104 := by
    norm_num [Format.absValue, Format.infEnc, Format.biasedExp, Format.trailingSig,
      Format.exponentBias]
  have h₂ : Format.binary32.absValue Format.binary32.infEnc = 2 ^ 128 := by
    norm_num [Format.absValue, Format.infEnc, Format.biasedExp, Format.trailingSig,
      Format.exponentBias]
  rw [h₁, h₂]
  norm_num

/-- Every finite `Float32` other than `-0` is the rounding of its own value. -/
theorem toNearestFloat32_toReal {x : Float32} (hx : x.IsFinite) (h0 : x.toBits ≠ 0x80000000) :
    toNearestFloat32 x.toReal = x := by
  apply Float32.toBits_injective
  apply UInt32.toNat_inj.1
  rw [toBits_toNearestFloat32, Float32.toReal, Real.toNearest_toReal x.toBits.toNat_lt hx]
  intro h
  exact h0 (UInt32.toNat_inj.1 h)

@[simp]
theorem toNearestFloat32_zero : toNearestFloat32 0 = 0 := by
  rw [← Float32.toReal_zero, toNearestFloat32_toReal (by decide) (by decide)]

@[simp]
theorem toNearestFloat32_one : toNearestFloat32 1 = 1 := by
  rw [← Float32.toReal_one, toNearestFloat32_toReal (by decide) (by decide)]

/-- Rounding is monotone: if `r ≤ s` and both round to finite numbers, then the rounding of `r`
is at most that of `s`. -/
theorem toReal_toNearestFloat32_le {r s : ℝ} (h : r ≤ s) (hr : (toNearestFloat32 r).IsFinite)
    (hs : (toNearestFloat32 s).IsFinite) :
    (toNearestFloat32 r).toReal ≤ (toNearestFloat32 s).toReal := by
  rw [isFinite_toNearestFloat32_iff'] at hr hs
  rw [toReal_toNearestFloat32, toReal_toNearestFloat32]
  exact Format.toReal_toNearest_le h hr hs

end Real

end
