/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.Data.BinaryFloat.Round
public import MathlibFloat.Data.Float.Basic

/-!
# Rounding a real number to the nearest `Float`

## Main definitions

* `Real.toNearestFloat`: a real number rounded to nearest `binary64`, ties to even (IEEE 754
  `roundTiesToEven`), overflowing to `±∞`.

## Main statements

* `Real.toBits_toNearestFloat`: the bits of `r.toNearestFloat` are
  `r.toNearest Float.Model.Format.binary64`.
* `Real.toNearestFloat_toReal`: every finite `Float` other than `-0` is the rounding of its
  value.
* `Real.toReal_toNearestFloat_le`: rounding is monotone where the results are finite.
* `Real.toNearestFloat_isFinite_iff`: `r.toNearestFloat` is finite iff
  `|r| < 2 ^ (emax + 1) - 2 ^ (emax - 53)`, that is `2 ^ 1024 - 2 ^ 970`.
* `Real.toNearestFloat_zero`, `Real.toNearestFloat_one`: two values.

## Implementation notes

The result is never a NaN. A negative real that rounds to zero gives `-0`, and `0` gives `+0`.
-/

@[expose] public section

open Float.Model

namespace Real

/-- The real number `r` rounded to the nearest `Float`, ties to even (IEEE 754
`roundTiesToEven`), overflowing to `±∞`. A negative `r` that rounds to zero gives `-0`. -/
noncomputable def toNearestFloat (r : ℝ) : Float :=
  Float.ofBits (UInt64.ofNat (Real.toNearest Format.binary64 r))

theorem toNearest_binary64_lt (r : ℝ) : Real.toNearest Format.binary64 r < 2 ^ 64 := by
  have h₁ := Real.toNearestAbs_lt (F := Format.binary64) (-r)
  have h₂ := Real.toNearestAbs_lt (F := Format.binary64) r
  have h : (2 : ℕ) ^ (Format.binary64.exponentBits + Format.binary64.mantissaBitsWithoutImplicit)
      = 2 ^ 63 := rfl
  rw [h] at h₁ h₂
  unfold Real.toNearest
  split_ifs
  · rw [h]; omega
  · omega

@[simp]
theorem toBits_toNearestFloat (r : ℝ) :
    (toNearestFloat r).toBits.toNat = Real.toNearest Format.binary64 r := by
  have hlt := toNearest_binary64_lt r
  have hnan :
      ¬ Format.binary64.IsNaN (UInt64.ofNat (Real.toNearest Format.binary64 r)).toNat := by
    rw [UInt64.toNat_ofNat_of_lt' hlt]
    exact Format.not_isNaN_toNearest r
  rw [toNearestFloat, Float.toBits_ofBits _ hnan, UInt64.toNat_ofNat_of_lt' hlt]

theorem toReal_toNearestFloat (r : ℝ) :
    (toNearestFloat r).toReal = Format.binary64.toReal (Real.toNearest Format.binary64 r) := by
  rw [Float.toReal, toBits_toNearestFloat]

theorem isFinite_toNearestFloat_iff' (r : ℝ) :
    (toNearestFloat r).IsFinite ↔ Format.binary64.IsFinite (Real.toNearest Format.binary64 r) :=
  by rw [Float.IsFinite, toBits_toNearestFloat]

/-- `toNearestFloat r` is finite iff `|r| < 2 ^ (emax + 1) - 2 ^ (emax - 53)`, that is
`2 ^ 1024 - 2 ^ 970`: halfway between the largest finite `Float` value
`2 ^ (emax + 1) - 2 ^ (emax - 52)` and `2 ^ (emax + 1)`. -/
theorem toNearestFloat_isFinite_iff (r : ℝ) :
    (toNearestFloat r).IsFinite ↔ |r| < 2 ^ (Float.emax + 1) - 2 ^ (Float.emax - 53) := by
  rw [isFinite_toNearestFloat_iff', Format.isFinite_toNearest_iff,
    Real.toNearestAbs_lt_infEnc_iff, Format.absValue_infEnc_sub_one_add_absValue_infEnc_div_two]
  have h₁ : (2 : ℝ) ^ ((Format.binary64.exponentBias : ℤ) + 1) = 2 ^ (Float.emax + 1) := by
    rw [← zpow_natCast, Float.emax_def]; rfl
  have h₂ : (2 : ℝ) ^ ((Format.binary64.exponentBias : ℤ) -
      Format.binary64.mantissaBitsWithoutImplicit - 1) = 2 ^ (Float.emax - 53) := by
    rw [← zpow_natCast, Nat.cast_sub (by rw [Float.emax_eq]; norm_num), Float.emax_def]; rfl
  rw [h₁, h₂]

/-- Every finite `Float` other than `-0` is the rounding of its own value. -/
theorem toNearestFloat_toReal {x : Float} (hx : x.IsFinite)
    (h0 : x.toBits ≠ 0x8000000000000000) :
    toNearestFloat x.toReal = x := by
  apply Float.toBits_injective
  apply UInt64.toNat_inj.1
  rw [toBits_toNearestFloat, Float.toReal, Real.toNearest_toReal x.toBits.toNat_lt hx]
  intro h
  exact h0 (UInt64.toNat_inj.1 h)

@[simp]
theorem toNearestFloat_zero : toNearestFloat 0 = 0 := by
  rw [← Float.toReal_zero, toNearestFloat_toReal (by decide) (by decide)]

@[simp]
theorem toNearestFloat_one : toNearestFloat 1 = 1 := by
  rw [← Float.toReal_one, toNearestFloat_toReal (by decide) (by decide)]

/-- Rounding is monotone: if `r ≤ s` and both round to finite numbers, then the rounding of `r`
is at most that of `s`. -/
theorem toReal_toNearestFloat_le {r s : ℝ} (h : r ≤ s) (hr : (toNearestFloat r).IsFinite)
    (hs : (toNearestFloat s).IsFinite) :
    (toNearestFloat r).toReal ≤ (toNearestFloat s).toReal := by
  rw [isFinite_toNearestFloat_iff'] at hr hs
  rw [toReal_toNearestFloat, toReal_toNearestFloat]
  exact Format.toReal_toNearest_le h hr hs

end Real

end
