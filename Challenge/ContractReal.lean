/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Challenge.Bridge
public import Challenge.Contract
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The contracts of example 3, over the reals

`Challenge.Contract` states the contracts in exact rational arithmetic. This file states them with
real numbers, `ChallengeReal.ieeeCbrt` and `ChallengeReal.Accurate`, and proves each equivalent to
its rational form:
* `Challenge.ieeeCbrt_eq : Challenge.ieeeCbrt x = ChallengeReal.ieeeCbrt x`;
* `Challenge.accurate_iff : Challenge.Accurate f ↔ ChallengeReal.Accurate f`.

`ChallengeReal.ieeeCbrt` and `ChallengeReal.Accurate` unfold to the statements that the setup files
write out (`Challenge.Check.Statement`).
-/

@[expose] public section

open Float32

namespace ChallengeReal

/-- The real cube root: the unique `y` with `y ^ 3 = v` (`cubeRoot_pow_three`,
`eq_cubeRoot_of_pow_three_eq`). -/
noncomputable def cubeRoot (v : ℝ) : ℝ :=
  if 0 ≤ v then v ^ (3⁻¹ : ℝ) else -((-v) ^ (3⁻¹ : ℝ))

theorem cubeRoot_pow_three (v : ℝ) : cubeRoot v ^ 3 = v := by
  have h3 : ((3 : ℕ) : ℝ)⁻¹ = (3⁻¹ : ℝ) := by norm_num
  unfold cubeRoot
  split_ifs with h
  · rw [← h3, Real.rpow_inv_natCast_pow h (by norm_num)]
  · rw [neg_pow, ← h3, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]
    ring

theorem eq_cubeRoot_of_pow_three_eq {y v : ℝ} (h : y ^ 3 = v) : y = cubeRoot v :=
  (Odd.strictMono_pow (R := ℝ) (by decide)).injective (h.trans (cubeRoot_pow_three v).symm)

/-- The cube root, correctly rounded to nearest `Float32` with ties to even.
* `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign;
* `NaN ↦ NaN`;
* every other `x`, including negative and subnormal ones, maps to the real `y` with
  `y ^ 3 = x.toReal`, rounded to nearest, ties to even. -/
noncomputable def ieeeCbrt (x : Float32) : Float32 :=
  if x.IsFinite ∧ x.toReal ≠ 0 then (cubeRoot x.toReal).toNearestFloat32 else x

/-- On positive normal inputs, the output is positive and finite, with relative error at most
`0.00176`. -/
def Accurate (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.IsPositiveNormal →
    (f x).IsFinite ∧ 0 < (f x).toReal ∧ |(f x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176

end ChallengeReal

namespace Challenge

open ChallengeReal

/-- The rational and the real form of the cube root contract agree. -/
theorem ieeeCbrt_eq (x : Float32) : Challenge.ieeeCbrt x = ChallengeReal.ieeeCbrt x := by
  rw [Challenge.ieeeCbrt, ChallengeReal.ieeeCbrt]
  rcases h : x.toRat? with _ | v
  · rw [toRat?_eq_none_iff] at h
    simp [h]
  · obtain ⟨hf, hv⟩ := (toRat?_eq_some_iff x v).1 h
    simp only [hf, hv, true_and, ne_eq, Rat.cast_eq_zero]
    split_ifs
    · rfl
    · apply roundNearestEvenCut_eq
      · intro q
        rw [← (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).lt_iff_lt, cubeRoot_pow_three]
        exact_mod_cast Iff.rfl
      · intro q
        rw [← (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).lt_iff_lt, cubeRoot_pow_three]
        exact_mod_cast Iff.rfl

/-- For `X ≥ 0`, `Y ≥ 0` and `0 ≤ e ≤ 1`, the squared bounds of `Challenge.Accurate` are
`|Y · √X - 1| ≤ e`. -/
theorem sq_bounds_iff {X Y e : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (he1 : e ≤ 1) :
    ((1 - e) ^ 2 ≤ Y ^ 2 * X ∧ Y ^ 2 * X ≤ (1 + e) ^ 2) ↔ |Y * Real.sqrt X - 1| ≤ e := by
  have hs : 0 ≤ Y * Real.sqrt X := mul_nonneg hY (Real.sqrt_nonneg X)
  have hsq : Y ^ 2 * X = (Y * Real.sqrt X) ^ 2 := by rw [mul_pow, Real.sq_sqrt hX]
  rw [hsq, pow_le_pow_iff_left₀ (by linarith) hs two_ne_zero,
    pow_le_pow_iff_left₀ hs (by linarith) two_ne_zero, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩; constructor <;> linarith
  · rintro ⟨h₁, h₂⟩; constructor <;> linarith

theorem ε_cast : ((ε : ℚ) : ℝ) = 0.00176 := by
  norm_num [ε]

/-- The rational and the real form of the accuracy contract agree. -/
theorem accurate_iff (f : Float32 → Float32) :
    Challenge.Accurate f ↔ ChallengeReal.Accurate f := by
  have key : ∀ (v y : ℚ), 0 ≤ (v : ℝ) → 0 < y →
      ((1 - ε) ^ 2 ≤ y ^ 2 * v ∧ y ^ 2 * v ≤ (1 + ε) ^ 2 ↔
        |(y : ℝ) * Real.sqrt v - 1| ≤ 0.00176) := by
    intro v y hv hy
    rw [← sq_bounds_iff hv (by exact_mod_cast hy.le) (by norm_num) (by norm_num), ← ε_cast]
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · rintro ⟨h₁, h₂⟩; exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  constructor
  · intro h x hx
    obtain ⟨v, y, hv, hy, hy0, h₁, h₂⟩ := h x ((isPositiveNormal_eq_true_iff x).2 hx)
    obtain ⟨-, hv'⟩ := (toRat?_eq_some_iff x v).1 hv
    obtain ⟨hfy, hy'⟩ := (toRat?_eq_some_iff (f x) y).1 hy
    have hv0 : (0 : ℝ) ≤ v := hv' ▸ hx.toReal_pos.le
    refine ⟨hfy, by rw [hy']; exact_mod_cast hy0, ?_⟩
    rw [hy', hv']
    exact (key v y hv0 hy0).1 ⟨h₁, h₂⟩
  · intro h x hx
    rw [isPositiveNormal_eq_true_iff] at hx
    obtain ⟨hfy, hy0, hacc⟩ := h x hx
    obtain ⟨v, hv⟩ := exists_toRat?_eq_some hx.isFinite
    obtain ⟨y, hy⟩ := exists_toRat?_eq_some hfy
    have hv' := ((toRat?_eq_some_iff x v).1 hv).2
    have hy' := ((toRat?_eq_some_iff (f x) y).1 hy).2
    have hv0 : (0 : ℝ) ≤ v := hv' ▸ hx.toReal_pos.le
    have hy0' : 0 < y := by rw [hy'] at hy0; exact_mod_cast hy0
    rw [hy', hv'] at hacc
    exact ⟨v, y, hv, hy, hy0', (key v y hv0 hy0').2 hacc⟩

end Challenge

/-! ## Concrete values -/

namespace ChallengeReal.Checks

open Challenge

-- Rounding, through `Challenge.roundRat`.
example : (Real.toNearestFloat32 (1 / 3)).toBits = 0x3eaaaaab := by
  rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num, ← roundRat_eq]
  decide +kernel
example : (Real.toNearestFloat32 (-1 / 3)).toBits = 0xbeaaaaab := by
  rw [show (-1 / 3 : ℝ) = ((-1 / 3 : ℚ) : ℝ) by norm_num, ← roundRat_eq]
  decide +kernel
-- Ties to even, at `1 + 2^-24`.
example : (Real.toNearestFloat32 (1 + 2 ^ (-24 : ℤ))).toBits = 0x3f800000 := by
  rw [show (1 + 2 ^ (-24 : ℤ) : ℝ) = ((1 + mkRat 1 (2 ^ 24) : ℚ) : ℝ) by
    rw [Rat.mkRat_eq_div]; push_cast; norm_num [zpow_neg], ← roundRat_eq]
  decide +kernel
-- A negative real that rounds to zero gives `-0`.
example : (Real.toNearestFloat32 (-2 ^ (-151 : ℤ))).toBits = 0x80000000 := by
  rw [show (-2 ^ (-151 : ℤ) : ℝ) = ((-mkRat 1 (2 ^ 151) : ℚ) : ℝ) by
    rw [Rat.mkRat_eq_div]; push_cast; norm_num [zpow_neg], ← roundRat_eq]
  decide +kernel
-- Overflow at `2^128 - 2^103`.
example : (Real.toNearestFloat32 (2 ^ 128 - 2 ^ 103)).toBits = 0x7f800000 := by
  rw [show (2 ^ 128 - 2 ^ 103 : ℝ) = (((2 ^ 128 - 2 ^ 103 : ℕ) : ℚ) : ℝ) by norm_num,
    ← roundRat_eq]
  decide +kernel
example : ¬ (Real.toNearestFloat32 (2 ^ 128 - 2 ^ 103)).IsFinite := by
  rw [Real.toNearestFloat32_isFinite_iff]
  norm_num

-- The cube root, through `Challenge.ieeeCbrt`.
example : ChallengeReal.ieeeCbrt 8 = 2 := by rw [← ieeeCbrt_eq]; decide +kernel
example : ChallengeReal.ieeeCbrt (-27) = -3 := by rw [← ieeeCbrt_eq]; decide +kernel
example : (ChallengeReal.ieeeCbrt (-0)).toBits = 0x80000000 := by
  rw [← ieeeCbrt_eq]; decide +kernel
example : (ChallengeReal.ieeeCbrt 2).toBits = 0x3fa14518 := by rw [← ieeeCbrt_eq]; decide +kernel
example : (ChallengeReal.ieeeCbrt (Float32.ofBits 0x00000004)).toBits = 0x27000000 := by
  rw [← ieeeCbrt_eq]; decide +kernel

example : ¬ ChallengeReal.Accurate (fun _ => 1) := by
  intro h
  have hx : (4 : Float32).IsPositiveNormal := by decide
  have h4 : (4 : Float32).toReal = 4 := by
    have : (4 : Float32).toRat? = some 4 := by decide +kernel
    exact_mod_cast ((toRat?_eq_some_iff _ _).1 this).2
  have h1 : (1 : Float32).toReal = 1 := by
    have : (1 : Float32).toRat? = some 1 := by decide +kernel
    exact_mod_cast ((toRat?_eq_some_iff _ _).1 this).2
  have := (h 4 hx).2.2
  rw [h1, h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  norm_num [abs_le] at this

end ChallengeReal.Checks
