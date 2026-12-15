/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import MathlibFloat.Data.Float.Round
import MathlibFloat.Data.Float32.Round

/-! # The ends of the range, with `Float.emax` and `Float32.emax`

The statements write the powers of two at the ends of the range with the irreducible `Float.emax`
or `Float32.emax` in the exponent, so that a hypothesis stated the same way elaborates against
them without evaluating the powers. (With literal powers, `exact h` for `h : |r| < 2 ^ 128 - 2 ^
103` exceeds `maxRecDepth`: reducing the comparison of reals evaluates the power.) -/

example (r : ℝ) (h : |r| < 2 ^ (Float.emax + 1) - 2 ^ (Float.emax - 53)) :
    (Real.toNearestFloat r).IsFinite :=
  (Real.toNearestFloat_isFinite_iff r).2 h

example (x : Float) (h : x.IsPositiveNormal) : (2 : ℝ) ^ (1 - Float.emax : ℤ) ≤ x.toReal :=
  ((Float.isPositiveNormal_iff x).1 h).2

example (r : ℝ) (h : |r| < 2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24)) :
    (Real.toNearestFloat32 r).IsFinite :=
  (Real.toNearestFloat32_isFinite_iff_emax r).2 h

/-- The value of `emax`, and of the exponents built from it. -/
example : Float.emax = 1023 := Float.emax_eq
example : Float.emax + 1 = 1024 ∧ Float.emax - 53 = 970 := by rw [Float.emax_eq]; decide
example : Float32.emax + 1 = 128 ∧ Float32.emax - 24 = 103 := by rw [Float32.emax_eq]; decide

/-- `1` is far below the overflow threshold: the exponents are compared, not the powers. -/
example : (Real.toNearestFloat 1).IsFinite := by
  rw [Real.toNearestFloat_isFinite_iff, abs_one]
  have h : (1 : ℝ) ≤ 2 ^ (Float.emax - 53) := one_le_pow₀ (by norm_num)
  have h' : (2 : ℝ) ^ (Float.emax - 53) * 2 < 2 ^ (Float.emax + 1) := by
    rw [← pow_succ]; exact pow_lt_pow_right₀ (by norm_num) (by rw [Float.emax_eq]; decide)
  linarith
