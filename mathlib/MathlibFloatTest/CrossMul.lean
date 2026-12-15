/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import MathlibFloat.Data.Nat.Cast.CrossMul
import Mathlib.Basic.Real.Basic

/-! # Concrete comparisons in `ℚ`, checked in `ℕ`

Each comparison is turned into one between natural numbers or integers by a lemma of
`MathlibFloat.Data.Nat.Cast.CrossMul`, and that one is checked by `decide`. -/

example : ((123456789 : ℕ) / (1000003 : ℕ) : ℚ) ≤ (1234567 : ℕ) / (10000 : ℕ) :=
  (Nat.cast_div_le_cast_div_iff (by decide) (by decide)).2 (by decide)

example : ((123456789 : ℕ) / (1000003 : ℕ) : ℚ) < (1234567 : ℕ) / (10000 : ℕ) :=
  (Nat.cast_div_lt_cast_div_iff (by decide) (by decide)).2 (by decide)

example : ¬ (((7 : ℕ) / (3 : ℕ) : ℚ) < (14 : ℕ) / (6 : ℕ)) := by
  rw [Nat.cast_div_lt_cast_div_iff (by decide) (by decide)]; decide

/-- A negative exponent: `1 / 3 ≤ 11 * 2 ^ (-5)` (`11 / 32`). -/
example : ((1 : ℕ) / (3 : ℕ) : ℚ) ≤ ((11 : ℕ) : ℚ) * 2 ^ (-5 : ℤ) :=
  (Nat.cast_div_le_cast_mul_two_zpow_iff (by decide)).2 (by decide)

example : ¬ (((1 : ℕ) / (3 : ℕ) : ℚ) ≤ ((10 : ℕ) : ℚ) * 2 ^ (-5 : ℤ)) := by
  rw [Nat.cast_div_le_cast_mul_two_zpow_iff (by decide)]; decide

/-- A positive exponent. -/
example : ((10 : ℕ) : ℚ) * 2 ^ (20 : ℤ) < (10485761 : ℕ) / (1 : ℕ) :=
  (Nat.cast_mul_two_zpow_lt_cast_div_iff (by decide)).2 (by decide)

/-- The same lemmas over `ℝ`. -/
example : ((2 : ℕ) / (3 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ) * 2 ^ (-2 : ℤ) :=
  (Nat.cast_div_le_cast_mul_two_zpow_iff (by decide)).2 (by decide)

example : ((-5 : ℤ) / (3 : ℕ) : ℚ) < (-3 : ℤ) / (2 : ℕ) :=
  (Int.cast_div_lt_cast_div_iff (by decide) (by decide)).2 (by decide)

example : mkRat (-5) 3 ≤ mkRat (-3) 2 :=
  (Rat.mkRat_le_mkRat_iff (by decide) (by decide)).2 (by decide)

/-- `2 ^ e` split into its two natural powers. -/
example : (2 : ℚ) ^ (-3 : ℤ) = 2 ^ 0 / 2 ^ 3 := Nat.two_zpow_eq_div (-3)

/-- Many facts at once: a finite range, as one comparison in `ℕ` for each value. -/
example : ∀ i < 100, ((3 * i : ℕ) / (i + 1 : ℕ) : ℚ) ≤ ((3 : ℕ) : ℚ) * 2 ^ (0 : ℤ) := by
  intro i hi
  rw [Nat.cast_div_le_cast_mul_two_zpow_iff (by omega)]
  revert i
  decide
