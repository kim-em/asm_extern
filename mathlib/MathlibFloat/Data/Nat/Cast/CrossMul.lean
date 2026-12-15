/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Positivity

/-!
# Comparisons of quotients of natural numbers, by cross-multiplication

A comparison in an ordered field `K` (such as `ℚ` or `ℝ`) between quotients of casts of natural
numbers, possibly times a power of two, holds exactly when the cross-multiplied comparison holds
in `ℕ`. For concrete numbers the comparison in `ℕ` is the cheap one to check by `decide`: the
kernel compares natural number literals with GMP arithmetic, whereas a comparison in `ℚ` unfolds
the normalization of each quotient through the field structure of `ℚ`.

## Main statements

* `Nat.cast_div_le_cast_div_iff`, `Nat.cast_div_lt_cast_div_iff`: `a / b ≤ c / d` iff
  `a * d ≤ c * b`, and the same for `<`.
* `Nat.cast_div_le_cast_mul_two_zpow_iff`, `Nat.cast_mul_two_zpow_le_cast_div_iff` and their
  `<` forms: `a / b ≤ m * 2 ^ e` for an integer `e` iff `a * 2 ^ (-e).toNat ≤ m * 2 ^ e.toNat * b`.
* `Int.cast_div_le_cast_div_iff`, `Int.cast_div_lt_cast_div_iff`: the same for integer numerators.
* `Rat.mkRat_le_mkRat_iff`, `Rat.mkRat_lt_mkRat_iff`: the same for `mkRat`.

## Implementation notes

The exponent of a power of two is split as `e = e.toNat - (-e).toNat`, one of the two being zero,
so that the statements need no case split on the sign of `e`, and `decide` evaluates both
`toNat`s of a literal exponent.
-/

@[expose] public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Nat

theorem cast_div_le_cast_div_iff {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a / b : K) ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

theorem cast_div_lt_cast_div_iff {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a / b : K) < c / d ↔ a * d < c * b := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `2 ^ e`, for an integer `e`, as a quotient of natural powers of two. -/
theorem two_zpow_eq_div (e : ℤ) : (2 : K) ^ e = 2 ^ e.toNat / 2 ^ (-e).toNat := by
  rcases le_total 0 e with h | h
  · rw [Int.toNat_of_nonpos (by omega : -e ≤ 0), pow_zero, div_one, ← zpow_natCast,
      Int.toNat_of_nonneg h]
  · rw [Int.toNat_of_nonpos h, pow_zero, one_div, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -e), zpow_neg, inv_inv]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `m * 2 ^ e` as a quotient of casts of natural numbers. -/
theorem cast_mul_two_zpow (m : ℕ) (e : ℤ) :
    (m * 2 ^ e : K) = ((m * 2 ^ e.toNat : ℕ) : K) / ((2 ^ (-e).toNat : ℕ) : K) := by
  rw [two_zpow_eq_div, ← mul_div_assoc]
  push_cast
  rfl

theorem cast_div_le_cast_mul_two_zpow_iff {a b m : ℕ} {e : ℤ} (hb : 0 < b) :
    (a / b : K) ≤ m * 2 ^ e ↔ a * 2 ^ (-e).toNat ≤ m * 2 ^ e.toNat * b := by
  rw [cast_mul_two_zpow, cast_div_le_cast_div_iff hb (Nat.two_pow_pos _)]

theorem cast_div_lt_cast_mul_two_zpow_iff {a b m : ℕ} {e : ℤ} (hb : 0 < b) :
    (a / b : K) < m * 2 ^ e ↔ a * 2 ^ (-e).toNat < m * 2 ^ e.toNat * b := by
  rw [cast_mul_two_zpow, cast_div_lt_cast_div_iff hb (Nat.two_pow_pos _)]

theorem cast_mul_two_zpow_le_cast_div_iff {a b m : ℕ} {e : ℤ} (hb : 0 < b) :
    (m * 2 ^ e : K) ≤ a / b ↔ m * 2 ^ e.toNat * b ≤ a * 2 ^ (-e).toNat := by
  rw [cast_mul_two_zpow, cast_div_le_cast_div_iff (Nat.two_pow_pos _) hb]

theorem cast_mul_two_zpow_lt_cast_div_iff {a b m : ℕ} {e : ℤ} (hb : 0 < b) :
    (m * 2 ^ e : K) < a / b ↔ m * 2 ^ e.toNat * b < a * 2 ^ (-e).toNat := by
  rw [cast_mul_two_zpow, cast_div_lt_cast_div_iff (Nat.two_pow_pos _) hb]

end Nat

namespace Int

theorem cast_div_le_cast_div_iff {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a / b : K) ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

theorem cast_div_lt_cast_div_iff {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a / b : K) < c / d ↔ a * d < c * b := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

end Int

namespace Rat

theorem mkRat_le_mkRat_iff {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    mkRat a b ≤ mkRat c d ↔ a * d ≤ c * b := by
  rw [mkRat_eq_div, mkRat_eq_div, Int.cast_div_le_cast_div_iff hb hd]

theorem mkRat_lt_mkRat_iff {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    mkRat a b < mkRat c d ↔ a * d < c * b := by
  rw [mkRat_eq_div, mkRat_eq_div, Int.cast_div_lt_cast_div_iff hb hd]

end Rat
