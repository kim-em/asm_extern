/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Monotone
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The real value of a binary floating-point encoding

Lean core describes an IEEE 754 binary interchange format by a `Float.Model.Format`: the width
`t = F.mantissaBitsWithoutImplicit` of the trailing significand field and the width
`w = F.exponentBits` of the biased exponent field. An encoding is a natural number below
`2 ^ (1 + w + t)`, read as a sign bit, then `w` exponent bits, then `t` trailing significand
bits (IEEE 754-2019, §3.4).

This file reads the fields of an encoding and gives its real value.

## Main definitions

* `Float.Model.Format.sign`, `Float.Model.Format.biasedExp`, `Float.Model.Format.trailingSig`:
  the three fields of an encoding.
* `Float.Model.Format.IsFinite`, `Float.Model.Format.IsNaN`, `Float.Model.Format.IsNormal`:
  classification of an encoding by its fields.
* `Float.Model.Format.absValue`: the absolute value of an encoding, as a real number.
* `Float.Model.Format.toReal`: the real value of a finite encoding (`0` for the others).
* `Float.Model.Format.infEnc`: the encoding of `+∞`.

## Main statements

* `Float.Model.Format.absValue_strictMonoOn`: on encodings with a clear sign bit, `absValue` is
  strictly increasing, so the order of the finite ones is the order of their values (for the
  NaN encodings, `absValue` is meaningless).
* `Float.Model.Format.absValue_infEnc`: the value `absValue` gives to the encoding of `+∞` is
  `2 ^ (emax + 1)`, the value that the next binade would start with.

## Implementation notes

Encodings are natural numbers, so that the definitions apply to every format at once; the
`Float32` and `Float` types of core are related to them through `Float32.toBits` and
`Float.toBits`. Both zeros have value `0`. `toReal` sends the infinities and NaNs to `0`, so it is
only meaningful together with `IsFinite`.
-/

@[expose] public section

namespace Float.Model.Format

variable (F : Format)

/-- The sign bit of the encoding `n`: `1` for negative, `0` for positive. -/
def sign (n : ℕ) : ℕ :=
  n / 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) % 2

/-- The biased exponent field of the encoding `n`. -/
def biasedExp (n : ℕ) : ℕ :=
  n / 2 ^ F.mantissaBitsWithoutImplicit % 2 ^ F.exponentBits

/-- The trailing significand field of the encoding `n`. -/
def trailingSig (n : ℕ) : ℕ :=
  n % 2 ^ F.mantissaBitsWithoutImplicit

/-- The encoding `n` is finite: its biased exponent field is not all ones. -/
def IsFinite (n : ℕ) : Prop :=
  F.biasedExp n ≠ 2 ^ F.exponentBits - 1

/-- The encoding `n` is a NaN: its biased exponent field is all ones, and its trailing
significand field is not zero. -/
def IsNaN (n : ℕ) : Prop :=
  F.biasedExp n = 2 ^ F.exponentBits - 1 ∧ F.trailingSig n ≠ 0

/-- The encoding `n` is a normal number: its biased exponent field is neither all zeros nor all
ones. -/
def IsNormal (n : ℕ) : Prop :=
  F.biasedExp n ≠ 0 ∧ F.biasedExp n ≠ 2 ^ F.exponentBits - 1

instance (n : ℕ) : Decidable (F.IsFinite n) := inferInstanceAs (Decidable (_ ≠ _))
instance (n : ℕ) : Decidable (F.IsNaN n) := inferInstanceAs (Decidable (_ ∧ _))
instance (n : ℕ) : Decidable (F.IsNormal n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The absolute value of the encoding `n`, read off its fields, ignoring the sign:
`T · 2 ^ (1 - bias - t)` if the biased exponent `E` is zero (zero and the subnormals), and
`(2 ^ t + T) · 2 ^ (E - bias - t)` otherwise, where `T` is the trailing significand.

For the encoding of an infinity this is `2 ^ (emax + 1)` (`absValue_infEnc`), and for a NaN it
is meaningless. -/
noncomputable def absValue (n : ℕ) : ℝ :=
  if F.biasedExp n = 0 then
    F.trailingSig n * 2 ^ (1 - F.exponentBias - F.mantissaBitsWithoutImplicit : ℤ)
  else
    (2 ^ F.mantissaBitsWithoutImplicit + F.trailingSig n) *
      2 ^ ((F.biasedExp n : ℤ) - F.exponentBias - F.mantissaBitsWithoutImplicit)

/-- The real value of the encoding `n` if it is finite, and `0` otherwise. Both zeros have value
`0`. -/
noncomputable def toReal (n : ℕ) : ℝ :=
  if F.IsFinite n then (if F.sign n = 1 then -F.absValue n else F.absValue n) else 0

/-- The encoding of `+∞`: sign clear, biased exponent all ones, trailing significand zero. The
encodings with a clear sign bit below it are exactly the finite nonnegative ones
(`isFinite_iff_lt_infEnc`). -/
def infEnc : ℕ :=
  (2 ^ F.exponentBits - 1) * 2 ^ F.mantissaBitsWithoutImplicit

/-! ### Fields -/

variable {F}

theorem biasedExp_lt (n : ℕ) : F.biasedExp n < 2 ^ F.exponentBits :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem trailingSig_lt (n : ℕ) : F.trailingSig n < 2 ^ F.mantissaBitsWithoutImplicit :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sign_le_one (n : ℕ) : F.sign n ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

/-- Below the sign bit, the biased exponent is the quotient by `2 ^ t`. -/
theorem biasedExp_eq_div {n : ℕ}
    (hn : n < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.biasedExp n = n / 2 ^ F.mantissaBitsWithoutImplicit := by
  refine Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)
  rwa [← pow_add, add_comm]

theorem sign_eq_zero {n : ℕ} (hn : n < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.sign n = 0 := by
  simp [sign, Nat.div_eq_of_lt hn]

/-- Setting the sign bit. -/
theorem sign_two_pow_add {n : ℕ}
    (hn : n < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.sign (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + n) = 1 := by
  rw [sign, Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hn]

theorem biasedExp_two_pow_add (n : ℕ) :
    F.biasedExp (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + n) = F.biasedExp n := by
  rw [biasedExp, biasedExp, pow_add, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

theorem trailingSig_two_pow_add (n : ℕ) :
    F.trailingSig (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + n) =
      F.trailingSig n := by
  rw [trailingSig, trailingSig, pow_add, Nat.add_comm, Nat.add_mul_mod_self_right]

theorem absValue_two_pow_add (n : ℕ) :
    F.absValue (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + n) = F.absValue n := by
  simp only [absValue, biasedExp_two_pow_add, trailingSig_two_pow_add]

theorem isFinite_two_pow_add {n : ℕ} :
    F.IsFinite (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + n) ↔ F.IsFinite n := by
  simp only [IsFinite, biasedExp_two_pow_add]

/-! ### Values -/

theorem absValue_nonneg (n : ℕ) : 0 ≤ F.absValue n := by
  unfold absValue
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)
  · exact mul_nonneg (add_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _))
      (zpow_nonneg zero_le_two _)

theorem toReal_of_sign_eq_zero {n : ℕ} (hf : F.IsFinite n) (hs : F.sign n = 0) :
    F.toReal n = F.absValue n := by
  simp [toReal, hf, hs]

theorem toReal_of_sign_eq_one {n : ℕ} (hf : F.IsFinite n) (hs : F.sign n = 1) :
    F.toReal n = -F.absValue n := by
  simp [toReal, hf, hs]

theorem abs_toReal {n : ℕ} (hf : F.IsFinite n) : |F.toReal n| = F.absValue n := by
  unfold toReal
  split_ifs <;> simp [abs_of_nonneg (absValue_nonneg n)]

/-- A normal number has absolute value at least `2 ^ (1 - bias)`, the smallest normal value. -/
theorem two_zpow_le_absValue {n : ℕ} (h : F.biasedExp n ≠ 0) :
    (2 : ℝ) ^ (1 - F.exponentBias : ℤ) ≤ F.absValue n := by
  rw [absValue, ite_eq_right h]
  calc (2 : ℝ) ^ (1 - F.exponentBias : ℤ)
      = 2 ^ F.mantissaBitsWithoutImplicit *
          2 ^ ((1 : ℤ) - F.exponentBias - F.mantissaBitsWithoutImplicit) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
    _ ≤ _ := by
      gcongr
      · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      · norm_num
      · exact_mod_cast Nat.one_le_iff_ne_zero.2 h

/-- Zero and the subnormal numbers have absolute value less than `2 ^ (1 - bias)`. -/
theorem absValue_lt_two_zpow {n : ℕ} (h : F.biasedExp n = 0) :
    F.absValue n < (2 : ℝ) ^ (1 - F.exponentBias : ℤ) := by
  rw [absValue, ite_eq_left h]
  calc (F.trailingSig n : ℝ) * 2 ^ ((1 : ℤ) - F.exponentBias - F.mantissaBitsWithoutImplicit)
      < 2 ^ F.mantissaBitsWithoutImplicit *
          2 ^ ((1 : ℤ) - F.exponentBias - F.mantissaBitsWithoutImplicit) := by
        gcongr
        exact_mod_cast trailingSig_lt n
    _ = _ := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring

/-- Adding one to an encoding below the sign bit increases its absolute value. -/
theorem absValue_lt_absValue_add_one {n : ℕ}
    (hn : n + 1 < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.absValue n < F.absValue (n + 1) := by
  have hP := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  set P := 2 ^ F.mantissaBitsWithoutImplicit with hPdef
  have h₁ : F.trailingSig n + P * F.biasedExp n = n := by
    rw [biasedExp_eq_div (by omega), trailingSig, Nat.mod_add_div]
  have hT := trailingSig_lt (F := F) n
  rw [← hPdef] at hT
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hPr : (2 : ℝ) ^ F.mantissaBitsWithoutImplicit = P := by simp [hPdef]
  have hb : ∀ k : ℤ, (0 : ℝ) < 2 ^ k := fun k => zpow_pos (by norm_num) k
  -- Either the trailing significand goes up by one, or it wraps and the exponent goes up.
  rcases Nat.lt_or_ge (F.trailingSig n + 1) P with h | h
  · have h₂ : F.trailingSig n + 1 + P * F.biasedExp n = n + 1 := by omega
    obtain ⟨hE', hT'⟩ := (Nat.div_mod_unique hP).2 ⟨h₂, h⟩
    have hE : F.biasedExp (n + 1) = F.biasedExp n := by rw [biasedExp_eq_div hn, hE']
    have hT : F.trailingSig (n + 1) = F.trailingSig n + 1 := hT'
    unfold absValue
    rw [hE, hT]
    split_ifs
    · push_cast
      exact mul_lt_mul_of_pos_right (by linarith) (hb _)
    · push_cast
      exact mul_lt_mul_of_pos_right (by linarith) (hb _)
  · have hTP : F.trailingSig n + 1 = P := by omega
    have h₂ : 0 + P * (F.biasedExp n + 1) = n + 1 := by rw [Nat.mul_succ]; omega
    obtain ⟨hE', hT'⟩ := (Nat.div_mod_unique hP).2 ⟨h₂, hP⟩
    have hE : F.biasedExp (n + 1) = F.biasedExp n + 1 := by rw [biasedExp_eq_div hn, hE']
    have hT : F.trailingSig (n + 1) = 0 := hT'
    have hTr : (F.trailingSig n : ℝ) = P - 1 := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast hTP
    unfold absValue
    rw [hE, hT, ite_eq_right (Nat.succ_ne_zero _), hTr, hPr]
    push_cast
    split_ifs with h0
    · rw [h0]
      norm_num
      exact mul_lt_mul_of_pos_right (by linarith) (hb _)
    · have : ((F.biasedExp n : ℤ) + 1 - F.exponentBias - F.mantissaBitsWithoutImplicit) =
          ((F.biasedExp n : ℤ) - F.exponentBias - F.mantissaBitsWithoutImplicit) + 1 := by ring
      rw [this, zpow_add_one₀ (by norm_num)]
      have := hb ((F.biasedExp n : ℤ) - F.exponentBias - F.mantissaBitsWithoutImplicit)
      nlinarith

/-- On encodings with a clear sign bit, `absValue` is strictly increasing. -/
theorem absValue_strictMonoOn :
    StrictMonoOn F.absValue (Set.Iio (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit))) := by
  intro m _ n hn hmn
  induction n, hmn using Nat.le_induction with
  | base => exact absValue_lt_absValue_add_one hn
  | succ k hk ih =>
    exact (ih (by simp at hn ⊢; omega)).trans
      (absValue_lt_absValue_add_one (by simpa using hn))

theorem absValue_lt_absValue_iff {m n : ℕ}
    (hm : m < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit))
    (hn : n < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.absValue m < F.absValue n ↔ m < n :=
  absValue_strictMonoOn.lt_iff_lt hm hn

theorem absValue_le_absValue_iff {m n : ℕ}
    (hm : m < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit))
    (hn : n < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.absValue m ≤ F.absValue n ↔ m ≤ n :=
  absValue_strictMonoOn.le_iff_le hm hn

/-! ### The encoding of `+∞` -/

theorem infEnc_lt : F.infEnc < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by
  have := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  have := Nat.one_le_two_pow (n := F.exponentBits)
  have := Nat.mul_pos (Nat.two_pow_pos F.exponentBits)
    (Nat.two_pow_pos F.mantissaBitsWithoutImplicit)
  rw [infEnc, pow_add, Nat.sub_mul, one_mul]
  omega

theorem biasedExp_infEnc : F.biasedExp F.infEnc = 2 ^ F.exponentBits - 1 := by
  rw [biasedExp_eq_div infEnc_lt, infEnc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem trailingSig_infEnc : F.trailingSig F.infEnc = 0 := by
  simp [trailingSig, infEnc]

/-- Below the sign bit, the finite encodings are those below `infEnc`. -/
theorem isFinite_iff_lt_infEnc {n : ℕ}
    (hn : n < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.IsFinite n ↔ n < F.infEnc := by
  have h₁ : n % 2 ^ F.mantissaBitsWithoutImplicit +
      2 ^ F.mantissaBitsWithoutImplicit * (n / 2 ^ F.mantissaBitsWithoutImplicit) = n :=
    Nat.mod_add_div _ _
  have := Nat.mod_lt n (Nat.two_pow_pos F.mantissaBitsWithoutImplicit)
  have hlt : n / 2 ^ F.mantissaBitsWithoutImplicit < 2 ^ F.exponentBits :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_add, add_comm])
  rw [IsFinite, biasedExp_eq_div hn, infEnc]
  constructor
  · intro h
    calc n < (n / 2 ^ F.mantissaBitsWithoutImplicit + 1) * 2 ^ F.mantissaBitsWithoutImplicit := by
          nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro h he
    rw [he] at h₁
    rw [mul_comm] at h
    omega

/-- The value of the encoding of `+∞`, read as if it were finite, is `2 ^ (emax + 1)`. -/
theorem absValue_infEnc :
    F.absValue F.infEnc = 2 ^ ((2 ^ F.exponentBits - 1 : ℕ) - F.exponentBias : ℤ) := by
  have : 2 ^ F.exponentBits - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow (n := F.exponentBits) (by have := F.he; omega)
    omega
  rw [absValue, biasedExp_infEnc, trailingSig_infEnc, ite_eq_right this, Nat.cast_zero, add_zero,
    ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1
  ring

end Float.Model.Format
