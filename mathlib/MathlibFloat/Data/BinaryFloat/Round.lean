/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.Data.BinaryFloat.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Nat.Find

/-!
# Rounding a real number to nearest, ties to even

IEEE 754's default rounding of a real number `r` to a binary format (`roundTiesToEven`,
IEEE 754-2019 §4.3.1): the nearest representable number, and on a tie the one with an even
significand; a magnitude at least `2 ^ emax · (2 - 2 ^ -p)` overflows to an infinity with the
sign of `r` (§7.4). Here the result is an encoding.

## Main definitions

* `Float.Model.Format.floorEnc`: the largest finite nonnegative encoding whose value is at most
  a given real.
* `Float.Model.Format.roundNearestEvenAbs`: the nonnegative encoding of `r ≥ 0` rounded to
  nearest, ties to even, overflowing to `+∞`.
* `Float.Model.Format.roundNearestEven`: the encoding of any real `r` rounded to nearest, ties to
  even: that of `|r|`, with the sign bit set if `r < 0`.

## Main statements

* `Float.Model.Format.roundNearestEven_toReal`: every finite encoding other than `-0` is the
  rounding of its own value.
* `Float.Model.Format.roundNearestEvenAbs_mono`, `Float.Model.Format.toReal_roundNearestEven_le`:
  rounding is monotone.
* `Float.Model.Format.not_isNaN_roundNearestEven`: rounding never gives a NaN.
* `Float.Model.Format.roundNearestEvenAbs_lt_infEnc_iff`: the overflow threshold is the midpoint
  between the largest finite value and `2 ^ (emax + 1)`.

## Implementation notes

`roundNearestEvenAbs` compares `r` with the midpoint of the two encodings `k` and `k + 1` around
it, where `k = floorEnc r`. When `k` is the largest finite encoding, `k + 1` is the encoding of
`+∞`, whose value as read by `absValue` is `2 ^ (emax + 1)`: IEEE 754 decides overflow exactly as
if the exponent range were unbounded, so the midpoint is the overflow threshold, and a tie goes to
`+∞` since the largest finite encoding is odd.

A negative `r` that rounds to zero gives `-0`, and `r = 0` gives `+0`.
-/

@[expose] public section

namespace Float.Model.Format

variable (F : Format)

/-- The largest finite nonnegative encoding whose value is at most `r` (`0` if there is none). -/
noncomputable def floorEnc (r : ℝ) : ℕ :=
  Nat.findGreatest (fun n => F.absValue n ≤ r) (F.infEnc - 1)

/-- The nonnegative encoding of `r ≥ 0` rounded to nearest with ties to even, overflowing to
`+∞`. With `k = floorEnc r`, this is `k` or `k + 1`, whichever value is nearer to `r`, and on a
tie the even one. -/
noncomputable def roundNearestEvenAbs (r : ℝ) : ℕ :=
  if (F.absValue (F.floorEnc r) + F.absValue (F.floorEnc r + 1)) / 2 < r then F.floorEnc r + 1
  else if r < (F.absValue (F.floorEnc r) + F.absValue (F.floorEnc r + 1)) / 2 then F.floorEnc r
  else if Even (F.floorEnc r) then F.floorEnc r else F.floorEnc r + 1

/-- The encoding of `r` rounded to nearest with ties to even (IEEE 754 `roundTiesToEven`): that
of `|r|`, with the sign bit set if `r < 0`. -/
noncomputable def roundNearestEven (r : ℝ) : ℕ :=
  if r < 0 then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + F.roundNearestEvenAbs (-r)
  else F.roundNearestEvenAbs r

variable {F}

theorem one_le_infEnc : 1 ≤ F.infEnc := by
  have := Nat.one_lt_two_pow (n := F.exponentBits) (by have := F.he; omega)
  have := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

@[simp]
theorem absValue_zero : F.absValue 0 = 0 := by
  simp [absValue, biasedExp, trailingSig]

/-! ### `floorEnc` -/

theorem floorEnc_lt_infEnc (r : ℝ) : F.floorEnc r < F.infEnc := by
  have := one_le_infEnc (F := F)
  have := Nat.findGreatest_le (P := fun n => F.absValue n ≤ r) (F.infEnc - 1)
  rw [floorEnc]
  omega

theorem absValue_floorEnc_le {r : ℝ} (hr : 0 ≤ r) : F.absValue (F.floorEnc r) ≤ r :=
  Nat.findGreatest_spec (P := fun n => F.absValue n ≤ r) (Nat.zero_le _) (by simpa using hr)

theorem lt_absValue_floorEnc_add_one (r : ℝ) (h : F.floorEnc r + 1 < F.infEnc) :
    r < F.absValue (F.floorEnc r + 1) :=
  not_le.1 (Nat.findGreatest_is_greatest (P := fun n => F.absValue n ≤ r) (n := F.infEnc - 1)
    (Nat.lt_succ_self _) (by omega))

theorem floorEnc_mono {r s : ℝ} (h : r ≤ s) : F.floorEnc r ≤ F.floorEnc s :=
  Nat.findGreatest_mono_left (fun _ hn => hn.trans h) _

/-- If `n` is finite and nonnegative and its value is at most `r`, then `n ≤ floorEnc r`. -/
theorem le_floorEnc {n : ℕ} {r : ℝ} (hn : n < F.infEnc) (h : F.absValue n ≤ r) :
    n ≤ F.floorEnc r :=
  Nat.le_findGreatest (by omega) h

theorem floorEnc_absValue {n : ℕ} (hn : n < F.infEnc) : F.floorEnc (F.absValue n) = n := by
  refine le_antisymm ?_ (le_floorEnc hn le_rfl)
  by_contra h
  have hlt := (floorEnc_lt_infEnc (F := F) (F.absValue n)).trans infEnc_lt
  have := absValue_strictMonoOn (F := F) (infEnc_lt.trans' hn) hlt (not_le.1 h)
  exact absurd (absValue_floorEnc_le (absValue_nonneg n)) (not_le.2 this)

/-! ### Rounding nonnegative reals -/

theorem roundNearestEvenAbs_eq_or (r : ℝ) :
    F.roundNearestEvenAbs r = F.floorEnc r ∨ F.roundNearestEvenAbs r = F.floorEnc r + 1 := by
  unfold roundNearestEvenAbs
  split_ifs <;> simp

theorem floorEnc_le_roundNearestEvenAbs (r : ℝ) : F.floorEnc r ≤ F.roundNearestEvenAbs r := by
  rcases roundNearestEvenAbs_eq_or (F := F) r with h | h <;> omega

theorem roundNearestEvenAbs_le_infEnc (r : ℝ) : F.roundNearestEvenAbs r ≤ F.infEnc := by
  have := floorEnc_lt_infEnc (F := F) r
  rcases roundNearestEvenAbs_eq_or (F := F) r with h | h <;> omega

theorem roundNearestEvenAbs_lt (r : ℝ) :
    F.roundNearestEvenAbs r < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) :=
  (roundNearestEvenAbs_le_infEnc r).trans_lt infEnc_lt

/-- Every finite nonnegative encoding is the rounding of its own value. -/
theorem roundNearestEvenAbs_absValue {n : ℕ} (hn : n < F.infEnc) :
    F.roundNearestEvenAbs (F.absValue n) = n := by
  have h := absValue_lt_absValue_add_one (F := F) (n := n) (by have := infEnc_lt (F := F); omega)
  unfold roundNearestEvenAbs
  rw [floorEnc_absValue hn, ite_eq_right (by linarith), ite_eq_left (by linarith)]

/-- Rounding is monotone on nonnegative reals. -/
theorem roundNearestEvenAbs_mono {r s : ℝ} (h : r ≤ s) :
    F.roundNearestEvenAbs r ≤ F.roundNearestEvenAbs s := by
  rcases (floorEnc_mono (F := F) h).lt_or_eq with hk | hk
  · have := floorEnc_le_roundNearestEvenAbs (F := F) s
    rcases roundNearestEvenAbs_eq_or (F := F) r with h' | h' <;> omega
  · unfold roundNearestEvenAbs
    rw [← hk]
    split_ifs <;> first | omega | linarith

theorem odd_infEnc_sub_one : Odd (F.infEnc - 1) := by
  have : Even F.infEnc := by
    rw [infEnc]
    exact (Nat.even_pow.2 ⟨even_two, F.hm.ne'⟩).mul_left _
  exact Nat.Even.sub_odd one_le_infEnc this odd_one

/-- A nonnegative real rounds to a finite number iff it is below the midpoint between the largest
finite value and `2 ^ (emax + 1)`. -/
theorem roundNearestEvenAbs_lt_infEnc_iff {r : ℝ} :
    F.roundNearestEvenAbs r < F.infEnc ↔
      r < (F.absValue (F.infEnc - 1) + F.absValue F.infEnc) / 2 := by
  have h1 := one_le_infEnc (F := F)
  have hk := floorEnc_lt_infEnc (F := F) r
  have hlt : F.absValue (F.infEnc - 1) < F.absValue F.infEnc := by
    have := absValue_lt_absValue_add_one (F := F) (n := F.infEnc - 1)
      (by have := infEnc_lt (F := F); omega)
    rwa [Nat.sub_add_cancel h1] at this
  constructor
  · intro h
    by_contra hr
    rw [not_lt] at hr
    have hk' : F.floorEnc r = F.infEnc - 1 :=
      le_antisymm (by omega) (le_floorEnc (by omega) (by linarith))
    revert h
    unfold roundNearestEvenAbs
    rw [hk', Nat.sub_add_cancel h1]
    have := (odd_infEnc_sub_one (F := F))
    split_ifs with h₁ h₂ h₃
    · simp
    · linarith
    · exact absurd h₃ (Nat.not_even_iff_odd.2 this)
    · simp
  · intro hr
    rcases Nat.lt_or_ge (F.floorEnc r + 1) F.infEnc with h | h
    · rcases roundNearestEvenAbs_eq_or (F := F) r with h' | h' <;> omega
    · have hk' : F.floorEnc r = F.infEnc - 1 := by omega
      unfold roundNearestEvenAbs
      rw [hk', Nat.sub_add_cancel h1, ite_eq_right (by linarith), ite_eq_left hr]
      omega

/-! ### Rounding signed reals -/

theorem roundNearestEven_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    F.roundNearestEven r = F.roundNearestEvenAbs r := by
  simp [roundNearestEven, not_lt.2 hr]

theorem roundNearestEven_of_neg {r : ℝ} (hr : r < 0) :
    F.roundNearestEven r =
      2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + F.roundNearestEvenAbs (-r) := by
  simp [roundNearestEven, hr]

theorem sign_roundNearestEven (r : ℝ) :
    F.sign (F.roundNearestEven r) = if r < 0 then 1 else 0 := by
  unfold roundNearestEven
  split_ifs
  · exact sign_two_pow_add (roundNearestEvenAbs_lt _)
  · exact sign_eq_zero (roundNearestEvenAbs_lt _)

theorem absValue_roundNearestEven (r : ℝ) :
    F.absValue (F.roundNearestEven r) = F.absValue (F.roundNearestEvenAbs |r|) := by
  unfold roundNearestEven
  split_ifs with h
  · rw [absValue_two_pow_add, abs_of_neg h]
  · rw [abs_of_nonneg (not_lt.1 h)]

theorem isFinite_roundNearestEven_iff (r : ℝ) :
    F.IsFinite (F.roundNearestEven r) ↔ F.roundNearestEvenAbs |r| < F.infEnc := by
  unfold roundNearestEven
  split_ifs with h
  · rw [isFinite_two_pow_add, isFinite_iff_lt_infEnc (roundNearestEvenAbs_lt _), abs_of_neg h]
  · rw [isFinite_iff_lt_infEnc (roundNearestEvenAbs_lt _), abs_of_nonneg (not_lt.1 h)]

/-- Rounding never gives a NaN. -/
theorem not_isNaN_roundNearestEven (r : ℝ) : ¬ F.IsNaN (F.roundNearestEven r) := by
  rintro ⟨he, ht⟩
  have hfin : ¬ F.IsFinite (F.roundNearestEven r) := not_not.2 he
  rw [isFinite_roundNearestEven_iff] at hfin
  have hinf : F.roundNearestEvenAbs |r| = F.infEnc :=
    le_antisymm (roundNearestEvenAbs_le_infEnc _) (not_lt.1 hfin)
  apply ht
  unfold roundNearestEven
  split_ifs with h
  · rw [trailingSig_two_pow_add, ← abs_of_neg h, hinf, trailingSig_infEnc]
  · rw [← abs_of_nonneg (not_lt.1 h), hinf, trailingSig_infEnc]

theorem toReal_roundNearestEven {r : ℝ} (h : F.IsFinite (F.roundNearestEven r)) :
    F.toReal (F.roundNearestEven r) =
      if r < 0 then -F.absValue (F.roundNearestEvenAbs (-r))
      else F.absValue (F.roundNearestEvenAbs r) := by
  have hs := sign_roundNearestEven (F := F) r
  split_ifs at hs ⊢ with hr
  · rw [toReal_of_sign_eq_one h hs, absValue_roundNearestEven, abs_of_neg hr]
  · rw [toReal_of_sign_eq_zero h hs, absValue_roundNearestEven, abs_of_nonneg (not_lt.1 hr)]

/-- Every finite encoding other than `-0` is the rounding of its own value. (`-0` rounds to
`+0`.) -/
theorem roundNearestEven_toReal {n : ℕ} (hn : n < 2 ^ F.numBits) (hf : F.IsFinite n)
    (h0 : n ≠ 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    F.roundNearestEven (F.toReal n) = n := by
  have hN := Nat.two_pow_pos (F.exponentBits + F.mantissaBitsWithoutImplicit)
  have hn' : n < 2 * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by
    rwa [numBits, add_assoc, pow_add, pow_one] at hn
  rcases Nat.lt_or_ge n (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) with h | h
  · rw [toReal_of_sign_eq_zero hf (sign_eq_zero h),
      roundNearestEven_of_nonneg (absValue_nonneg _),
      roundNearestEvenAbs_absValue ((isFinite_iff_lt_infEnc h).1 hf)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have hm : m < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by omega
    have hm0 : 0 < m := by omega
    have hpos : 0 < F.absValue m := by
      simpa using absValue_strictMonoOn (F := F) (Set.mem_Iio.2 hN) (Set.mem_Iio.2 hm) hm0
    rw [isFinite_two_pow_add] at hf
    rw [toReal_of_sign_eq_one (isFinite_two_pow_add.2 hf) (sign_two_pow_add hm),
      absValue_two_pow_add, roundNearestEven_of_neg (by linarith), neg_neg,
      roundNearestEvenAbs_absValue ((isFinite_iff_lt_infEnc hm).1 hf)]

/-- Rounding is monotone: if `r ≤ s` and both round to finite numbers, the rounding of `r` has
value at most that of `s`. -/
theorem toReal_roundNearestEven_le {r s : ℝ} (h : r ≤ s) (hr : F.IsFinite (F.roundNearestEven r))
    (hs : F.IsFinite (F.roundNearestEven s)) :
    F.toReal (F.roundNearestEven r) ≤ F.toReal (F.roundNearestEven s) := by
  have hmono : ∀ {a b : ℝ}, a ≤ b →
      F.absValue (F.roundNearestEvenAbs a) ≤ F.absValue (F.roundNearestEvenAbs b) := fun hab =>
    (absValue_le_absValue_iff (roundNearestEvenAbs_lt _) (roundNearestEvenAbs_lt _)).2
      (roundNearestEvenAbs_mono hab)
  rw [toReal_roundNearestEven hr, toReal_roundNearestEven hs]
  have := absValue_nonneg (F := F) (F.roundNearestEvenAbs (-r))
  have := absValue_nonneg (F := F) (F.roundNearestEvenAbs (-s))
  have := absValue_nonneg (F := F) (F.roundNearestEvenAbs r)
  have := absValue_nonneg (F := F) (F.roundNearestEvenAbs s)
  split_ifs with h₁ h₂ h₂
  · exact neg_le_neg (hmono (by linarith))
  · linarith
  · linarith
  · exact hmono h

end Float.Model.Format
