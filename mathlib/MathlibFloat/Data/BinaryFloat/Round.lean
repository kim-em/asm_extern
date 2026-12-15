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
* `Real.toNearestAbs`: `r.toNearestAbs F`, the nonnegative encoding of `r ≥ 0` rounded to
  nearest, ties to even, overflowing to `+∞`.
* `Real.toNearest`: `r.toNearest F`, the encoding of any real `r` rounded to nearest, ties to even:
  that of `|r|`, with the sign bit set if `r < 0`.

## Main statements

* `Real.toNearest_toReal`: every finite encoding other than `-0` is the rounding of its own value.
* `Real.toNearestAbs_mono`, `Float.Model.Format.toReal_toNearest_le`: rounding is monotone.
* `Float.Model.Format.not_isNaN_toNearest`: rounding never gives a NaN.
* `Real.toNearestAbs_lt_infEnc_iff`: the overflow threshold is the midpoint between the largest
  finite value and `2 ^ (emax + 1)`.
* `Real.toNearestAbs_eq_of_forall`: below the overflow threshold, the rounding is the finite
  encoding whose value is nearest, the even one on a tie; `Real.toNearestAbs_of_le_of_lt`
  computes it between two consecutive values.

The rounding functions are in the namespace `Real`, so that `r.toNearest F` works with dot
notation; the lemmas whose subject is a rounding are there too, the others in
`Float.Model.Format`.

## Implementation notes

`Real.toNearestAbs` compares `r` with the midpoint of the two encodings `k` and `k + 1` around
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
noncomputable def _root_.Real.toNearestAbs (r : ℝ) : ℕ :=
  if (F.absValue (F.floorEnc r) + F.absValue (F.floorEnc r + 1)) / 2 < r then F.floorEnc r + 1
  else if r < (F.absValue (F.floorEnc r) + F.absValue (F.floorEnc r + 1)) / 2 then F.floorEnc r
  else if Even (F.floorEnc r) then F.floorEnc r else F.floorEnc r + 1

/-- The encoding of `r` rounded to nearest with ties to even (IEEE 754 `roundTiesToEven`): that
of `|r|`, with the sign bit set if `r < 0`. -/
noncomputable def _root_.Real.toNearest (r : ℝ) : ℕ :=
  if r < 0 then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + Real.toNearestAbs F (-r)
  else Real.toNearestAbs F r

variable {F}

theorem one_le_infEnc : 1 ≤ F.infEnc := by
  have := Nat.one_lt_two_pow (n := F.exponentBits) (by have := F.he; lia)
  have := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by lia) (by lia))

@[simp]
theorem absValue_zero : F.absValue 0 = 0 := by
  simp [absValue, biasedExp, trailingSig]

/-! ### `floorEnc` -/

theorem floorEnc_lt_infEnc (r : ℝ) : F.floorEnc r < F.infEnc := by
  have := one_le_infEnc (F := F)
  have := Nat.findGreatest_le (P := fun n => F.absValue n ≤ r) (F.infEnc - 1)
  rw [floorEnc]
  lia

theorem absValue_floorEnc_le {r : ℝ} (hr : 0 ≤ r) : F.absValue (F.floorEnc r) ≤ r :=
  Nat.findGreatest_spec (P := fun n => F.absValue n ≤ r) (Nat.zero_le _) (by simpa using hr)

theorem lt_absValue_floorEnc_add_one (r : ℝ) (h : F.floorEnc r + 1 < F.infEnc) :
    r < F.absValue (F.floorEnc r + 1) :=
  not_le.1 (Nat.findGreatest_is_greatest (P := fun n => F.absValue n ≤ r) (n := F.infEnc - 1)
    (Nat.lt_succ_self _) (by lia))

theorem floorEnc_mono {r s : ℝ} (h : r ≤ s) : F.floorEnc r ≤ F.floorEnc s :=
  Nat.findGreatest_mono_left (fun _ hn => hn.trans h) _

/-- If `n` is finite and nonnegative and its value is at most `r`, then `n ≤ floorEnc r`. -/
theorem le_floorEnc {n : ℕ} {r : ℝ} (hn : n < F.infEnc) (h : F.absValue n ≤ r) :
    n ≤ F.floorEnc r :=
  Nat.le_findGreatest (by lia) h

theorem floorEnc_absValue {n : ℕ} (hn : n < F.infEnc) : F.floorEnc (F.absValue n) = n := by
  refine le_antisymm ?_ (le_floorEnc hn le_rfl)
  by_contra h
  have hlt := (floorEnc_lt_infEnc (F := F) (F.absValue n)).trans infEnc_lt
  have := absValue_strictMonoOn (F := F) (infEnc_lt.trans' hn) hlt (not_le.1 h)
  exact absurd (absValue_floorEnc_le (absValue_nonneg n)) (not_le.2 this)

/-- If `r` lies between the values of two consecutive finite encodings `n` and `n + 1`, then
`floorEnc r = n`. -/
theorem floorEnc_eq_of_le_of_lt {r : ℝ} {n : ℕ} (hn : n + 1 < F.infEnc)
    (h₁ : F.absValue n ≤ r) (h₂ : r < F.absValue (n + 1)) : F.floorEnc r = n := by
  refine le_antisymm ?_ (le_floorEnc (by lia) h₁)
  by_contra h
  have hk := floorEnc_lt_infEnc (F := F) r
  have hI := infEnc_lt (F := F)
  have := (absValue_le_absValue_iff (F := F) (m := n + 1) (n := F.floorEnc r) (by lia)
    (by lia)).2 (by lia)
  have := absValue_floorEnc_le (F := F) ((absValue_nonneg n).trans h₁)
  linarith

/-! ### Rounding nonnegative reals -/

theorem _root_.Real.toNearestAbs_eq_or (r : ℝ) :
    Real.toNearestAbs F r = F.floorEnc r ∨ Real.toNearestAbs F r = F.floorEnc r + 1 := by
  unfold Real.toNearestAbs
  split_ifs <;> simp

theorem floorEnc_le_toNearestAbs (r : ℝ) : F.floorEnc r ≤ Real.toNearestAbs F r := by
  rcases Real.toNearestAbs_eq_or (F := F) r with h | h <;> lia

theorem _root_.Real.toNearestAbs_le_infEnc (r : ℝ) : Real.toNearestAbs F r ≤ F.infEnc := by
  have := floorEnc_lt_infEnc (F := F) r
  rcases Real.toNearestAbs_eq_or (F := F) r with h | h <;> lia

theorem _root_.Real.toNearestAbs_lt (r : ℝ) :
    Real.toNearestAbs F r < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) :=
  (Real.toNearestAbs_le_infEnc r).trans_lt infEnc_lt

/-- Every finite nonnegative encoding is the rounding of its own value. -/
theorem _root_.Real.toNearestAbs_absValue {n : ℕ} (hn : n < F.infEnc) :
    Real.toNearestAbs F (F.absValue n) = n := by
  have h := absValue_lt_absValue_add_one (F := F) (n := n) (by have := infEnc_lt (F := F); lia)
  unfold Real.toNearestAbs
  rw [floorEnc_absValue hn, ite_eq_right (by linarith), ite_eq_left (by linarith)]

/-- Rounding is monotone on nonnegative reals. -/
theorem _root_.Real.toNearestAbs_mono {r s : ℝ} (h : r ≤ s) :
    Real.toNearestAbs F r ≤ Real.toNearestAbs F s := by
  rcases (floorEnc_mono (F := F) h).lt_or_eq with hk | hk
  · have := floorEnc_le_toNearestAbs (F := F) s
    rcases Real.toNearestAbs_eq_or (F := F) r with h' | h' <;> lia
  · unfold Real.toNearestAbs
    rw [← hk]
    split_ifs <;> first | lia | linarith

theorem odd_infEnc_sub_one : Odd (F.infEnc - 1) := by
  have : Even F.infEnc := by
    rw [infEnc]
    exact (Nat.even_pow.2 ⟨even_two, F.hm.ne'⟩).mul_left _
  exact Nat.Even.sub_odd one_le_infEnc this odd_one

/-- A nonnegative real rounds to a finite number iff it is below the midpoint between the largest
finite value and `2 ^ (emax + 1)`. -/
theorem _root_.Real.toNearestAbs_lt_infEnc_iff {r : ℝ} :
    Real.toNearestAbs F r < F.infEnc ↔
      r < (F.absValue (F.infEnc - 1) + F.absValue F.infEnc) / 2 := by
  have h1 := one_le_infEnc (F := F)
  have hk := floorEnc_lt_infEnc (F := F) r
  have hlt : F.absValue (F.infEnc - 1) < F.absValue F.infEnc := by
    have := absValue_lt_absValue_add_one (F := F) (n := F.infEnc - 1)
      (by have := infEnc_lt (F := F); lia)
    rwa [Nat.sub_add_cancel h1] at this
  constructor
  · intro h
    by_contra hr
    rw [not_lt] at hr
    have hk' : F.floorEnc r = F.infEnc - 1 :=
      le_antisymm (by lia) (le_floorEnc (by lia) (by linarith))
    revert h
    unfold Real.toNearestAbs
    rw [hk', Nat.sub_add_cancel h1]
    have := (odd_infEnc_sub_one (F := F))
    split_ifs with h₁ h₂ h₃
    · simp
    · linarith
    · exact absurd h₃ (Nat.not_even_iff_odd.2 this)
    · simp
  · intro hr
    rcases Nat.lt_or_ge (F.floorEnc r + 1) F.infEnc with h | h
    · rcases Real.toNearestAbs_eq_or (F := F) r with h' | h' <;> lia
    · have hk' : F.floorEnc r = F.infEnc - 1 := by lia
      unfold Real.toNearestAbs
      rw [hk', Nat.sub_add_cancel h1, ite_eq_right (by linarith), ite_eq_left hr]
      lia

/-- Between the values of two consecutive finite encodings `n` and `n + 1`, rounding chooses by
comparing with their midpoint. -/
theorem _root_.Real.toNearestAbs_of_le_of_lt {r : ℝ} {n : ℕ} (hn : n + 1 < F.infEnc)
    (h₁ : F.absValue n ≤ r) (h₂ : r < F.absValue (n + 1)) :
    Real.toNearestAbs F r =
      if (F.absValue n + F.absValue (n + 1)) / 2 < r then n + 1
      else if r < (F.absValue n + F.absValue (n + 1)) / 2 then n
      else if Even n then n else n + 1 := by
  rw [Real.toNearestAbs, floorEnc_eq_of_le_of_lt hn h₁ h₂]

/-- Rounding to nearest, ties to even, is characterized by its properties: if `r ≥ 0` is below
the overflow threshold, `n` is a finite nonnegative encoding whose value is at least as near to `r`
as that of any other, and `n` is even whenever another one is as near, then `n` is the rounding of
`r`. -/
theorem _root_.Real.toNearestAbs_eq_of_forall {r : ℝ} {n : ℕ} (hr₀ : 0 ≤ r)
    (hr : r < (F.absValue (F.infEnc - 1) + F.absValue F.infEnc) / 2) (hn : n < F.infEnc)
    (hnear : ∀ k < F.infEnc, |F.absValue n - r| ≤ |F.absValue k - r|)
    (htie : ∀ k < F.infEnc, k ≠ n → |F.absValue k - r| = |F.absValue n - r| → Even n) :
    Real.toNearestAbs F r = n := by
  have hk := floorEnc_lt_infEnc (F := F) r
  have hAk := absValue_floorEnc_le (F := F) hr₀
  have hI := infEnc_lt (F := F)
  have hfin := Real.toNearestAbs_lt_infEnc_iff.2 hr
  have e₁ : |F.absValue (F.floorEnc r) - r| = r - F.absValue (F.floorEnc r) := by
    rw [abs_of_nonpos (by linarith)]; ring
  have hle : F.floorEnc r ≤ n := by
    by_contra h
    have := (absValue_lt_absValue_iff (F := F) (by lia) (by lia)).2 (not_le.1 h)
    have h' := hnear _ hk
    rw [e₁, abs_of_nonpos (by linarith)] at h'
    linarith
  rcases Nat.lt_or_ge (F.floorEnc r + 1) F.infEnc with h | h
  · have hAk1 := lt_absValue_floorEnc_add_one r h
    have e₂ : |F.absValue (F.floorEnc r + 1) - r| = F.absValue (F.floorEnc r + 1) - r :=
      abs_of_pos (by linarith)
    have hge : n ≤ F.floorEnc r + 1 := by
      by_contra h'
      have := (absValue_lt_absValue_iff (F := F) (by lia) (by lia)).2 (not_le.1 h')
      have h'' := hnear _ h
      rw [e₂, abs_of_pos (by linarith)] at h''
      linarith
    have h₁ := hnear _ hk
    have h₂ := hnear _ h
    unfold Real.toNearestAbs
    rcases (show n = F.floorEnc r ∨ n = F.floorEnc r + 1 by lia) with rfl | rfl
    · rw [e₁, e₂] at h₂
      have htie' := htie _ h (by lia)
      rw [e₁, e₂] at htie'
      split_ifs with h₃ h₄ h₅
      · linarith
      · rfl
      · rfl
      · exact absurd (htie' (by linarith)) h₅
    · rw [e₁, e₂] at h₁
      have htie' := htie _ hk (by lia)
      rw [e₁, e₂] at htie'
      split_ifs with h₃ h₄ h₅
      · rfl
      · linarith
      · exact absurd h₅ (Nat.even_add_one.1 (htie' (by linarith)))
      · rfl
  · have hn' : n = F.floorEnc r := by lia
    have := floorEnc_le_toNearestAbs (F := F) r
    lia

/-! ### Rounding signed reals -/

theorem _root_.Real.toNearest_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Real.toNearest F r = Real.toNearestAbs F r := by
  simp [Real.toNearest, not_lt.2 hr]

theorem _root_.Real.toNearest_of_neg {r : ℝ} (hr : r < 0) :
    Real.toNearest F r =
      2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) + Real.toNearestAbs F (-r) := by
  simp [Real.toNearest, hr]

@[simp]
theorem _root_.Real.toNearest_zero : Real.toNearest F 0 = 0 := by
  rw [Real.toNearest_of_nonneg le_rfl, ← absValue_zero (F := F),
    Real.toNearestAbs_absValue (by have := one_le_infEnc (F := F); lia)]

theorem sign_toNearest (r : ℝ) :
    F.sign (Real.toNearest F r) = if r < 0 then 1 else 0 := by
  unfold Real.toNearest
  split_ifs
  · exact sign_two_pow_add (Real.toNearestAbs_lt _)
  · exact sign_eq_zero (Real.toNearestAbs_lt _)

theorem absValue_toNearest (r : ℝ) :
    F.absValue (Real.toNearest F r) = F.absValue (Real.toNearestAbs F |r|) := by
  unfold Real.toNearest
  split_ifs with h
  · rw [absValue_two_pow_add, abs_of_neg h]
  · rw [abs_of_nonneg (not_lt.1 h)]

theorem isFinite_toNearest_iff (r : ℝ) :
    F.IsFinite (Real.toNearest F r) ↔ Real.toNearestAbs F |r| < F.infEnc := by
  unfold Real.toNearest
  split_ifs with h
  · rw [isFinite_two_pow_add, isFinite_iff_lt_infEnc (Real.toNearestAbs_lt _), abs_of_neg h]
  · rw [isFinite_iff_lt_infEnc (Real.toNearestAbs_lt _), abs_of_nonneg (not_lt.1 h)]

/-- Rounding never gives a NaN. -/
theorem not_isNaN_toNearest (r : ℝ) : ¬ F.IsNaN (Real.toNearest F r) := by
  rintro ⟨he, ht⟩
  have hfin : ¬ F.IsFinite (Real.toNearest F r) := not_not.2 he
  rw [isFinite_toNearest_iff] at hfin
  have hinf : Real.toNearestAbs F |r| = F.infEnc :=
    le_antisymm (Real.toNearestAbs_le_infEnc _) (not_lt.1 hfin)
  apply ht
  unfold Real.toNearest
  split_ifs with h
  · rw [trailingSig_two_pow_add, ← abs_of_neg h, hinf, trailingSig_infEnc]
  · rw [← abs_of_nonneg (not_lt.1 h), hinf, trailingSig_infEnc]

theorem toReal_toNearest {r : ℝ} (h : F.IsFinite (Real.toNearest F r)) :
    F.toReal (Real.toNearest F r) =
      if r < 0 then -F.absValue (Real.toNearestAbs F (-r))
      else F.absValue (Real.toNearestAbs F r) := by
  have hs := sign_toNearest (F := F) r
  split_ifs at hs ⊢ with hr
  · rw [toReal_of_sign_eq_one h hs, absValue_toNearest, abs_of_neg hr]
  · rw [toReal_of_sign_eq_zero h hs, absValue_toNearest, abs_of_nonneg (not_lt.1 hr)]

/-- Every finite encoding other than `-0` is the rounding of its own value. (`-0` rounds to
`+0`.) -/
theorem _root_.Real.toNearest_toReal {n : ℕ} (hn : n < 2 ^ F.numBits) (hf : F.IsFinite n)
    (h0 : n ≠ 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) :
    Real.toNearest F (F.toReal n) = n := by
  have hN := Nat.two_pow_pos (F.exponentBits + F.mantissaBitsWithoutImplicit)
  have hn' : n < 2 * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by
    rwa [numBits, add_assoc, pow_add, pow_one] at hn
  rcases Nat.lt_or_ge n (2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)) with h | h
  · rw [toReal_of_sign_eq_zero hf (sign_eq_zero h),
      Real.toNearest_of_nonneg (absValue_nonneg _),
      Real.toNearestAbs_absValue ((isFinite_iff_lt_infEnc h).1 hf)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have hm : m < 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by lia
    have hm0 : 0 < m := by lia
    have hpos : 0 < F.absValue m := by
      simpa using absValue_strictMonoOn (F := F) (Set.mem_Iio.2 hN) (Set.mem_Iio.2 hm) hm0
    rw [isFinite_two_pow_add] at hf
    rw [toReal_of_sign_eq_one (isFinite_two_pow_add.2 hf) (sign_two_pow_add hm),
      absValue_two_pow_add, Real.toNearest_of_neg (by linarith), neg_neg,
      Real.toNearestAbs_absValue ((isFinite_iff_lt_infEnc hm).1 hf)]

/-- Rounding is monotone: if `r ≤ s` and both round to finite numbers, the rounding of `r` has
value at most that of `s`. -/
theorem toReal_toNearest_le {r s : ℝ} (h : r ≤ s) (hr : F.IsFinite (Real.toNearest F r))
    (hs : F.IsFinite (Real.toNearest F s)) :
    F.toReal (Real.toNearest F r) ≤ F.toReal (Real.toNearest F s) := by
  have hmono : ∀ {a b : ℝ}, a ≤ b →
      F.absValue (Real.toNearestAbs F a) ≤ F.absValue (Real.toNearestAbs F b) := fun hab =>
    (absValue_le_absValue_iff (Real.toNearestAbs_lt _) (Real.toNearestAbs_lt _)).2
      (Real.toNearestAbs_mono hab)
  rw [toReal_toNearest hr, toReal_toNearest hs]
  have := absValue_nonneg (F := F) (Real.toNearestAbs F (-r))
  have := absValue_nonneg (F := F) (Real.toNearestAbs F (-s))
  have := absValue_nonneg (F := F) (Real.toNearestAbs F r)
  have := absValue_nonneg (F := F) (Real.toNearestAbs F s)
  split_ifs with h₁ h₂ h₂
  · exact neg_le_neg (hmono (by linarith))
  · linarith
  · linarith
  · exact hmono h

end Float.Model.Format
