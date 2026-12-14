/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat
public import Mathlib.Data.Rat.Cast.Lemmas
public import Challenge.Value
public import Challenge.Round

/-! # `Float32` over the reals, and example 3's exact rational definitions

The library `MathlibFloat` (which depends on Mathlib only) gives `Float32.toReal`,
`Float32.IsFinite`, `Float32.IsPositiveNormal` and `Real.toNearestFloat32`. This file proves that
they agree with the exact rational definitions of `Challenge.Value` and `Challenge.Round`:
* `Float32.toRat?_eq_some_iff`: `x.toRat? = some v` iff `x` is finite with `x.toReal = v`;
* `Float32.isPositiveNormal_eq_true_iff`, `Float32.isFiniteBits_eq_true_iff`: the Boolean
  classifications agree with the propositions;
* `Challenge.roundNearestEvenCut_eq`: `roundNearestEvenCut` of the cuts of a real `r` is
  `r.toNearestFloat32`; in particular `Challenge.roundRat_eq`.
-/

@[expose] public section

open Float.Model

namespace Challenge

/-- `finiteValue` of the fields of a binary32 encoding is its absolute value. -/
theorem finiteValue_eq_absValue (n : ℕ) :
    (finiteValue (Format.binary32.biasedExp n) (Format.binary32.trailingSig n) : ℝ) =
      Format.binary32.absValue n := by
  have hb : Format.binary32.exponentBias = 127 := rfl
  simp only [finiteValue, Format.absValue, hb]
  split_ifs with h
  · rw [Rat.mkRat_eq_div]
    push_cast
    norm_num [zpow_neg]
    ring
  · have : ((Format.binary32.biasedExp n : ℤ) - ((127 : ℕ) : ℤ) -
        ((Format.binary32.mantissaBitsWithoutImplicit : ℕ) : ℤ)) =
        (Format.binary32.biasedExp n : ℤ) - ((150 : ℕ) : ℤ) := by push_cast; omega
    rw [Rat.mkRat_eq_div, this, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    push_cast
    ring

/-- The value of a nonnegative encoding is its absolute value. -/
theorem encodingValue_eq_absValue {n : ℕ} (hn : n < 2 ^ 31) :
    (encodingValue n : ℝ) = Format.binary32.absValue n := by
  rw [← finiteValue_eq_absValue, encodingValue, Format.biasedExp_eq_div hn]
  rfl

end Challenge

namespace Float32

theorem expField_eq (x : Float32) : x.expField = Format.binary32.biasedExp x.toBits.toNat := rfl

theorem fracField_eq (x : Float32) : x.fracField = Format.binary32.trailingSig x.toBits.toNat :=
  rfl

theorem signField_eq_true_iff (x : Float32) :
    x.signField = true ↔ Format.binary32.sign x.toBits.toNat = 1 := by
  have := x.toBits.toNat_lt
  simp only [signField, decide_eq_true_eq, Format.sign]
  norm_num
  omega

theorem isFiniteBits_eq_true_iff (x : Float32) : x.isFiniteBits = true ↔ x.IsFinite := by
  simp [isFiniteBits, IsFinite, Format.IsFinite, expField_eq]

theorem isPositiveNormal_eq_true_iff (x : Float32) :
    x.isPositiveNormal = true ↔ x.IsPositiveNormal := by
  have := Format.sign_le_one (F := Format.binary32) x.toBits.toNat
  simp only [isPositiveNormal, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    IsPositiveNormal, Format.IsNormal, ← expField_eq]
  rw [← Bool.not_eq_true, signField_eq_true_iff]
  norm_num
  omega

/-- The exact rational value of `x` is its real value. -/
theorem toRat?_eq_some_iff (x : Float32) (v : ℚ) :
    x.toRat? = some v ↔ x.IsFinite ∧ x.toReal = v := by
  have hf : x.IsFinite ↔ ¬ x.expField = 255 := by
    simp [IsFinite, Format.IsFinite, expField_eq]
  have hval : ∀ hfin : x.IsFinite, x.toReal =
      ((if x.signField then -Challenge.finiteValue x.expField x.fracField else
        Challenge.finiteValue x.expField x.fracField : ℚ) : ℝ) := by
    intro hfin
    rw [expField_eq, fracField_eq]
    by_cases hs : x.signField = true
    · rw [toReal, Format.toReal_of_sign_eq_one hfin ((signField_eq_true_iff x).1 hs),
        ite_eq_left hs]
      push_cast
      rw [Challenge.finiteValue_eq_absValue]
    · have : Format.binary32.sign x.toBits.toNat = 0 := by
        have := Format.sign_le_one (F := Format.binary32) x.toBits.toNat
        rw [signField_eq_true_iff] at hs
        omega
      rw [toReal, Format.toReal_of_sign_eq_zero hfin this, ite_eq_right hs,
        Challenge.finiteValue_eq_absValue]
  unfold toRat?
  by_cases h : x.expField = 255
  · rw [ite_eq_left h]
    refine ⟨fun h' => (by cases h'), fun ⟨hfin, _⟩ => absurd h (hf.1 hfin)⟩
  · rw [ite_eq_right h]
    have hfin : x.IsFinite := hf.2 h
    rw [hval hfin]
    simp only [Option.some.injEq, hfin, true_and]
    exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩

theorem toRat?_eq_none_iff (x : Float32) : x.toRat? = none ↔ ¬ x.IsFinite := by
  rw [← isFiniteBits_eq_true_iff, ← toRat?_isSome_iff]
  simp

/-- The real value of a finite `x` is its exact rational value. -/
theorem exists_toRat?_eq_some {x : Float32} (h : x.IsFinite) : ∃ v, x.toRat? = some v :=
  Option.isSome_iff_exists.1 ((toRat?_isSome_iff x).2 ((isFiniteBits_eq_true_iff x).2 h))

end Float32

namespace Challenge

/-- The binary search `lastNotAbove` finds the largest encoding below `hi` whose value is at most
`r`, given the cut `above q ↔ r < q`. -/
theorem lastNotAbove_spec {r : ℝ} (above : ℚ → Prop) [DecidablePred above]
    (ha : ∀ q, above q ↔ r < q) (fuel lo hi : ℕ) (hlo : (encodingValue lo : ℝ) ≤ r)
    (hlohi : lo < hi)
    (hhi : hi ≤ infEncoding) (hgt : ∀ n, hi ≤ n → n < infEncoding → r < encodingValue n)
    (hfuel : hi - lo ≤ 2 ^ fuel) :
    (encodingValue (lastNotAbove above fuel lo hi) : ℝ) ≤ r ∧
      lastNotAbove above fuel lo hi < hi ∧
      ∀ n, lastNotAbove above fuel lo hi < n → n < infEncoding → r < encodingValue n := by
  have hmono : ∀ m n, m ≤ n → n < infEncoding →
      (encodingValue m : ℝ) ≤ encodingValue n := by
    intro m n hmn hn
    have : infEncoding < 2 ^ 31 := by decide
    rw [encodingValue_eq_absValue (by omega), encodingValue_eq_absValue (by omega)]
    exact (Format.absValue_le_absValue_iff (by simp; omega) (by simp; omega)).2 hmn
  induction fuel generalizing lo hi with
  | zero =>
    simp only [lastNotAbove]
    refine ⟨hlo, hlohi, fun n hn hn' => hgt n (by simp at hfuel; omega) hn'⟩
  | succ fuel ih =>
    simp only [lastNotAbove]
    split_ifs with h₁ h₂
    · exact ⟨hlo, hlohi, fun n hn hn' => hgt n (by omega) hn'⟩
    · rw [ha] at h₂
      obtain ⟨h₃, h₄, h₅⟩ := ih lo ((lo + hi) / 2) hlo (by omega) (by omega)
        (fun n hn hn' => by
          rcases Nat.lt_or_ge n hi with h | h
          · exact h₂.trans_le (hmono _ _ hn hn')
          · exact hgt n h hn')
        (by rw [pow_succ] at hfuel; omega)
      exact ⟨h₃, by omega, h₅⟩
    · rw [ha, not_lt] at h₂
      exact ih ((lo + hi) / 2) hi h₂ (by omega) hhi hgt (by rw [pow_succ] at hfuel; omega)

theorem infEncoding_eq : infEncoding = Format.binary32.infEnc := rfl

/-- `roundNonneg` of the cuts of `r ≥ 0` is `r.toNearestAbs Format.binary32`. -/
theorem roundNonneg_eq {r : ℝ} (hr : 0 ≤ r) (below above : ℚ → Prop) [DecidablePred below]
    [DecidablePred above] (hb : ∀ q, below q ↔ (q : ℝ) < r) (ha : ∀ q, above q ↔ r < q) :
    roundNonneg below above = Real.toNearestAbs Format.binary32 r := by
  have h31 : infEncoding < 2 ^ 31 := by decide
  obtain ⟨h₁, h₂, h₃⟩ := lastNotAbove_spec above ha 32 0 infEncoding
    (by simpa [encodingValue, finiteValue] using hr) (by decide) le_rfl (by omega) (by decide)
  have hk : lastNotAbove above 32 0 infEncoding = Format.binary32.floorEnc r := by
    rw [Format.floorEnc, eq_comm, Nat.findGreatest_eq_iff]
    refine ⟨by rw [← infEncoding_eq]; omega, fun _ => ?_, fun n hn hn' => ?_⟩
    · rwa [← encodingValue_eq_absValue (by omega)]
    · rw [← infEncoding_eq] at hn'
      rw [not_le, ← encodingValue_eq_absValue (by omega)]
      exact h₃ n hn (by omega)
  have hk' : Format.binary32.floorEnc r < infEncoding := Format.floorEnc_lt_infEnc r
  simp only [roundNonneg, hk, hb, ha, Real.toNearestAbs]
  push_cast
  rw [encodingValue_eq_absValue (by omega), encodingValue_eq_absValue (by omega)]
  simp only [Nat.even_iff]

/-- `roundNearestEvenCut` of the cuts of a real `r` is `r.toNearestFloat32`. -/
theorem roundNearestEvenCut_eq {r : ℝ} (below above : ℚ → Prop) [DecidablePred below]
    [DecidablePred above] (hb : ∀ q, below q ↔ (q : ℝ) < r) (ha : ∀ q, above q ↔ r < q) :
    roundNearestEvenCut below above = Real.toNearestFloat32 r := by
  rw [roundNearestEvenCut, Real.toNearestFloat32, Real.toNearest]
  split_ifs with h₁ h₂ h₂
  · rw [roundNonneg_eq (r := -r) (by linarith) _ _
      (fun q => by rw [ha]; push_cast; constructor <;> intro <;> linarith)
      (fun q => by rw [hb]; push_cast; constructor <;> intro <;> linarith)]
    rfl
  · rw [ha] at h₁; push_cast at h₁; exact absurd h₁ h₂
  · rw [ha] at h₁; push_cast at h₁; exact absurd h₂ h₁
  · rw [roundNonneg_eq (not_lt.1 h₂) _ _ hb ha]

/-- `roundRat q` is `(q : ℝ).toNearestFloat32`. -/
theorem roundRat_eq (q : ℚ) : roundRat q = Real.toNearestFloat32 q :=
  roundNearestEvenCut_eq _ _ (fun _ => Rat.cast_lt.symm) (fun _ => Rat.cast_lt.symm)

end Challenge
