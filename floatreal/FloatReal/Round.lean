/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import FloatReal.Encoding

/-!
# `X86Float.round` is `Real.toNearest`

`toNat_encode_round`: for a core format `F` with at least two trailing significand bits, the
encoding of hardwarefloat's rounding of a rational `q` to nearest, ties to even, is
`MathlibFloat`'s rounding `Real.toNearest F` of `(q : ℝ)`. Both are characterized as the nearest
representable value with ties to even and overflow at the same threshold:
`X86Float.round_nearestEven_spec` for the first, and `Real.toNearestAbs_eq_of_forall` for the
second.
-/

@[expose] public section

open X86Float Float.Model AsmExternal.FloatBridge

namespace AsmExternal.FloatReal

variable {F : Float.Model.Format}

theorem absValue_infEnc_sub_one (hM : 2 ≤ F.mantissaBitsWithoutImplicit) :
    F.absValue (F.infEnc - 1) = (((x86 F).maxFiniteRat : ℚ) : ℝ) := by
  have h := maxFinite_toRat? (x86_wf F hM) false
  have hr : (Value.maxFinite (x86 F) false).rat = (x86 F).maxFiniteRat := by
    simp [Value.rat, h, Value.signRat]
  have hT := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  have hE := Nat.one_lt_two_pow (n := F.exponentBits) (by have := F.he; omega)
  have hbe : 2 ^ F.exponentBits - 1 - 1 < 2 ^ F.exponentBits := by omega
  have hm : 2 ^ F.mantissaBitsWithoutImplicit - 1 < 2 ^ F.mantissaBitsWithoutImplicit := by omega
  rw [← hr, Value.maxFinite, rat_finite false (by simpa [X86Float.Format.maxBExp, x86_e] using hbe)
    (by simp [x86_fracBits])]
  simp only [X86Float.Format.maxBExp, x86_e, x86_fracBits, Bool.false_eq_true, ite_false,
    one_mul]
  congr 1
  unfold Format.infEnc
  have : (2 ^ F.exponentBits - 1 - 1) * 2 ^ F.mantissaBitsWithoutImplicit +
      2 ^ F.mantissaBitsWithoutImplicit = (2 ^ F.exponentBits - 1) * 2 ^ F.mantissaBitsWithoutImplicit := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

theorem absValue_infEnc_eq :
    F.absValue F.infEnc = ((2 : ℝ) ^ ((x86 F).emax + 1)) := by
  rw [Format.absValue_infEnc]
  congr 1
  have h := two_pow_exponentBits F
  have := one_le_two_pow_exponentBits_sub_one F
  simp only [X86Float.Format.emax, x86_bias, Format.exponentBias]
  omega

/-- hardwarefloat's overflow threshold is `MathlibFloat`'s. -/
theorem overflowThreshold_eq (hM : 2 ≤ F.mantissaBitsWithoutImplicit) :
    (((x86 F).overflowThreshold : ℚ) : ℝ) =
      (F.absValue (F.infEnc - 1) + F.absValue F.infEnc) / 2 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Grid.pow_emax_succ_sub (x86_wf F hM))
  simp only [Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat] at h
  rw [absValue_infEnc_sub_one hM, absValue_infEnc_eq, X86Float.Format.overflowThreshold]
  have e : (2 : ℝ) ^ (x86 F).maxQuantumExp = 2 * 2 ^ ((x86 F).maxQuantumExp - 1) := by
    rw [← zpow_one_add₀ (by norm_num)]; ring_nf
  push_cast
  linarith

theorem abs_signMul_sub {q : ℝ} (x : ℝ) :
    |(if q < 0 then -1 else 1) * x - q| = |x - (|q|)| := by
  split_ifs with h
  · rw [abs_of_neg h, ← abs_neg]; ring_nf
  · rw [abs_of_nonneg (not_lt.1 h)]; ring_nf

theorem even_mul_add_iff {be m : ℕ} (hM : 1 ≤ F.mantissaBitsWithoutImplicit) :
    Even (be * 2 ^ F.mantissaBitsWithoutImplicit + m) ↔ Even m := by
  have : Even (be * 2 ^ F.mantissaBitsWithoutImplicit) :=
    (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_left _
  rw [Nat.even_add]
  exact ⟨fun h => h.1 this, fun h => ⟨fun _ => h, fun _ => this⟩⟩

theorem toNat_encode_zero (s : Bool) :
    (encode (Value.zero s : Value (x86 F))).toNat =
      if s then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  rw [Value.zero, encode, toNat_ofFields s (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
  simp

theorem toNearest_zero : Real.toNearest F 0 = 0 := by
  have h1 := Format.one_le_infEnc (F := F)
  have h := Real.toNearest_toReal (F := F) (n := 0) (Nat.two_pow_pos _)
    ((Format.isFinite_iff_lt_infEnc (Nat.two_pow_pos _)).2 (by omega)) (Nat.two_pow_pos _).ne
  rwa [Format.toReal_of_lt_infEnc (by omega), Format.absValue_zero] at h

/-- **Rounding to nearest, ties to even, is `Real.toNearest`.** hardwarefloat's rounding of a
rational number to the format `x86 F` gives the encoding `MathlibFloat` gives to it as a real
number. -/
theorem toNat_encode_round (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (q : ℚ) :
    (encode (round (x86 F) .nearestEven q).1).toNat = Real.toNearest F q := by
  have hf := x86_wf F hM
  have R := round_nearestEven_spec hf
  have hI := Format.infEnc_lt (F := F)
  by_cases hq0 : q = 0
  · subst hq0
    rw [round_zero, Rat.cast_zero, toNearest_zero, toNat_encode_zero]
    rfl
  have hsign := R.sign q hq0
  have hvalid := R.valid q
  have hT := overflowThreshold_eq hM
  have hN : Real.toNearest F q =
      (if decide (q < 0) then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0) +
        Real.toNearestAbs F |(q : ℝ)| := by
    by_cases h : q < 0
    · have h' : (q : ℝ) < 0 := by exact_mod_cast h
      rw [Real.toNearest_of_neg h', abs_of_neg h', decide_eq_true h]; simp
    · have h' : 0 ≤ (q : ℝ) := by exact_mod_cast not_lt.1 h
      rw [Real.toNearest_of_nonneg h', abs_of_nonneg h', decide_eq_false h]; simp
  rw [hN]
  by_cases hov : (x86 F).overflowThreshold ≤ q.abs
  · have h : (round (x86 F) .nearestEven q).1 = .inf (decide (q < 0)) := R.overflow q hov
    rw [h, toNat_encode_inf]
    congr 1
    have h1 : ¬ Real.toNearestAbs F |(q : ℝ)| < F.infEnc := by
      rw [Real.toNearestAbs_lt_infEnc_iff, ← hT, ← cast_rat_abs, not_lt]
      exact_mod_cast hov
    exact (le_antisymm (Real.toNearestAbs_le_infEnc _) (not_lt.1 h1)).symm
  obtain ⟨r, hr, hnear, heven⟩ := R.finite q (lt_of_not_ge hov)
  generalize (round (x86 F) .nearestEven q).1 = v at hr heven hsign hvalid ⊢
  cases v with
  | inf => simp [Value.toRat?] at hr
  | nan => simp [Value.toRat?] at hr
  | finite s be m =>
    obtain ⟨hbe, hm⟩ := hvalid
    simp only [X86Float.Format.maxBExp, x86_e, x86_fracBits] at hbe hm
    have hbe' : be < 2 ^ F.exponentBits := by omega
    have hn := lt_infEnc_of_lt (F := F) hbe hm
    simp only [Value.sign] at hsign
    subst hsign
    rw [encode, toNat_ofFields _ hbe' hm]
    congr 1
    symm
    have hr' : r = (Value.finite (decide (q < 0)) be m : Value (x86 F)).rat := by
      simp [Value.rat, hr]
    have hσ : (if decide (q < 0) = true then (-1 : ℝ) else 1) = if (q : ℝ) < 0 then -1 else 1 := by
      simp only [decide_eq_true_eq, Rat.cast_lt_zero]
    have hrR : (r : ℝ) =
        (if (q : ℝ) < 0 then -1 else 1) * F.absValue (be * 2 ^ F.mantissaBitsWithoutImplicit + m) := by
      rw [hr', rat_finite _ hbe' hm, hσ]
    have hdist : ∀ k < F.infEnc,
        |(((valueOf (decide (q < 0)) k : Value (x86 F)).rat - q : ℚ) : ℝ)| =
          |F.absValue k - (|(q : ℝ)|)| := by
      intro k hk
      rw [Rat.cast_sub, rat_valueOf _ hk, hσ, abs_signMul_sub]
    have hdist₀ : |((r - q : ℚ) : ℝ)| =
        |F.absValue (be * 2 ^ F.mantissaBitsWithoutImplicit + m) - (|(q : ℝ)|)| := by
      rw [Rat.cast_sub, hrR, abs_signMul_sub]
    refine Real.toNearestAbs_eq_of_forall (abs_nonneg _) ?_ hn ?_ ?_
    · rw [← hT, ← cast_rat_abs]
      exact_mod_cast lt_of_not_ge hov
    · intro k hk
      have h := hnear.2 _ (representable_valueOf (decide (q < 0)) hk)
      rw [rat_abs_eq, rat_abs_eq] at h
      have h' : |((r - q : ℚ) : ℝ)| ≤
          |(((valueOf (decide (q < 0)) k : Value (x86 F)).rat - q : ℚ) : ℝ)| := by
        rw [← Rat.cast_abs, ← Rat.cast_abs]; exact_mod_cast h
      rwa [hdist₀, hdist k hk] at h'
    · intro k hk hne heq
      have hy : IsNearest (x86 F) q (valueOf (decide (q < 0)) k : Value (x86 F)).rat := by
        refine ⟨representable_valueOf _ hk, fun y hy => ?_⟩
        have h := hnear.2 y hy
        rw [rat_abs_eq, rat_abs_eq] at h ⊢
        have e : |((valueOf (decide (q < 0)) k : Value (x86 F)).rat - q)| = |r - q| := by
          have := (hdist k hk).trans (heq.trans hdist₀.symm)
          rw [← Rat.cast_abs, ← Rat.cast_abs] at this
          exact_mod_cast this
        rw [e]; exact h
      have hne' : (valueOf (decide (q < 0)) k : Value (x86 F)).rat ≠ r := by
        intro h
        apply hne
        have h' := congrArg (fun x : ℚ => (x : ℝ)) h
        rw [rat_valueOf _ hk, hσ, hrR] at h'
        have h'' : F.absValue k = F.absValue (be * 2 ^ F.mantissaBitsWithoutImplicit + m) := by
          split_ifs at h' <;> linarith
        exact Format.absValue_strictMonoOn.injOn (Set.mem_Iio.2 (hk.trans hI))
          (Set.mem_Iio.2 (hn.trans hI)) h''
      have h := heven _ hy hne'
      rw [even_mul_add_iff (by omega), Nat.even_iff]
      simp only [Value.sig] at h
      split_ifs at h
      · exact h
      · obtain ⟨c, hc⟩ : 2 ∣ 2 ^ F.mantissaBitsWithoutImplicit := dvd_pow_self 2 (by omega)
        rw [x86_fracBits, hc] at h
        omega

end AsmExternal.FloatReal
