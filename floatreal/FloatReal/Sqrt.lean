/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import FloatReal.Round
public import X86Float.Theory.SqrtNoTie
public import Mathlib.Analysis.Real.Sqrt

/-!
# `X86Float.Spec.sqrtPos` is `Real.toNearest` of the real square root

`toNat_sqrtPos`: for a positive finite encoding `a`, hardwarefloat's square root gives the
encoding of `Real.toNearest F (√x)`, where `x` is the value of `a`. `Spec.sqrtPos` takes the
integer square root at the quantum `2 ^ Q` of the binade of the result, which gives two consecutive
multiples `lo ≤ √x < hi` of `2 ^ Q`; these are the values of two consecutive encodings, so they
bracket `√x` as `Real.toNearestAbs` does, and both choose the nearer one by comparing with the
midpoint, which `√x` never equals (`X86Float.Spec.sqrtNoTie`).
-/

@[expose] public section

open X86Float Float.Model AsmExternal.FloatBridge

namespace AsmExternal.FloatReal

variable {F : Float.Model.Format}

theorem toNat_sqrtPos (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a : Bits (x86 F)}
    (ha : a.isFinite = true) (hs : a.sign = false) (hz : a.isZero = false) :
    (Spec.sqrtPos (x86 F) .nearestEven (decode a).rat).1.toNat =
      Real.toNearest F (Real.sqrt (F.toReal a.toNat)) := by
  obtain ⟨hnat, hN⟩ := toNat_of_isFinite ha
  rw [hs] at hnat
  simp only [Bool.false_eq_true, ite_false, zero_add] at hnat
  have hN0 : a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac ≠ 0 := by
    intro h
    have := (isZero_iff_of_isFinite ha).2 h
    rw [hz] at this
    exact Bool.false_ne_true this
  generalize a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac = N at hnat hN hN0
  have hI := Format.infEnc_lt (F := F)
  have hxR : (((decode a).rat : ℚ) : ℝ) = F.absValue N := by
    rw [rat_decode ha, hnat, Format.toReal_of_lt_infEnc hN]
  rw [hnat, Format.toReal_of_lt_infEnc hN, ← hxR]
  generalize hxdef : (decode a).rat = x at hxR
  have hnt := Spec.sqrtNoTie a ha hs hz
  simp only [hxdef] at hnt
  have hApos : 0 < F.absValue N := by
    have := (Format.absValue_lt_absValue_iff (F := F) (m := 0) (n := N) (by omega)
      (by omega)).2 (by omega)
    simpa using this
  have hx0R : (0 : ℝ) < x := hxR ▸ hApos
  have hx0 : 0 < x := by exact_mod_cast hx0R
  have hxlt : (x : ℝ) < 2 ^ ((x86 F).emax + 1) := by
    rw [hxR, ← absValue_infEnc_eq]
    exact (Format.absValue_lt_absValue_iff (by omega) hI).2 hN
  obtain ⟨hE1, hE2⟩ := Spec.sqrtNoTie_E_bounds hx0
  generalize hEdef : Int.fdiv (Rat'.log2 x) 2 = E at hE1 hE2
  have hE1' : (2 : ℝ) ^ (2 * E) ≤ x := by simpa using (Rat.cast_le (K := ℝ)).2 hE1
  have hE2' : (x : ℝ) < 2 ^ (2 * E + 2) := by simpa using (Rat.cast_lt (K := ℝ)).2 hE2
  have hsq : ∀ k : ℤ, (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 := fun k => by
    rw [← zpow_natCast, ← zpow_mul]; ring_nf
  have hS1 : (2 : ℝ) ^ E ≤ √(x : ℝ) :=
    (Real.le_sqrt (by positivity) hx0R.le).2 (by rw [← hsq]; exact hE1')
  have hS2 : √(x : ℝ) < 2 ^ (E + 1) :=
    (Real.sqrt_lt' (by positivity)).2 (by rw [← hsq]; ring_nf; ring_nf at hE2'; exact hE2')
  -- the exponent of the result
  have h2E : 2 * E < (x86 F).emax + 1 := by
    have := hE1'.trans_lt hxlt
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
  have hemax : (x86 F).emax = F.exponentBias := rfl
  have hemin : (x86 F).emin = 1 - (F.exponentBias : ℤ) := rfl
  have hbias1 : 1 ≤ F.exponentBias := by
    have := one_le_two_pow_exponentBits_sub_one F
    simp only [Format.exponentBias]; omega
  generalize hQdef : (x86 F).quantumExp E = Q
  have hQ' : Q = max E (1 - (F.exponentBias : ℤ)) - F.mantissaBitsWithoutImplicit := by
    rw [← hQdef, X86Float.Format.quantumExp, hemin, x86_fracBits]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = max E (1 - (F.exponentBias : ℤ)) - (1 - F.exponentBias) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hQj : Q = (j : ℤ) + 1 - F.exponentBias - F.mantissaBitsWithoutImplicit := by omega
  -- the integer square root
  have hy0 : 0 ≤ x / 2 ^ (2 * Q) := by positivity
  have hfl := Int.toNat_of_nonneg (Int.floor_nonneg.2 hy0)
  generalize hKdef : (x / 2 ^ (2 * Q)).floor.toNat = K
  have hK1 : (K : ℚ) ≤ x / 2 ^ (2 * Q) := by
    rw [← hKdef]
    have : (((x / 2 ^ (2 * Q)).floor.toNat : ℤ) : ℚ) ≤ x / 2 ^ (2 * Q) := by
      rw [show (x / 2 ^ (2 * Q)).floor = ⌊x / 2 ^ (2 * Q)⌋ from rfl, hfl]
      exact Int.floor_le _
    exact_mod_cast this
  have hK2 : x / 2 ^ (2 * Q) < K + 1 := by
    rw [← hKdef]
    have : x / 2 ^ (2 * Q) < (((x / 2 ^ (2 * Q)).floor.toNat : ℤ) : ℚ) + 1 := by
      rw [show (x / 2 ^ (2 * Q)).floor = ⌊x / 2 ^ (2 * Q)⌋ from rfl, hfl]
      exact Int.lt_floor_add_one _
    exact_mod_cast this
  have hM1 := Nat.sqrt_le' K
  have hM2 := Nat.lt_succ_sqrt' K
  generalize hMdef : Nat.sqrt K = M at hM1 hM2
  have hQpos : (0 : ℚ) < 2 ^ (2 * Q) := by positivity
  have hlo2 : ((M : ℚ) ^ 2) * 2 ^ (2 * Q) ≤ x := by
    have : (M : ℚ) ^ 2 ≤ x / 2 ^ (2 * Q) := le_trans (by exact_mod_cast hM1) hK1
    rwa [le_div_iff₀ hQpos] at this
  have hhi2 : x < ((M : ℚ) + 1) ^ 2 * 2 ^ (2 * Q) := by
    have h' : (K : ℚ) + 1 ≤ ((M : ℚ) + 1) ^ 2 := by exact_mod_cast hM2
    have : x / 2 ^ (2 * Q) < ((M : ℚ) + 1) ^ 2 := lt_of_lt_of_le hK2 h'
    rwa [div_lt_iff₀ hQpos] at this
  have hlo : (M : ℝ) * 2 ^ Q ≤ √(x : ℝ) := by
    refine (Real.le_sqrt (by positivity) hx0R.le).2 ?_
    have : (((M : ℚ) ^ 2 * 2 ^ (2 * Q) : ℚ) : ℝ) ≤ x := by exact_mod_cast hlo2
    push_cast at this
    rw [hsq] at this
    nlinarith
  have hhi : √(x : ℝ) < ((M : ℝ) + 1) * 2 ^ Q := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    have : (x : ℝ) < ((((M : ℚ) + 1) ^ 2 * 2 ^ (2 * Q) : ℚ) : ℝ) := by exact_mod_cast hhi2
    push_cast at this
    rw [hsq] at this
    nlinarith
  have hQpow : ∀ k : ℕ, (2 : ℝ) ^ (Q + k) = 2 ^ Q * (2 ^ k : ℕ) := fun k => by
    rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  -- the range of `M`
  have hMt : M + 1 ≤ 2 ^ (F.mantissaBitsWithoutImplicit + 1) := by
    have h1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (Q + (F.mantissaBitsWithoutImplicit + 1 : ℕ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    rw [hQpow] at h1
    have h2 : (M : ℝ) * 2 ^ Q < (2 ^ (F.mantissaBitsWithoutImplicit + 1) : ℕ) * 2 ^ Q := by
      linarith
    have h3 := lt_of_mul_lt_mul_right h2 (by positivity)
    exact_mod_cast h3
  have hjM : j = 0 ∨ 2 ^ F.mantissaBitsWithoutImplicit ≤ M := by
    by_cases hEm : 1 - (F.exponentBias : ℤ) ≤ E
    · right
      have hQE : Q + F.mantissaBitsWithoutImplicit = E := by omega
      have h1 : (2 : ℝ) ^ Q * (2 ^ F.mantissaBitsWithoutImplicit : ℕ) < ((M : ℝ) + 1) * 2 ^ Q := by
        rw [← hQpow, hQE]; linarith
      have h2 : ((2 ^ F.mantissaBitsWithoutImplicit : ℕ) : ℝ) < (M : ℝ) + 1 := by
        rw [mul_comm] at h1; exact lt_of_mul_lt_mul_right h1 (by positivity)
      have h3 : 2 ^ F.mantissaBitsWithoutImplicit < M + 1 := by exact_mod_cast h2
      omega
    · left; omega
  have hn1 : j * 2 ^ F.mantissaBitsWithoutImplicit + M + 1 < F.infEnc := by
    have h2e := two_pow_exponentBits F
    have hB : F.exponentBias + 1 = 2 ^ (F.exponentBits - 1) := by
      have := one_le_two_pow_exponentBits_sub_one F
      simp only [Format.exponentBias]; omega
    rw [hemax] at h2E
    have hj3 : j + 3 ≤ 2 ^ F.exponentBits - 1 := by
      rcases le_total E (1 - (F.exponentBias : ℤ)) with h | h
      · rw [max_eq_right h] at hj; omega
      · rw [max_eq_left h] at hj; omega
    unfold Format.infEnc
    have hT := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
    calc j * 2 ^ F.mantissaBitsWithoutImplicit + M + 1
        ≤ j * 2 ^ F.mantissaBitsWithoutImplicit + 2 * 2 ^ F.mantissaBitsWithoutImplicit := by
          rw [pow_succ] at hMt; omega
      _ = (j + 2) * 2 ^ F.mantissaBitsWithoutImplicit := by ring
      _ < (2 ^ F.exponentBits - 1) * 2 ^ F.mantissaBitsWithoutImplicit :=
          Nat.mul_lt_mul_of_pos_right (by omega) hT
  -- the two candidates are the values of consecutive encodings
  set n := j * 2 ^ F.mantissaBitsWithoutImplicit + M with hn
  have hAn : F.absValue n = (M : ℝ) * 2 ^ Q := by
    rw [hn, Format.absValue_mul_add (by omega) hjM (by omega), hQj]
  have hAn1 : F.absValue (n + 1) = ((M : ℝ) + 1) * 2 ^ Q := by
    rw [hn, add_assoc, Format.absValue_mul_add hMt (hjM.imp id (fun h => by omega)) (by omega),
      hQj]
    push_cast; ring
  have hround : ∀ k, k < F.infEnc → Real.toNearest F (F.absValue k) = k := fun k hk => by
    rw [Real.toNearest_of_nonneg (Format.absValue_nonneg k), Real.toNearestAbs_absValue hk]
  -- both sides
  have hL : (Spec.sqrtPos (x86 F) .nearestEven x).1 =
      (roundBits (x86 F) .nearestEven (Spec.sqrtChoose .nearestEven x Q).1).1 := by
    rw [← hQdef, ← hEdef]; rfl
  have hC : (Spec.sqrtChoose .nearestEven x Q).1 =
      if (M : ℚ) * 2 ^ Q * ((M : ℚ) * 2 ^ Q) = x then (M : ℚ) * 2 ^ Q
      else if x < ((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2 *
          (((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2) then (M : ℚ) * 2 ^ Q
      else ((M : ℚ) + 1) * 2 ^ Q := by
    rw [← hMdef, ← hKdef]; rfl
  have hR : Real.toNearest F √(x : ℝ) = Real.toNearestAbs F √(x : ℝ) :=
    Real.toNearest_of_nonneg (Real.sqrt_nonneg _)
  rw [Real.toNearestAbs_of_le_of_lt hn1 (hAn ▸ hlo) (hAn1 ▸ hhi), hAn, hAn1] at hR
  rw [hL]
  show (encode (round (x86 F) .nearestEven _).1).toNat = _
  rw [toNat_encode_round hM, hC, hR]
  have hmid : (0 : ℝ) < ((M : ℝ) * 2 ^ Q + ((M : ℝ) + 1) * 2 ^ Q) / 2 := by positivity
  have hnt' := hnt Q (Or.inl (by rw [← hQdef, ← hEdef]))
  simp only [Spec.sqrtCandidates, hKdef, hMdef] at hnt'
  have e₁ : (((M : ℚ) * 2 ^ Q : ℚ) : ℝ) = F.absValue n := by rw [hAn]; simp
  have e₂ : ((((M : ℚ) + 1) * 2 ^ Q : ℚ) : ℝ) = F.absValue (n + 1) := by rw [hAn1]; simp
  have hn' : n < F.infEnc := by omega
  have hmid2 : ∀ y : ℚ, (y : ℝ) < (((M : ℝ) * 2 ^ Q + ((M : ℝ) + 1) * 2 ^ Q) / 2) ^ 2 ↔
      y < ((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2 *
        (((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2) := fun y => by
    rw [← Rat.cast_lt (K := ℝ)]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_ofNat, sq]
    simp
  by_cases hex : (M : ℚ) * 2 ^ Q * ((M : ℚ) * 2 ^ Q) = x
  · rw [ite_eq_left hex, e₁, hround n hn']
    have hsx : √(x : ℝ) = (M : ℝ) * 2 ^ Q := by
      rw [← hex]
      have : ((((M : ℚ) * 2 ^ Q * ((M : ℚ) * 2 ^ Q)) : ℚ) : ℝ) = ((M : ℝ) * 2 ^ Q) ^ 2 := by
        simp [sq]
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hsx, ite_eq_right (by linarith), ite_eq_left (by linarith)]
  rw [ite_eq_right hex]
  by_cases hlt : x < ((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2 *
      (((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2)
  · rw [ite_eq_left hlt, e₁, hround n hn']
    have h := (Real.sqrt_lt' hmid).2 ((hmid2 x).2 hlt)
    rw [ite_eq_right (by linarith), ite_eq_left h]
  · rw [ite_eq_right hlt, e₂, hround (n + 1) hn1]
    have hgt : ((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2 *
        (((M : ℚ) * 2 ^ Q + ((M : ℚ) + 1) * 2 ^ Q) / 2) < x :=
      lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hnt')
    have h : ((M : ℝ) * 2 ^ Q + ((M : ℝ) + 1) * 2 ^ Q) / 2 < √(x : ℝ) := by
      refine (Real.lt_sqrt hmid.le).2 ?_
      have := (Rat.cast_lt (K := ℝ)).2 hgt
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        Rat.cast_ofNat] at this
      simpa [sq] using this
    rw [ite_eq_left h]

end AsmExternal.FloatReal
