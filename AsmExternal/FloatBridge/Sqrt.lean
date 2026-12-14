/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Ops
public import X86Float.Theory.SqrtNoTie

@[expose] public section

/-!
# Square root

`pack_sqrt` is the square-root analogue of `pack_mul`. Core takes the integer square root at an
exponent below the result quantum and rounds it with a sticky accuracy; `Ref.sqrtPos` chooses the
nearest multiple of the result quantum directly. They agree because the exact square root of a
positive finite value is never a midpoint (`Spec.sqrtNoTie_core`).
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

/-! ### Integer square roots -/

theorem natSqrt_spec (X : Nat) : Nat.sqrt X * Nat.sqrt X ≤ X ∧ X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := by
  refine ⟨Nat.sqrt_le X, ?_⟩
  false_or_by_contra
  rename_i h
  have := Ref.le_natSqrt (Nat.le_of_not_lt h)
  omega

theorem natSqrt_eq_of {X r : Nat} (h1 : r * r ≤ X) (h2 : X < (r + 1) * (r + 1)) : Nat.sqrt X = r := by
  have a := Ref.le_natSqrt h1
  have ⟨b, _⟩ := natSqrt_spec X
  false_or_by_contra
  rename_i hc
  have : (r + 1) * (r + 1) ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem natSqrt_div (X P : Nat) (hP : 0 < P) : Nat.sqrt (X / (P * P)) = Nat.sqrt X / P := by
  have ⟨h1, h2⟩ := natSqrt_spec X
  generalize Nat.sqrt X = R at h1 h2
  have hR := Nat.div_add_mod R P
  have hu := Nat.mod_lt R hP
  generalize R / P = m at hR
  generalize R % P = u at hR hu
  subst hR
  apply natSqrt_eq_of
  · rw [Nat.le_div_iff_mul_le (Nat.mul_pos hP hP)]
    calc m * m * (P * P) = (P * m) * (P * m) := by grind
      _ ≤ (P * m + u) * (P * m + u) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ X := h1
  · rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hP)]
    calc X < (P * m + u + 1) * (P * m + u + 1) := h2
      _ ≤ (P * (m + 1)) * (P * (m + 1)) := Nat.mul_le_mul (by rw [Nat.mul_succ]; omega)
          (by rw [Nat.mul_succ]; omega)
      _ = (m + 1) * (m + 1) * (P * P) := by grind

theorem log2_natSqrt (X : Nat) (hX : 0 < X) : (Nat.sqrt X).log2 = X.log2 / 2 := by
  have ⟨h1, h2⟩ := natSqrt_spec X
  have hR : 0 < Nat.sqrt X := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt X) with h | h
    · rw [h] at h2; omega
    · exact h
  generalize Nat.sqrt X = R at h1 h2 hR
  have l1 := Nat.log2_self_le (Nat.ne_of_gt hR)
  have l2 := @Nat.lt_log2_self R
  generalize R.log2 = L at l1 l2
  have a : 2 ^ (2 * L) ≤ X := by
    calc 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ R * R := Nat.mul_le_mul l1 l1
      _ ≤ X := h1
  have b : X < 2 ^ (2 * L + 2) := by
    calc X < (R + 1) * (R + 1) := h2
      _ ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul l2 l2
      _ = 2 ^ (2 * L + 2) := by rw [← Nat.pow_add]; congr 1; omega
  have c1 : 2 * L ≤ X.log2 := (Nat.le_log2 (by omega)).2 a
  have c2 : X.log2 < 2 * L + 2 := (Nat.log2_lt (by omega)).2 b
  omega

/-- Core's choice of the root (with its quarter-unit code) at a finer quantum, rounded to nearest
even at the coarser one, is `Ref.sqrtChoose`'s nearest choice, given that the exact root is not a
midpoint. Here `X / P ^ 2 = N / D` is the radicand at the coarser quantum. -/
theorem sqrt_choice (neg : Bool) (X N D P : Nat) (hD : 0 < D) (hP : 0 < P)
    (hXD : X * D = N * (P * P))
    (hnt : 4 * X ≠ ((2 * (Nat.sqrt X / P) + 1) * P) * ((2 * (Nat.sqrt X / P) + 1) * P)) :
    (Ref.roundDiv .nearestEven neg (4 * Nat.sqrt X +
        (if X - Nat.sqrt X * Nat.sqrt X = 0 then 0
          else if X - Nat.sqrt X * Nat.sqrt X ≤ Nat.sqrt X then 1 else 3)) (P * 4)).1 =
      (if Nat.sqrt (N / D) * Nat.sqrt (N / D) * D = N then Nat.sqrt (N / D)
        else if 4 * N < (2 * Nat.sqrt (N / D) + 1) * (2 * Nat.sqrt (N / D) + 1) * D then
          Nat.sqrt (N / D) else Nat.sqrt (N / D) + 1) := by
  have hPP : 0 < P * P := Nat.mul_pos hP hP
  have hND : N / D = X / (P * P) := by
    rw [← Nat.mul_div_mul_right N D hPP, ← hXD, Nat.mul_comm D (P * P),
      Nat.mul_div_mul_right X (P * P) hD]
  rw [hND, natSqrt_div X P hP]
  -- exactness and the nearest test, in terms of `X`
  have hex : ∀ m : Nat, m * m * D = N ↔ m * m * (P * P) = X := by
    intro m
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_right hD
      rw [hXD, ← h]; grind
    · intro h
      apply Nat.eq_of_mul_eq_mul_right hPP
      rw [← hXD, ← h]; grind
  have hnear : ∀ m : Nat, 4 * N < (2 * m + 1) * (2 * m + 1) * D ↔
      4 * X < ((2 * m + 1) * P) * ((2 * m + 1) * P) := by
    intro m
    have e1 : 4 * N * (P * P) = 4 * X * D := by rw [Nat.mul_assoc, ← hXD]; grind
    have e2 : (2 * m + 1) * (2 * m + 1) * D * (P * P) =
        (2 * m + 1) * P * ((2 * m + 1) * P) * D := by grind
    rw [← Nat.mul_lt_mul_right (a := P * P) hPP, e1, e2]
    exact Nat.mul_lt_mul_right hD
  simp only [hex, hnear]
  have ⟨h1, h2⟩ := natSqrt_spec X
  generalize Nat.sqrt X = R at h1 h2 hnt ⊢
  have hR := Nat.div_add_mod R P
  have hu := Nat.mod_lt R hP
  generalize R / P = m at hR hnt ⊢
  generalize R % P = u at hR hu
  -- the remainder decomposition
  have hrem : X = R * R + (X - R * R) := by omega
  generalize X - R * R = rem at hrem ⊢
  have hrem2 : rem ≤ 2 * R := by
    have : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by grind
    omega
  have hc : (if rem = 0 then 0 else if rem ≤ R then 1 else 3) < 4 := by
    split
    · omega
    · split <;> omega
  generalize hcd : (if rem = 0 then 0 else if rem ≤ R then 1 else 3) = c at hc
  have hdiv : (4 * R + c) / (P * 4) = m := by
    rw [← hR, show 4 * (P * m + u) + c = (4 * u + c) + (P * 4) * m by grind,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  have hmod : (4 * R + c) % (P * 4) = 4 * u + c := by
    rw [← hR, show 4 * (P * m + u) + c = (4 * u + c) + (P * 4) * m by grind,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [Ref.roundDiv, hdiv, hmod]
  -- the midpoint `W = (2m + 1) P`
  have hW : (2 * m + 1) * P + 2 * u = 2 * R + P := by rw [← hR]; grind
  generalize hWd : (2 * m + 1) * P = W at hW hnt ⊢
  have sq : ∀ a b : Nat, a ≤ b → a * a ≤ b * b := fun a b h => Nat.mul_le_mul h h
  have sqlt : ∀ a b : Nat, a < b → a * a < b * b := fun a b h =>
    Nat.mul_self_lt_mul_self h
  have e1 : (2 * R + 1) * (2 * R + 1) = 4 * (R * R) + 4 * R + 1 := by grind
  have e2 : (2 * R + 2) * (2 * R + 2) = 4 * (R * R) + 8 * R + 4 := by grind
  have e3 : (2 * R) * (2 * R) = 4 * (R * R) := by grind
  -- the exact case of `Ref.sqrtChoose`
  have hmP : m * m * (P * P) = (P * m) * (P * m) := by grind
  by_cases hX : m * m * (P * P) = X
  · rw [ite_eq_left_iff.2 (fun h => absurd hX h)]
    -- then `R = P m`, `u = 0`, `c = 0`
    have hR' : R = P * m := by
      rw [hmP] at hX
      have := natSqrt_eq_of (X := X) (r := P * m) (by omega) (by
        have : (P * m + 1) * (P * m + 1) = P * m * (P * m) + 2 * (P * m) + 1 := by grind
        omega)
      have h' := natSqrt_eq_of (X := X) (r := R) h1 h2
      omega
    have hu0 : u = 0 := by omega
    have hr0 : rem = 0 := by rw [hmP] at hX; rw [← hR'] at hX; omega
    subst hu0; subst hr0
    simp only [ite_true] at hcd; subst hcd
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hX)]
    by_cases h0 : rem = 0
    · subst h0
      simp only [ite_true] at hcd; subst hcd
      simp only [Nat.add_zero] at hrem ⊢
      -- `X = R ^ 2`
      by_cases hlt : 2 * u < P
      · have hWR : 2 * R < W := by omega
        have := sqlt _ _ hWR
        rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h),
          ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
      · have hgt : P < 2 * u := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with h | h
          · exact h
          · exfalso; apply hnt
            have : W = 2 * R := by omega
            rw [this, hrem]; omega
        have hWR : W < 2 * R := by omega
        have := sqlt _ _ hWR
        rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)),
          ite_eq_left_iff.2 (fun h => absurd (by omega) h),
          ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    · by_cases hle : rem ≤ R
      · simp only [h0, hle, ite_false, ite_true] at hcd; subst hcd
        by_cases hlt : 2 * u < P
        · have hWR : 2 * R + 1 ≤ W := by omega
          have := sq _ _ hWR
          rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h),
            ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
        · have hWR : W ≤ 2 * R := by omega
          have := sq _ _ hWR
          rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)),
            ite_eq_left_iff.2 (fun h => absurd (by omega) h),
            ite_eq_right_iff.2 (fun h => absurd h (by omega))]
      · simp only [h0, hle, ite_false] at hcd; subst hcd
        have hX2 : X < R * R + 2 * R + 1 := by
          have : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by grind
          omega
        by_cases hlt : 2 * u + 2 ≤ P
        · have hWR : 2 * R + 2 ≤ W := by omega
          have := sq _ _ hWR
          rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h),
            ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
        · by_cases hodd : 2 * u + 1 = P
          · have hWR : W = 2 * R + 1 := by omega
            rw [hWR, e1]
            rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)),
              ite_eq_left_iff.2 (fun h => absurd (by omega) h),
              ite_eq_right_iff.2 (fun h => absurd h (by omega))]
          · have hWR : W ≤ 2 * R := by omega
            have := sq _ _ hWR
            rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)),
              ite_eq_left_iff.2 (fun h => absurd (by omega) h),
              ite_eq_right_iff.2 (fun h => absurd h (by omega))]

/-- Rounding a value that already lies on its quantum `2 ^ Q` (possibly one unit past the top
of the binade) gives `refFinal` directly. -/
theorem refRound_onQuantum (f : X86Float.Format) (neg : Bool) (r : Nat) (Q E : Int)
    (hp : 1 ≤ f.p) (hQ : Q = f.quantumExp E) (hr0 : 0 < r) (hr : r ≤ 2 ^ f.p)
    (hsub : r < 2 ^ f.fracBits → Q = f.emin - f.fracBits) :
    (Ref.round f .nearestEven neg r 1 Q).1 = refFinal f neg r Q := by
  rw [refRound_fst _ _ _ _ _ (by omega), Fast.log2_c _ _ hr0]
  have hfb : f.p = f.fracBits + 1 := by unfold X86Float.Format.fracBits; omega
  have hQmin : f.emin - f.fracBits ≤ Q := by
    rw [hQ]; unfold X86Float.Format.quantumExp; omega
  have l1 := Nat.log2_self_le (Nat.ne_of_gt hr0)
  have l2 := @Nat.lt_log2_self r
  by_cases htop : r = 2 ^ f.p
  · have hl : r.log2 = f.fracBits + 1 := by
      rw [htop, hfb, Nat.log2_two_pow]
    have hQ' : f.quantumExp ((r.log2 : Int) + Q) = Q + 1 := by
      rw [hl]; unfold X86Float.Format.quantumExp; push_cast; omega
    rw [hQ', show Q - (Q + 1) = -1 by omega, Fast.scale_eq]
    simp only [show (-1 : Int).toNat = 0 from rfl, show (-(-1 : Int)).toNat = 1 from rfl,
      Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.pow_one]
    have hdiv : r / 2 = 2 ^ f.fracBits := by
      rw [htop, hfb, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hmod : r % 2 = 0 := by
      rw [htop, hfb, Nat.pow_succ, Nat.mul_mod_left]
    simp only [Ref.roundDiv, hdiv, hmod, Nat.mul_zero, show (0 : Nat) < 2 from by decide, ite_true]
    unfold refFinal
    have hne : 2 ^ f.fracBits ≠ 2 ^ f.p := by
      rw [hfb, Nat.pow_succ]; have := Nat.two_pow_pos f.fracBits; omega
    simp only [hne, htop, ite_false, ite_true]
  · have hlt : r < 2 ^ f.p := by omega
    have hQ' : f.quantumExp ((r.log2 : Int) + Q) = Q := by
      unfold X86Float.Format.quantumExp
      by_cases hs : r < 2 ^ f.fracBits
      · have := hsub hs
        have : r.log2 < f.fracBits := (Nat.log2_lt (by omega)).2 hs
        omega
      · have : f.fracBits ≤ r.log2 := (Nat.le_log2 (by omega)).2 (by omega)
        have : r.log2 < f.p := (Nat.log2_lt (by omega)).2 hlt
        omega
    rw [hQ', Int.sub_self, Fast.scale_eq]
    simp only [show (0 : Int).toNat = 0 from rfl, show (-(0 : Int)).toNat = 0 from rfl,
      Nat.pow_zero, Nat.mul_one]
    simp only [Ref.roundDiv, Nat.div_one, Nat.mod_one, Nat.mul_zero, Nat.zero_lt_one, ite_true]

variable (F : Float.Model.Format)

theorem cast_two_pow (a : Nat) : (((2 ^ a : Nat) : Nat) : Rat) = (2 : Rat) ^ (a : Int) :=
  (RatPow.two_zpow_natCast a).symm

/-- The exact square root of a positive finite value is never the midpoint of two consecutive
multiples of the result quantum (from `Spec.sqrtNoTie_core`). -/
theorem sqrt_noTie_nat (s : Nat) (q te Q : Int) (k : Nat) (hs : 0 < s)
    (hsig : s < 2 ^ (F.mantissaBitsWithoutImplicit + 1)) (hq : F.minExponent ≤ q)
    (hte : 2 * te ≤ q) (hteQ : te ≤ Q)
    (hQ : Q = (x86 F).quantumExp (((s.log2 : Int) + q) / 2)) :
    4 * (s * 2 ^ (q - 2 * te).toNat) ≠
      ((2 * k + 1) * 2 ^ (Q - te).toNat) * ((2 * k + 1) * 2 ^ (Q - te).toNat) := by
  intro h
  have hmin := minExponent_eq F
  have hemin := x86_emin F
  have hlog : Rat'.log2 ((s : Rat) * 2 ^ q) = (s.log2 : Int) + q := by
    have h1 := Ref.log2_eq s 1 q hs Nat.one_pos
    rw [Fast.log2_c _ _ hs] at h1
    rw [h1]; congr 2; grind
  apply Spec.sqrtNoTie_core (x86 F) (s := s) (qexp := q) hs (by rw [x86_fracBits]; exact hsig)
    (by rw [x86_fracBits, hemin]; omega) Q
    (Or.inl (by rw [hlog, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; exact hQ)) k
  have hR := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul, cast_two_pow] at hR
  have e1 : (2 : Rat) ^ q = 2 ^ (((q - 2 * te).toNat : Nat) : Int) * 2 ^ te * 2 ^ te := by
    rw [← RatPow.two_zpow_add, ← RatPow.two_zpow_add]; congr 1; omega
  have e2 : (2 : Rat) ^ Q = 2 ^ (((Q - te).toNat : Nat) : Int) * 2 ^ te := by
    rw [← RatPow.two_zpow_add]; congr 1; omega
  rw [e1, e2]
  generalize (2 : Rat) ^ (((q - 2 * te).toNat : Nat) : Int) = A at hR ⊢
  generalize (2 : Rat) ^ (((Q - te).toNat : Nat) : Int) = B at hR ⊢
  generalize (2 : Rat) ^ te = C
  have e3 : (((2 * k + 1 : Nat) : Nat) : Rat) = 2 * (k : Rat) + 1 := by push_cast; rfl
  rw [e3] at hR
  have e4 : ((4 : Nat) : Rat) = 4 := rfl
  rw [e4] at hR
  grind

theorem accCode_sqrt (rem root : Nat) :
    accCode (if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt)) =
      if rem = 0 then 0 else if rem ≤ root then 1 else 3 := by
  by_cases h : rem = 0
  · simp [h, accCode]
  · by_cases h' : rem ≤ root <;> simp [h, h', accCode]

/-- The square root of a positive finite nonzero value: core and `Ref.sqrtPos` agree. -/
theorem pack_sqrt_finite (s : Nat) (q : Int) (hs : 0 < s)
    (hsig : s < 2 ^ (F.mantissaBitsWithoutImplicit + 1)) (hq : F.minExponent ≤ q) :
    (pack F (match sqrtCore F s q with
      | (m, e, acc) => roundWithAccuracy F .positive m e acc)).toNat =
      (Ref.sqrtPos (x86 F) .nearestEven s q).1.toNat := by
  have hmin := minExponent_eq F
  have hemin := x86_emin F
  have hB := one_le_two_pow_exponentBits_sub_one F
  have hMp := F.hm
  simp only [sqrtCore, Ref.sqrtPos, Ref.sqrtChoose, Ref.roundBits]
  rw [Fast.log2_c _ _ hs, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  generalize hE : ((s.log2 : Int) + q) / 2 = E
  have hT : F.targetExponent ((totalExponent s q + 1).ediv 2) = (x86 F).quantumExp E := by
    simp only [Float.Model.Format.targetExponent, totalExponent, Float.Model.Format.mantissaBits,
      X86Float.Format.quantumExp, x86_fracBits]
    show max ((((s.log2 : Int) + 1 + q + 1) / 2) - ((1 + F.mantissaBitsWithoutImplicit : Nat) : Int))
      F.minExponent = _
    omega
  rw [hT]
  generalize hQ : (x86 F).quantumExp E = Q
  have hQE : Q = max E (x86 F).emin - F.mantissaBitsWithoutImplicit := by
    rw [← hQ]; simp only [X86Float.Format.quantumExp, x86_fracBits]
  have hEQ : Q ≤ E := by omega
  generalize hte : min (q.ediv 2) Q = te
  have hte' : te = min (q / 2) Q := by rw [← hte]; rfl
  have h2te : 2 * te ≤ q := by omega
  have hteQ : te ≤ Q := by omega
  rw [Nat.shiftLeft_eq]
  generalize hsh : (q - 2 * te).toNat = sh
  have hsh' : (sh : Int) = q - 2 * te := by omega
  have hX0 : 0 < s * 2 ^ sh := Nat.mul_pos hs (Nat.two_pow_pos _)
  generalize hXd : s * 2 ^ sh = X at hX0
  have ⟨hR1, hR2⟩ := natSqrt_spec X
  have hlr := log2_natSqrt X hX0
  have hlX : X.log2 = s.log2 + sh := by rw [← hXd, ← Nat.shiftLeft_eq, log2_shiftLeft (by omega)]
  have hR0 : 0 < Nat.sqrt X := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt X) with h | h
    · rw [h] at hR2; omega
    · exact h
  have hlrE : ((Nat.sqrt X).log2 : Int) + te = E := by rw [hlr, hlX, ← hE]; omega
  have hc := accCode_lt (if X - Nat.sqrt X * Nat.sqrt X = 0 then Accuracy.exact
    else .inexact (if X - Nat.sqrt X * Nat.sqrt X ≤ Nat.sqrt X then .lt else .gt))
  have hpos : 4 * Nat.sqrt X + accCode (if X - Nat.sqrt X * Nat.sqrt X = 0 then Accuracy.exact
      else .inexact (if X - Nat.sqrt X * Nat.sqrt X ≤ Nat.sqrt X then .lt else .gt)) ≠ 0 := by
    omega
  have hTr : F.targetExponent (totalExponent (Nat.sqrt X) te) = Q := by
    simp only [Float.Model.Format.targetExponent, totalExponent, Float.Model.Format.mantissaBits]
    omega
  have he : te ≤ F.targetExponent (totalExponent (Nat.sqrt X) te) := by rw [hTr]; exact hteQ
  rw [pack_roundWithAccuracy F _ _ _ _ hpos he]
  congr 2
  rw [refRound_fst _ _ _ _ _ hpos, quantumExp_eq_targetExponent F hc hpos he, hTr, accCode_sqrt]
  generalize hj : (Q - te).toNat = j
  have hj' : (j : Int) = Q - te := by omega
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  have hsc : Ref.scale (4 * Nat.sqrt X + (if X - Nat.sqrt X * Nat.sqrt X = 0 then 0
      else if X - Nat.sqrt X * Nat.sqrt X ≤ Nat.sqrt X then 1 else 3)) 1 (te - 2 - Q) =
      (4 * Nat.sqrt X + (if X - Nat.sqrt X * Nat.sqrt X = 0 then 0
      else if X - Nat.sqrt X * Nat.sqrt X ≤ Nat.sqrt X then 1 else 3), 2 ^ j * 4) := by
    rw [Fast.scale_eq]
    have e1 : (te - 2 - Q).toNat = 0 := by omega
    have e2 : (-(te - 2 - Q)).toNat = j + 2 := by omega
    rw [e1, e2, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.pow_add]
  rw [hsc]
  have hD0 := Ref.scale_den_pos s 1 (q - 2 * Q) Nat.one_pos
  have hXD : X * (Ref.scale s 1 (q - 2 * Q)).2 = (Ref.scale s 1 (q - 2 * Q)).1 * (2 ^ j * 2 ^ j) := by
    rw [Fast.scale_eq, ← hXd]
    simp only [Nat.one_mul]
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  have hnt := sqrt_noTie_nat F s q te Q (Nat.sqrt X / 2 ^ j) hs hsig hq h2te hteQ (by rw [hE, hQ])
  rw [hsh, hXd, hj] at hnt
  rw [sqrt_choice (signBool .positive) X _ _ (2 ^ j) hD0 hP hXD hnt]
  -- the chosen root lies on the quantum `2 ^ Q`
  have hND : (Ref.scale s 1 (q - 2 * Q)).1 / (Ref.scale s 1 (q - 2 * Q)).2 = X / (2 ^ j * 2 ^ j) := by
    rw [← Nat.mul_div_mul_right _ _ (Nat.mul_pos hP hP), ← hXD,
      Nat.mul_comm (Ref.scale s 1 (q - 2 * Q)).2 (2 ^ j * 2 ^ j),
      Nat.mul_div_mul_right X (2 ^ j * 2 ^ j) hD0]
  have hm : Nat.sqrt ((Ref.scale s 1 (q - 2 * Q)).1 / (Ref.scale s 1 (q - 2 * Q)).2) =
      Nat.sqrt X / 2 ^ j := by rw [hND, natSqrt_div X _ hP]
  generalize (Ref.scale s 1 (q - 2 * Q)).1 = N at hm ⊢
  generalize (Ref.scale s 1 (q - 2 * Q)).2 = D at hm ⊢
  generalize Nat.sqrt (N / D) = m at hm ⊢
  generalize hrd : (if m * m * D = N then m else if 4 * N < (2 * m + 1) * (2 * m + 1) * D then m
    else m + 1) = r
  have hr : r = m ∨ r = m + 1 := by
    rw [← hrd]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
  subst hm
  -- bounds on `m = ⌊√X / 2 ^ j⌋`
  have l1 := Nat.log2_self_le (Nat.ne_of_gt hR0)
  have l2 := @Nat.lt_log2_self (Nat.sqrt X)
  generalize hL : (Nat.sqrt X).log2 = lr at l1 l2 hlrE
  have hjl : j ≤ lr := by omega
  have hm1 : 2 ^ (lr - j) ≤ Nat.sqrt X / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le hP, ← Nat.pow_add, Nat.sub_add_cancel hjl]; exact l1
  have hm2 : Nat.sqrt X / 2 ^ j < 2 ^ (F.mantissaBitsWithoutImplicit + 1) := by
    rw [Nat.div_lt_iff_lt_mul hP, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow1 : 1 ≤ 2 ^ (lr - j) := Nat.one_le_two_pow
  rw [refRound_onQuantum (x86 F) false r Q E (by rw [x86_p]; omega) hQ.symm (by omega)
    (by rw [x86_p]; omega) (by
      intro hr'
      rw [x86_fracBits] at hr' ⊢
      false_or_by_contra
      rename_i hne
      have : lr - j = F.mantissaBitsWithoutImplicit := by omega
      rw [this] at hm1
      omega)]
  rfl

/-- `Ref.sqrt`'s result on an operand that is not a NaN. -/
def sqrtV (f : X86Float.Format) (A : Bits f) (x : Value f) : Bits f :=
  match x with
  | .inf false => Spec.inf f false
  | .inf true => (NaN.invalid f).1
  | x => if x.isZero then A else if x.sign then (NaN.invalid f).1
      else (Ref.sqrtPos f .nearestEven x.sig x.qexp).1

theorem refSqrt_fst (f : X86Float.Format) (A : Bits f) :
    (Ref.sqrt f .nearestEven A).1 =
      if (decode A).isNaN then NaN.quiet A else sqrtV f A (decode A) := by
  simp only [Ref.sqrt, NaN.propagate_one]
  by_cases hA : (decode A).isNaN = true
  · have hA' : Bits.isNaN A = true := hA
    simp [hA, hA']
  · have hA' : (Bits.isNaN A) = false := by
      show (decode A).isNaN = false; simpa using hA
    simp only [hA, hA', Bool.false_eq_true, ite_false]
    split <;> simp_all [sqrtV]
    all_goals first
      | rfl
      | (by_cases hz : (decode A).isZero = true <;> by_cases hs : (decode A).sign = true <;>
          simp [hz, hs])

theorem pack_sqrt_values (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (A : Bits (x86 F))
    (hA : ¬ (decode A).isNaN = true) :
    (pack F (UnpackedFloat.sqrt F (ofValue F (decode A)))).toNat = (sqrtV (x86 F) A (decode A)).toNat ∨
      (UnpackedFloat.sqrt F (ofValue F (decode A)) = .notANumber ∧
        (decode (sqrtV (x86 F) A (decode A))).isNaN = true) := by
  have hv := decode_valid A
  have hed := encode_decode A
  generalize decode A = x at hA hv hed ⊢
  cases x with
  | nan => simp [Value.isNaN] at hA
  | inf sa =>
    cases sa
    · left
      simp only [ofValue, signOf, UnpackedFloat.sqrt, sqrtV, Spec.inf, UnpackedFloat.pack]
      rw [toNat_packedInfinity, toNat_encode_inf]; rfl
    · right
      exact ⟨rfl, decode_invalid_isNaN F hM⟩
  | finite sa ea ma =>
    have hza := isZero_iff_sig F (.finite sa ea ma) rfl
    have hfa : (Value.finite sa ea ma : Value (x86 F)).isFinite = true := rfl
    simp only [sqrtV]
    generalize hx : (Value.finite sa ea ma : Value (x86 F)) = x at *
    have hxs : x.sign = sa := by rw [← hx]; rfl
    have hox : ofValue F x = if h : x.sig = 0 then .zero (signOf sa)
        else .finite (signOf sa) x.sig x.qexp (Nat.pos_of_ne_zero h) := by rw [← hx]; rfl
    rw [hox, hxs]
    by_cases h0 : x.sig = 0
    · left
      simp only [h0, ↓reduceDIte, hza.2 h0, ite_true, UnpackedFloat.sqrt, UnpackedFloat.pack]
      rw [toNat_packedZero]
      have hz : x = Value.zero sa := by
        rw [← hx] at h0 ⊢
        simp only [Value.sig] at h0
        have := Nat.two_pow_pos (x86 F).fracBits
        by_cases he : ea = 0
        · subst he; simp at h0; subst h0; rfl
        · simp [he] at h0
      rw [← hed, hz, toNat_encode_zero, signBool_signOf]
    · have hxz : x.isZero = false := by
        cases h : x.isZero
        · rfl
        · exact absurd (hza.1 h) h0
      simp only [h0, ↓reduceDIte, hxz, Bool.false_eq_true, ite_false]
      cases sa
      · left
        simp only [signOf, UnpackedFloat.sqrt, ite_false, Bool.false_eq_true]
        have ⟨h1, h2, _, _⟩ := canonical F x hv hfa h0
        exact pack_sqrt_finite F x.sig x.qexp (Nat.pos_of_ne_zero h0) h1 h2
      · right
        simp only [signOf, UnpackedFloat.sqrt, ite_true]
        exact ⟨by first | rfl | trivial, decode_invalid_isNaN F hM⟩

theorem pack_sqrt (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (a : BitVec F.numBits) :
    pack F (UnpackedFloat.sqrt F (unpack F a)) =
      pack F (unpack F (ofX F (Spec.sqrt (x86 F) .nearestEven (toX F a)).1)) := by
  rw [← Ref.sqrt_eq_spec]
  apply pack_eq_pack_unpack_ofX'
  rw [unpack_eq_ofValue F a, refSqrt_fst]
  generalize toX F a = A
  by_cases hA : (decode A).isNaN = true
  · right
    rw [ofValue_eq_nan F hA, ite_eq_left hA]
    exact ⟨by simp [UnpackedFloat.sqrt], decode_nan_quiet F hM A hA⟩
  rw [ite_eq_right hA]
  exact pack_sqrt_values F hM A hA

end AsmExternal.FloatBridge
