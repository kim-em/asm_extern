/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Round
public import X86Float.Fast.Round

@[expose] public section

/-!
# Round-to-odd compression of a quotient

`round_fst_rto` says that rounding to nearest even the value `n / d · 2 ^ k` gives the same value
as rounding its round-to-odd compression at quantum `2 ^ j`, provided the result quantum is at
least `2 ^ (j + 2)`. Division uses it to pass from core's truncated quotient and accuracy to
`Ref.div`'s exact quotient.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

theorem refLog2_scale (n d : Nat) (k s : Int) (hn : 0 < n) (hd : 0 < d) :
    Ref.log2 n d k = Ref.log2 (Ref.scale n d s).1 (Ref.scale n d s).2 (k - s) := by
  rw [Ref.log2_eq n d k hn hd, Ref.log2_eq _ _ _ (Fast.scale_pos_fst s hn) (Ref.scale_den_pos n d s hd),
    Ref.scale_val n d s hd, Rat.mul_assoc, ← RatPow.two_zpow_add]
  congr 3; omega

theorem refLog2_nat (N D : Nat) (j : Int) (hD : 0 < D) (h : D ≤ N) :
    Ref.log2 N D j = ((N / D).log2 : Int) + j := by
  have hq : 0 < N / D := Nat.div_pos h hD
  rw [Fast.log2_iff N D j _ (by omega) hD]
  have e : j - (((N / D).log2 : Int) + j) = -(((N / D).log2 : Nat) : Int) := by omega
  rw [e, Fast.scale_eq]
  simp only [Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one, Int.neg_neg, Int.toNat_natCast]
  have h1 := Nat.log2_self_le (Nat.ne_of_gt hq)
  have h2 := @Nat.lt_log2_self (N / D)
  generalize (N / D).log2 = L at h1 h2
  constructor
  · have := (Nat.le_div_iff_mul_le hD).1 h1
    rw [Nat.mul_comm]; exact this
  · have := (Nat.div_lt_iff_lt_mul hD).1 h2
    rw [Nat.pow_succ] at this; grind

theorem refLog2_le (N D : Nat) (j : Int) (hN : 0 < N) (hD : 0 < D) (h : N < 2 * D) :
    Ref.log2 N D j ≤ j := by
  false_or_by_contra
  rename_i hlt
  have := (Fast.log2_iff N D j (Ref.log2 N D j) hN hD).1 rfl
  rw [Fast.scale_eq] at this
  have e1 : (j - Ref.log2 N D j).toNat = 0 := by omega
  rw [e1] at this
  have h2 : 2 ≤ 2 ^ (-(j - Ref.log2 N D j)).toNat := by
    have : 1 ≤ (-(j - Ref.log2 N D j)).toNat := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) this
  simp only [Nat.pow_zero, Nat.mul_one] at this
  have := Nat.mul_le_mul_left D h2
  omega

/-- Round-to-odd keeps the binade of a quotient that is at least two. -/
theorem log2_rto (N D : Nat) (hD : 0 < D) (hc : 2 ≤ Fast.rto N D) :
    D ≤ N ∧ (N / D).log2 = (Fast.rto N D).log2 := by
  have hr := Fast.rto_eq N D
  generalize hc' : Fast.rto N D = c at hr hc
  have hpos : 0 < c := by omega
  have l1 := Nat.log2_self_le (Nat.ne_of_gt hpos)
  have l2 := @Nat.lt_log2_self c
  have hL : 1 ≤ c.log2 := (Nat.le_log2 (Nat.ne_of_gt hpos)).2 (by simpa using hc)
  generalize c.log2 = L at l1 l2 hL
  rw [Nat.pow_succ] at l2
  have hev : 2 ^ L % 2 = 0 := by
    rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]; simp
  have ht : 2 ^ L ≤ N / D ∧ N / D < 2 ^ L * 2 := by
    split at hr
    · omega
    · rename_i h
      have : N / D % 2 = 0 := by omega
      constructor
      · rcases Nat.lt_or_ge (N / D) (2 ^ L) with h' | h'
        · have : N / D + 1 = 2 ^ L := by omega
          omega
        · exact h'
      · omega
  refine ⟨?_, ?_⟩
  · have := (Nat.le_div_iff_mul_le hD).1 (Nat.le_trans Nat.one_le_two_pow ht.1)
    omega
  · rw [Nat.log2_eq_iff (by have := Nat.one_le_two_pow (n := L); omega)]
    rw [Nat.pow_succ]; exact ht

/-- The value a round-to-odd compression at quantum `2 ^ j` gives under round-to-nearest-even
matches that of the exact value, provided the result quantum is at least `2 ^ (j + 2)`. -/
theorem round_fst_rto (f : X86Float.Format) (neg : Bool) (n d : Nat) (k j : Int)
    (hn : 0 < n) (hd : 0 < d)
    (hQ : j + 2 ≤ f.quantumExp (((Fast.rtoAt n d (k - j)).log2 : Int) + j)) :
    (Ref.round f .nearestEven neg n d k).1 =
      (Ref.round f .nearestEven neg (Fast.rtoAt n d (k - j)) 1 j).1 := by
  have hD0 := Ref.scale_den_pos n d (k - j) hd
  have hN0 := Fast.scale_pos_fst (d := d) (k - j) hn
  have hE := refLog2_scale n d k (k - j) hn hd
  rw [show k - (k - j) = j by omega] at hE
  have hcpos : 0 < Fast.rtoAt n d (k - j) := by
    unfold Fast.rtoAt
    generalize (Ref.scale n d (k - j)).1 = N at hN0
    generalize (Ref.scale n d (k - j)).2 = D at hD0
    rw [Fast.rto_eq]
    have hdm := Nat.div_add_mod N D
    rcases Nat.eq_zero_or_pos (N / D) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
      rw [h0]; split <;> omega
    · split <;> omega
  have hEc := Fast.log2_c _ j hcpos
  -- the two quanta agree
  have hQeq : f.quantumExp (Ref.log2 n d k) =
      f.quantumExp (((Fast.rtoAt n d (k - j)).log2 : Int) + j) := by
    rw [hE]
    unfold Fast.rtoAt at hQ ⊢
    generalize (Ref.scale n d (k - j)).1 = N at hN0 hQ ⊢
    generalize (Ref.scale n d (k - j)).2 = D at hD0 hQ ⊢
    rcases Nat.lt_or_ge (Fast.rto N D) 2 with h2 | h2
    · have hle : N < 2 * D := by
        rw [Fast.rto_eq] at h2
        have := Nat.div_add_mod N D
        have := Nat.mod_lt N hD0
        have hq : N / D ≤ 1 := by split at h2 <;> omega
        rcases Nat.lt_or_ge N (2 * D) with h | h
        · exact h
        · have := (Nat.le_div_iff_mul_le hD0).2 (by omega : 2 * D ≤ N); omega
      have h1 := refLog2_le N D j hN0 hD0 hle
      have h3 := log2_lt_two (c := Fast.rto N D) (by omega)
      unfold X86Float.Format.quantumExp at hQ ⊢
      omega
    · obtain ⟨hDN, hl⟩ := log2_rto N D hD0 h2
      rw [refLog2_nat N D j hD0 hDN, hl]
  have hs : ∃ s : Nat, 2 ≤ s ∧ f.quantumExp (Ref.log2 n d k) = j + s :=
    ⟨(f.quantumExp (Ref.log2 n d k) - j).toNat, by omega, by omega⟩
  obtain ⟨s, hs2, hsQ⟩ := hs
  have r1 := Fast.roundDiv_requant .nearestEven neg n d k j s hd hs2
  rw [← hsQ] at r1
  rw [refRound_fst _ _ _ _ _ (by omega), refRound_fst _ _ _ _ _ (by omega), hEc, ← hQeq, r1]

end AsmExternal.FloatBridge
