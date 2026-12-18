/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import IEEEFloat.Fast.Round
public import X86Float.Ref.Correct

@[expose] public section

/-!
# Core's extended mantissas as quarter-unit codes

Core's rounding (`Float.Model.UnpackedFloat.roundWithAccuracy`) carries a mantissa `t` together
with an `Accuracy` saying where the exact value lies between `t` and `t + 1`. This file encodes
the pair as the natural number `4 t + c` (`accCode`), and shows that shifting an extended mantissa
right is round-to-odd of that code (`Fast.rto`), and that core's rounded mantissa is
`Ref.roundDiv` to nearest even of it.
-/

open Float.Model UnpackedFloat
open X86Float IEEEFloat

namespace AsmExtern.FloatBridge

/-- An extended mantissa in quarter units: the mantissa, then the round and sticky bits. -/
def emCode (em : ExtendedMantissa) : Nat :=
  4 * em.mantissa + 2 * em.roundBit.toNat + em.stickyBit.toNat

/-- The quarter-unit code of an accuracy. -/
def accCode : Accuracy → Nat
  | .exact => 0
  | .inexact .lt => 1
  | .inexact .eq => 2
  | .inexact .gt => 3

theorem accCode_lt (acc : Accuracy) : accCode acc < 4 := by
  rcases acc with _ | ⟨_ | _ | _⟩ <;> decide

theorem emCode_ofMantissaAndAccuracy (t : Nat) (acc : Accuracy) :
    emCode (ExtendedMantissa.ofMantissaAndAccuracy t acc) = 4 * t + accCode acc := by
  rcases acc with _ | ⟨_ | _ | _⟩ <;> simp [emCode, ExtendedMantissa.ofMantissaAndAccuracy, accCode]

theorem emCode_shiftRightOne (em : ExtendedMantissa) :
    emCode em.shiftRightOne = Fast.rto (emCode em) 2 := by
  rcases em with ⟨m, r, s⟩
  rw [Fast.rto_eq]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    cases r <;> cases s <;> simp [emCode, ExtendedMantissa.shiftRightOne, h] <;> grind

theorem shiftRight_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = (em >>> k).shiftRightOne := rfl

theorem shiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

theorem emCode_shiftRight (em : ExtendedMantissa) (k : Nat) :
    emCode (em >>> k) = Fast.rto (emCode em) (2 ^ k) := by
  induction k with
  | zero => rw [shiftRight_zero, Fast.rto_eq]; simp [Nat.mod_one]
  | succ k ih =>
    rw [shiftRight_succ, emCode_shiftRightOne, ih,
      show (2 : Nat) = 2 ^ 1 from rfl, Fast.rto_rto _ _ _ (Nat.two_pow_pos k) (Nat.le_refl 1),
      ← Nat.pow_add]

theorem mantissa_eq_emCode_div (em : ExtendedMantissa) : em.mantissa = emCode em / 4 := by
  rcases em with ⟨m, r, s⟩
  cases r <;> cases s <;> simp [emCode] <;> lia

theorem roundedMantissa_eq (em : ExtendedMantissa) (neg : Bool) :
    em.roundedMantissa = (Ref.roundDiv .nearestEven neg (emCode em) 4).1 := by
  rcases em with ⟨m, r, s⟩
  cases r <;> cases s <;>
    simp [emCode, ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, Ref.roundDiv] <;> grind

/-- Shifting right by `k` and rounding to nearest even is rounding the quarter-unit value at
quantum `2 ^ k`. -/
theorem roundedMantissa_shiftRight (t : Nat) (acc : Accuracy) (k : Nat) (neg : Bool) :
    (ExtendedMantissa.ofMantissaAndAccuracy t acc >>> k).roundedMantissa =
      (Ref.roundDiv .nearestEven neg (4 * t + accCode acc) (2 ^ k * 2 ^ 2)).1 := by
  rw [roundedMantissa_eq _ neg, emCode_shiftRight, emCode_ofMantissaAndAccuracy,
    Fast.roundDiv_compress _ _ _ _ _ (Nat.two_pow_pos k) (Nat.le_refl 2)]

theorem mantissa_shiftRight' (em : ExtendedMantissa) (k : Nat) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero => simp [shiftRight_zero]
  | succ k ih =>
    rw [shiftRight_succ]
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem mantissa_shiftRight (t : Nat) (acc : Accuracy) (k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy t acc >>> k).mantissa = t / 2 ^ k := by
  rw [mantissa_shiftRight']
  rcases acc with _ | ⟨_ | _ | _⟩ <;> rfl

end AsmExtern.FloatBridge
