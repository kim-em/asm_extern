/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Unpack

@[expose] public section

/-!
# Core `normalize` is `Ref.finiteInt`

`pack_normalize` relates core's rounding of a signed integer times a power of two (used by
addition, subtraction and integer conversion) to `Ref.finiteInt`.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

/-- `Ref.round` depends on the value only: scaling the numerator by `2 ^ j` and the exponent by
`2 ^ (-j)` changes nothing. -/
theorem refRound_mul_two_pow (f : X86Float.Format) (rm : RoundingMode) (neg : Bool) (n d : Nat)
    (k : Int) (j : Nat) (hd : 0 < d) :
    Ref.round f rm neg (n * 2 ^ j) d (k - j) = Ref.round f rm neg n d k := by
  rw [Ref.round_eq _ _ _ _ _ _ hd, Ref.round_eq _ _ _ _ _ _ hd]
  congr 1
  rw [Rat.natCast_mul, ← RatPow.two_zpow_natCast, RatPow.two_zpow_sub, Rat.mul_assoc,
    Rat.mul_assoc]
  congr 1
  have h := RatPow.two_zpow_ne_zero (j : Int)
  rw [Rat.div_def, Rat.div_def]
  have e : (2 : Rat) ^ (j : Int) * (2 ^ (j : Int))⁻¹ = 1 := Rat.mul_inv_cancel _ h
  calc (n : Rat) * 2 ^ (j : Int) * (d : Rat)⁻¹ * (2 ^ k * (2 ^ (j : Int))⁻¹)
      = n * (d : Rat)⁻¹ * 2 ^ k * (2 ^ (j : Int) * (2 ^ (j : Int))⁻¹) := by
        grind
    _ = _ := by rw [e, Rat.mul_one, Rat.div_def]

theorem log2_shiftLeft {m : Nat} (hm : m ≠ 0) (j : Nat) : (m <<< j).log2 = m.log2 + j := by
  rw [Nat.shiftLeft_eq, Nat.log2_eq_iff (Nat.mul_ne_zero hm (Nat.ne_of_gt (Nat.two_pow_pos j)))]
  have h1 := Nat.log2_self_le hm
  have h2 := @Nat.lt_log2_self m
  rw [Nat.pow_add, show m.log2 + j + 1 = (m.log2 + 1) + j by omega, Nat.pow_add]
  exact ⟨Nat.mul_le_mul_right _ h1, Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos j)⟩

variable (F : Float.Model.Format)

/-- **Core `round` is `Ref.round`.** -/
theorem pack_round (s : Sign) (m : Nat) (e : Int) (hm : m ≠ 0) :
    (pack F (UnpackedFloat.round F s m e)).toNat =
      (encode (Ref.round (x86 F) .nearestEven (signBool s) m 1 e).1).toNat := by
  simp only [UnpackedFloat.round, decreaseExponent]
  have hlog := log2_shiftLeft hm (e - F.targetExponent (totalExponent m e)).toNat
  rw [pack_roundWithAccuracy F]
  · congr 3
    simp only [accCode, Nat.add_zero, Nat.shiftLeft_eq]
    rw [← refRound_mul_two_pow _ _ _ m 1 e ((e - F.targetExponent (totalExponent m e)).toNat + 2)
      Nat.one_pos]
    congr 1
    · rw [Nat.pow_add]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    · omega
  · simp only [accCode, Nat.add_zero, Nat.shiftLeft_eq]
    exact Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero hm (Nat.ne_of_gt (Nat.two_pow_pos _)))
  · simp only [totalExponent, hlog] at *
    simp only [Float.Model.Format.targetExponent]
    omega


theorem toNat_encode_zero (s : Bool) :
    (encode (Value.zero s : Value (x86 F))).toNat =
      (if s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by
  rw [Value.zero, toNat_encode_finite F s (Nat.two_pow_pos _) (Nat.two_pow_pos _)]; simp

/-- **Core `normalize` is `Ref.finiteInt`**: rounding the exact value `mant · 2 ^ k`, with sign
`zs` for an exact zero. -/
theorem pack_normalize (mant k : Int) (zs : Sign) :
    (pack F (normalize F mant k zs)).toNat =
      (Ref.finiteInt (x86 F) .nearestEven mant k (signBool zs)).1.toNat := by
  simp only [normalize, Ref.finiteInt, Ref.roundBits]
  rcases Int.lt_trichotomy mant 0 with h | h | h
  · have hc : compare mant 0 = .lt := Int.compare_eq_lt.mpr h
    simp only [hc, Int.ne_of_lt h, ite_false, decide_eq_true h]
    rw [pack_round F _ _ _ (by omega)]
    congr 4; omega
  · subst h
    simp only [Int.compare_eq_eq.mpr rfl, ite_true, UnpackedFloat.pack]
    rw [toNat_packedZero, toNat_encode_zero]
  · have hc : compare mant 0 = .gt := Int.compare_eq_gt.mpr h
    simp only [hc, Int.ne_of_gt h, ite_false, decide_eq_false (Int.not_lt.mpr (Int.le_of_lt h))]
    rw [pack_round F _ _ _ (by omega)]
    congr 4; omega

end AsmExternal.FloatBridge
