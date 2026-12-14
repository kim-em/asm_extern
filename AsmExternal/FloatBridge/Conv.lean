/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Ops

@[expose] public section

/-!
# Conversions between floats and integers

`pack_ofInt` relates core's `ofInt` to `Spec.ofInt` (`cvtsi2ss`/`cvtsi2sd`) bit for bit. For
truncation (`cvttss2si`/`cvttsd2si`), `toInt_unpack_some` covers the in-range case, where both
truncate toward zero, and `toInt_unpack_none` the rest, where `X86Float` returns the integer
indefinite value and core returns `0` for a NaN and saturates otherwise.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

variable (F : Float.Model.Format)

/-! ### Integer to float -/

theorem pack_ofInt (n : Int) :
    (pack F (UnpackedFloat.ofInt F n)).toNat = (Spec.ofInt (x86 F) .nearestEven n).1.toNat := by
  rw [← Ref.ofInt_eq_spec]
  exact pack_normalize F n 0 .positive

/-! ### Float to integer -/

theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt s m e = s.apply (if 0 ≤ e then (m * 2 ^ e.toNat : Nat) else (m / 2 ^ (-e).toNat : Nat)) := by
  simp only [UnpackedFloat.roundToInt, decreaseExponent, shiftToExponent, Int.sub_zero]
  rw [mantissa_shiftRight, Nat.shiftLeft_eq]
  by_cases he : 0 ≤ e
  · have : (0 - (e - (e.toNat : Int))).toNat = 0 := by omega
    rw [this, ite_eq_left_iff.mpr (fun h => absurd he h)]
    simp
  · have h1 : e.toNat = 0 := by omega
    have h2 : (0 - (e - ((e.toNat : Nat) : Int))).toNat = (-e).toNat := by omega
    rw [h2, h1, ite_eq_right_iff.mpr (fun h => absurd h he)]
    simp

theorem toInt_ofValue (lo hi : Int) (v : Value (x86 F)) (hv : v.isFinite = true) :
    UnpackedFloat.toInt lo hi (ofValue F v) = Ref.truncate (x86 F) v := by
  cases v with
  | finite s be m =>
    simp only [ofValue, Ref.truncate]
    generalize hx : (Value.finite s be m : Value (x86 F)) = x
    have hxs : x.sign = s := by rw [← hx]; rfl
    rw [hxs]
    by_cases h0 : x.sig = 0
    · simp only [h0, ↓reduceDIte, UnpackedFloat.toInt, Nat.zero_mul, Nat.zero_div]
      cases s <;> simp
    · simp only [h0, ↓reduceDIte, UnpackedFloat.toInt, roundToInt_eq]
      cases s <;> simp only [signOf, Sign.apply, Bool.false_eq_true, ite_true, ite_false] <;>
        split <;> simp
  | _ => simp [Value.isFinite] at hv

theorem truncate_neg_sign (v : Value (x86 F)) (h : Ref.truncate (x86 F) v < 0) : v.sign = true := by
  simp only [Ref.truncate] at h
  cases hs : v.sign
  · simp only [hs, Bool.false_eq_true, ite_false] at h; omega
  · rfl

theorem truncate_pos_sign (v : Value (x86 F)) (h : 0 < Ref.truncate (x86 F) v) : v.sign = false := by
  simp only [Ref.truncate] at h
  cases hs : v.sign
  · rfl
  · simp only [hs, ite_true] at h; omega

theorem toInt_unpack_some (lo hi t : Int) (a : BitVec F.numBits)
    (h : Spec.toInt? (x86 F) lo hi (toX F a) = some t) :
    UnpackedFloat.toInt lo hi (unpack F a) = t ∧ lo ≤ t ∧ t ≤ hi := by
  rw [← Ref.toInt?_eq_spec] at h
  rw [unpack_eq_ofValue]
  simp only [Ref.toInt?] at h
  split at h
  · rename_i heq
    have hfin : (decode (toX F a)).isFinite = true := by rw [heq]; rfl
    rw [toInt_ofValue F _ _ _ hfin]
    split at h
    · rename_i hr; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hr⟩
    · simp at h
  · simp at h

theorem toInt_unpack_none (lo hi : Int) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (a : BitVec F.numBits)
    (h : Spec.toInt? (x86 F) lo hi (toX F a) = none) :
    ((decode (toX F a)).isNaN = true → UnpackedFloat.toInt lo hi (unpack F a) = 0) ∧
    ((decode (toX F a)).isNaN = false → (decode (toX F a)).sign = true →
      UnpackedFloat.toInt lo hi (unpack F a) ≤ lo) ∧
    ((decode (toX F a)).isNaN = false → (decode (toX F a)).sign = false →
      hi ≤ UnpackedFloat.toInt lo hi (unpack F a)) := by
  rw [← Ref.toInt?_eq_spec] at h
  rw [unpack_eq_ofValue]
  simp only [Ref.toInt?] at h
  generalize decode (toX F a) = v at h ⊢
  cases v with
  | nan s q => simp [ofValue, UnpackedFloat.toInt, Value.isNaN]
  | inf s =>
    cases s <;> simp [ofValue, UnpackedFloat.toInt, Value.isNaN, Value.sign, signOf]
  | finite s be m =>
    have hfin : (Value.finite s be m : Value (x86 F)).isFinite = true := rfl
    simp only [toInt_ofValue F _ _ _ hfin] at h ⊢
    split at h
    · simp at h
    · rename_i hr
      refine ⟨fun h => by simp [Value.isNaN] at h, fun _ hs => ?_, fun _ hs => ?_⟩
      · have := truncate_pos_sign F (Value.finite s be m)
        rw [hs] at this
        have : ¬ 0 < Ref.truncate (x86 F) (Value.finite s be m) := fun h' => by
          have := this h'; simp at this
        omega
      · have := truncate_neg_sign F (Value.finite s be m)
        rw [hs] at this
        have : ¬ Ref.truncate (x86 F) (Value.finite s be m) < 0 := fun h' => by
          have := this h'; simp at this
        omega

theorem isNaN_ofValue (v : Value (x86 F)) : (ofValue F v).isNaN = v.isNaN := by
  cases v with
  | finite s be m => simp only [ofValue]; split <;> rfl
  | _ => rfl

/-! ### Saturation of the signed integer types -/

theorem int32_ofIntClamp_le (x : Int) (h : x ≤ -2 ^ 31) : Int32.ofIntClamp x = Int32.minValue := by
  rcases Int.lt_or_eq_of_le h with h | h
  · have : ¬ Int32.minValue.toInt ≤ x := by rw [Int32.toInt_minValue]; omega
    simp only [Int32.ofIntClamp, this, ↓reduceDIte]
  · subst h; decide

theorem int32_ofIntClamp_ge (x : Int) (h : 2 ^ 31 - 1 ≤ x) : Int32.ofIntClamp x = Int32.maxValue := by
  rcases Int.lt_or_eq_of_le h with h | h
  · have h1 : Int32.minValue.toInt ≤ x := by rw [Int32.toInt_minValue]; omega
    have h2 : ¬ x ≤ Int32.maxValue.toInt := by rw [Int32.toInt_maxValue]; omega
    simp only [Int32.ofIntClamp, h1, h2, ↓reduceDIte]
  · subst h; decide

theorem int64_ofIntClamp_le (x : Int) (h : x ≤ -2 ^ 63) : Int64.ofIntClamp x = Int64.minValue := by
  rcases Int.lt_or_eq_of_le h with h | h
  · have : ¬ Int64.minValue.toInt ≤ x := by rw [Int64.toInt_minValue]; omega
    simp only [Int64.ofIntClamp, this, ↓reduceDIte]
  · subst h; decide

theorem int64_ofIntClamp_ge (x : Int) (h : 2 ^ 63 - 1 ≤ x) : Int64.ofIntClamp x = Int64.maxValue := by
  rcases Int.lt_or_eq_of_le h with h | h
  · have h1 : Int64.minValue.toInt ≤ x := by rw [Int64.toInt_minValue]; omega
    have h2 : ¬ x ≤ Int64.maxValue.toInt := by rw [Int64.toInt_maxValue]; omega
    simp only [Int64.ofIntClamp, h1, h2, ↓reduceDIte]
  · subst h; decide

end AsmExternal.FloatBridge
