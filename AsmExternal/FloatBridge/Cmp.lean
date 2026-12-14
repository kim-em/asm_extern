/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Ops

@[expose] public section

/-!
# Comparison

`cmp_eq` says `Spec.cmp` (used by `ucomiss`, `comiss`, `minss`, `maxss` and their `sd` forms) is
core's `compare` on the unpacked operands, read through `toCmp`.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

variable (F : Float.Model.Format)

/-- An `Option Ordering` as an x86 comparison outcome. -/
def toCmp : Option Ordering → Spec.Cmp
  | none => .unordered
  | some .lt => .lt
  | some .eq => .eq
  | some .gt => .gt

/-- The integer comparison `Ref.cmp` performs. -/
theorem icmp_eq (a b : Int) :
    (if a < b then Spec.Cmp.lt else if b < a then .gt else .eq) = toCmp (some (compare a b)) := by
  rcases Int.lt_trichotomy a b with h | h | h
  · rw [Int.compare_eq_lt.2 h]; simp [h, toCmp]
  · subst h; simp [toCmp, Int.lt_irrefl]
  · rw [Int.compare_eq_gt.2 h]; simp [h, Int.not_lt.2 (Int.le_of_lt h), toCmp]

/-- On canonical significands, comparing the values scaled to the smaller quantum is the
lexicographic comparison of (exponent, significand). -/
theorem compare_scaled (x y : Value (x86 F)) (hvx : x.Valid) (hvy : y.Valid)
    (hfx : x.isFinite = true) (hfy : y.isFinite = true) (h0x : x.sig ≠ 0) (h0y : y.sig ≠ 0) :
    compare (x.sig * 2 ^ (x.qexp - min x.qexp y.qexp).toNat)
        (y.sig * 2 ^ (y.qexp - min x.qexp y.qexp).toNat) =
      (compare x.qexp y.qexp).then (compare x.sig y.sig) := by
  have ⟨hx1, hx2, _, hx4⟩ := canonical F x hvx hfx h0x
  have ⟨hy1, hy2, _, hy4⟩ := canonical F y hvy hfy h0y
  have hpM : 2 ^ (F.mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ F.mantissaBitsWithoutImplicit := by
    rw [Nat.pow_succ]; omega
  rw [hpM] at hx1 hy1
  have key : ∀ (j : Nat), 1 ≤ j → 2 * 2 ^ F.mantissaBitsWithoutImplicit ≤
      2 ^ F.mantissaBitsWithoutImplicit * 2 ^ j := by
    intro j hj
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ this
  rcases Int.lt_trichotomy x.qexp y.qexp with h | h | h
  · rw [Int.compare_eq_lt.2 h, Ordering.lt_then]
    have e1 : (x.qexp - min x.qexp y.qexp).toNat = 0 := by omega
    rw [e1, Nat.pow_zero, Nat.mul_one]
    have hy : 2 ^ F.mantissaBitsWithoutImplicit ≤ y.sig := by omega
    have := key (y.qexp - min x.qexp y.qexp).toNat (by omega)
    have := Nat.mul_le_mul_right (2 ^ (y.qexp - min x.qexp y.qexp).toNat) hy
    exact Nat.compare_eq_lt.2 (by omega)
  · rw [h, Int.compare_eq_eq.2 rfl, Ordering.eq_then]
    simp
  · rw [Int.compare_eq_gt.2 h, Ordering.gt_then]
    have e1 : (y.qexp - min x.qexp y.qexp).toNat = 0 := by omega
    rw [e1, Nat.pow_zero, Nat.mul_one]
    have hx : 2 ^ F.mantissaBitsWithoutImplicit ≤ x.sig := by omega
    have := key (x.qexp - min x.qexp y.qexp).toNat (by omega)
    have := Nat.mul_le_mul_right (2 ^ (x.qexp - min x.qexp y.qexp).toNat) hx
    exact Nat.compare_eq_gt.2 (by omega)

theorem icmp_nat (X Y : Nat) :
    (if (X : Int) < Y then Spec.Cmp.lt else if (Y : Int) < X then .gt else .eq) =
      toCmp (some (compare X Y)) := by
  rcases Nat.lt_trichotomy X Y with h | h | h
  · rw [Nat.compare_eq_lt.2 h]; simp [h, toCmp]
  · subst h; simp [toCmp]
  · rw [Nat.compare_eq_gt.2 h]; simp [h, Nat.not_lt.2 (Nat.le_of_lt h), toCmp]

theorem icmp_neg (X Y : Nat) :
    (if -(X : Int) < -Y then Spec.Cmp.lt else if -(Y : Int) < -X then .gt else .eq) =
      toCmp (some (compare X Y).swap) := by
  rcases Nat.lt_trichotomy X Y with h | h | h
  · rw [Nat.compare_eq_lt.2 h]
    have : ¬ -(X : Int) < -Y := by omega
    have : -(Y : Int) < -X := by omega
    simp [*, toCmp, Ordering.swap]
  · subst h; simp [toCmp, Ordering.swap]
  · rw [Nat.compare_eq_gt.2 h]
    have : -(X : Int) < -Y := by omega
    simp [*, toCmp, Ordering.swap]

theorem scaled_pos (x : Value (x86 F)) (h0 : x.sig ≠ 0) (j : Nat) : 0 < x.sig * 2 ^ j :=
  Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.two_pow_pos _)

/-- Core's comparison of two decoded values is `Ref.cmp`'s. -/
theorem cmp_values (x y : Value (x86 F)) (hvx : x.Valid) (hvy : y.Valid)
    (hfx : x.isFinite = true) (hfy : y.isFinite = true) :
    (if Ref.sint (x86 F) x * 2 ^ (x.qexp - min x.qexp y.qexp).toNat <
        Ref.sint (x86 F) y * 2 ^ (y.qexp - min x.qexp y.qexp).toNat then Spec.Cmp.lt
      else if Ref.sint (x86 F) y * 2 ^ (y.qexp - min x.qexp y.qexp).toNat <
        Ref.sint (x86 F) x * 2 ^ (x.qexp - min x.qexp y.qexp).toNat then .gt else .eq) =
      toCmp ((ofValue F x).compare (ofValue F y)) := by
  cases x with
  | finite sa ea ma =>
    cases y with
    | finite sb eb mb =>
      generalize hx : (Value.finite sa ea ma : Value (x86 F)) = x at *
      generalize hy : (Value.finite sb eb mb : Value (x86 F)) = y at *
      have hxs : x.sign = sa := by rw [← hx]; rfl
      have hys : y.sign = sb := by rw [← hy]; rfl
      have hox : ofValue F x = if h : x.sig = 0 then .zero (signOf sa)
          else .finite (signOf sa) x.sig x.qexp (Nat.pos_of_ne_zero h) := by rw [← hx]; rfl
      have hoy : ofValue F y = if h : y.sig = 0 then .zero (signOf sb)
          else .finite (signOf sb) y.sig y.qexp (Nat.pos_of_ne_zero h) := by rw [← hy]; rfl
      rw [hox, hoy]
      simp only [sint_eq, hxs, hys]
      have cs := compare_scaled F x y hvx hvy hfx hfy
      have px := scaled_pos F x
      have py := scaled_pos F y
      have ex : ∀ j : Nat, (x.sig : Int) * 2 ^ j = ((x.sig * 2 ^ j : Nat) : Int) := by
        intro j; push_cast; rfl
      have ey : ∀ j : Nat, (y.sig : Int) * 2 ^ j = ((y.sig * 2 ^ j : Nat) : Int) := by
        intro j; push_cast; rfl
      have nx : ∀ j : Nat, -(x.sig : Int) * 2 ^ j = -((x.sig * 2 ^ j : Nat) : Int) := by
        intro j; rw [Int.neg_mul, ex]
      have ny : ∀ j : Nat, -(y.sig : Int) * 2 ^ j = -((y.sig * 2 ^ j : Nat) : Int) := by
        intro j; rw [Int.neg_mul, ey]
      have zx : x.sig = 0 → x.sig * 2 ^ (x.qexp - min x.qexp y.qexp).toNat = 0 := fun h => by
        rw [h, Nat.zero_mul]
      have zy : y.sig = 0 → y.sig * 2 ^ (y.qexp - min x.qexp y.qexp).toNat = 0 := fun h => by
        rw [h, Nat.zero_mul]
      have px' := fun h => px h (x.qexp - min x.qexp y.qexp).toNat
      have py' := fun h => py h (y.qexp - min x.qexp y.qexp).toNat
      cases sa <;> cases sb <;> simp only [ite_true, ite_false, Bool.false_eq_true, ex, ey, nx, ny]
      all_goals
        generalize x.sig * 2 ^ (x.qexp - min x.qexp y.qexp).toNat = X at cs px' zx
        generalize y.sig * 2 ^ (y.qexp - min x.qexp y.qexp).toNat = Y at cs py' zy
        by_cases h0x : x.sig = 0 <;> by_cases h0y : y.sig = 0 <;>
          simp only [h0x, h0y, ↓reduceDIte, signOf, UnpackedFloat.compare]
      all_goals first
        | (exact (icmp_nat X Y).trans (by rw [cs h0x h0y]))
        | (exact (icmp_neg X Y).trans (by rw [cs h0x h0y]))
        | (have := px' h0x; have := py' h0y
           split <;> (try split) <;> first | rfl | (exfalso; omega))
        | (have := zx h0x; have := py' h0y
           split <;> (try split) <;> first | rfl | (exfalso; omega))
        | (have := px' h0x; have := zy h0y
           split <;> (try split) <;> first | rfl | (exfalso; omega))
        | (have := zx h0x; have := zy h0y
           split <;> (try split) <;> first | rfl | (exfalso; omega))
        | skip
      all_goals done
    | _ => simp [Value.isFinite] at hfy
  | _ => simp [Value.isFinite] at hfx

/-- `Spec.cmp` (what `ucomiss`/`comiss` and `minss`/`maxss` use) is core's `compare` on the
unpacked operands. -/
theorem cmp_eq (a b : BitVec F.numBits) :
    Spec.cmp (x86 F) (toX F a) (toX F b) = toCmp ((unpack F a).compare (unpack F b)) := by
  rw [← Ref.cmp_eq_spec, unpack_eq_ofValue, unpack_eq_ofValue]
  have hva := decode_valid (toX F a)
  have hvb := decode_valid (toX F b)
  simp only [Ref.cmp]
  generalize decode (toX F a) = x at *
  generalize decode (toX F b) = y at *
  cases x with
  | nan sa qa => simp [Value.isNaN, ofValue, UnpackedFloat.compare, toCmp]
  | inf sa =>
    cases y with
    | nan sb qb =>
      cases sa <;> simp [Value.isNaN, ofValue, UnpackedFloat.compare, toCmp, signOf]
    | inf sb =>
      cases sa <;> cases sb <;>
        simp [Value.isNaN, Value.isInf, ofValue, UnpackedFloat.compare, toCmp, signOf, compare]
    | finite sb eb mb =>
      by_cases h : (Value.finite sb eb mb : Value (x86 F)).sig = 0 <;>
      cases sa <;> cases sb <;>
        simp [Value.isNaN, ofValue, UnpackedFloat.compare, toCmp, signOf, h]
  | finite sa ea ma =>
    cases y with
    | nan sb qb =>
      by_cases h : (Value.finite sa ea ma : Value (x86 F)).sig = 0 <;>
      simp [Value.isNaN, ofValue, UnpackedFloat.compare, toCmp, h]
    | inf sb =>
      by_cases h : (Value.finite sa ea ma : Value (x86 F)).sig = 0 <;>
      cases sa <;> cases sb <;>
        simp [Value.isNaN, ofValue, UnpackedFloat.compare, toCmp, signOf, h]
    | finite sb eb mb =>
      simp only [Value.isNaN, Bool.or_false, Bool.false_eq_true, ite_false, Value.isInf,
        Int.lt_irrefl]
      exact cmp_values F _ _ hva hvb rfl rfl

end AsmExternal.FloatBridge
