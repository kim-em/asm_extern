/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.FloatBridge.Normalize
public import X86Float.Theory.ClassTables
public import X86Float.Theory.Representable

@[expose] public section

/-!
# Addition, subtraction and multiplication

For every core format `F` with at least two mantissa bits, `pack_add`, `pack_sub` and `pack_mul`
say that core's operation on unpacked operands packs to the same core float as `X86Float`'s
operation (`Spec.add` etc., to nearest even) on the same bits. NaN results are identified, so the
statements hold modulo the NaN encoding.
-/

open Float.Model UnpackedFloat
open X86Float IEEEFloat

namespace AsmExtern.FloatBridge

variable (F : Float.Model.Format)

theorem x86_wf (hM : 2 ≤ F.mantissaBitsWithoutImplicit) : (x86 F).WF :=
  ⟨F.he, by simp [x86]; lia⟩

/-! The layers of `x86Policy` under the generic reference operations (`IEEEFloat.Ref.add x86Policy`
and the rest, which `X86Float.Ref.add` and the rest are): no input or output flushing, tininess after
rounding, no underflow for an exact tiny result, and the NaN rules of `NaN.propagate`. So each layer
is the x86 operation it replaced, by definition. -/

theorem x86_unpack1 {f : IEEEFloat.Format} {α : Type} (a : Bits f) (k : Bits f → α × Flags) :
    x86Policy.unpack1 a k = k a := rfl

theorem x86_unpack2 {f : IEEEFloat.Format} {α : Type} (a b : Bits f)
    (k : Bits f → Bits f → α × Flags) : x86Policy.unpack2 a b k = k a b := rfl

theorem x86_nan1 {f : IEEEFloat.Format} (a : Bits f) : x86Policy.nan.nan1 a = NaN.propagate [a] := rfl

theorem x86_nan2 {f : IEEEFloat.Format} (a b : Bits f) :
    x86Policy.nan.nan2 a b = NaN.propagate [a, b] := rfl

theorem x86_invalid (f : IEEEFloat.Format) : x86Policy.invalid f = NaN.invalid f := rfl

theorem x86_finiteIntP (f : IEEEFloat.Format) (rm : RoundingMode) :
    IEEEFloat.Ref.finiteIntP x86Policy f rm = IEEEFloat.Ref.finiteInt f rm := rfl

theorem x86_roundBitsP (f : IEEEFloat.Format) (rm : RoundingMode) :
    IEEEFloat.Ref.roundBitsP x86Policy f rm = IEEEFloat.Ref.roundBits f rm := rfl

theorem x86_sqrtPosP (f : IEEEFloat.Format) (rm : RoundingMode) :
    IEEEFloat.Ref.sqrtPosP x86Policy f rm = IEEEFloat.Ref.sqrtPos f rm := rfl

/-- Rounding the exact value of a finite nonzero encoding gives it back. -/
theorem encode_refRound_self (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (B : Bits (x86 F))
    (hfin : (decode B).isFinite = true) (hnz : (decode B).sig ≠ 0) (j : Nat) :
    encode (Ref.round (x86 F) .nearestEven (decode B).sign ((decode B).sig * 2 ^ j) 1
      ((decode B).qexp - j)).1 = B := by
  rw [refRound_mul_two_pow _ _ _ _ _ _ _ Nat.one_pos]
  have h := Ref.roundBits_eq (x86 F) .nearestEven (decode B).sign (decode B).sig 1 (decode B).qexp
    Nat.one_pos
  simp only [Ref.roundBits] at h
  have e := congrArg Prod.fst h
  simp only at e
  rw [e]
  have hr : Value.signRat (decode B).sign * (((decode B).sig : Rat) / ((1 : Nat) : Rat)) *
      2 ^ (decode B).qexp = (decode B).rat := by
    rw [Ref.rat_eq]; grind
  rw [hr, roundBits_rat (x86_wf F hM) _ B hfin]
  rw [Ref.rat_eq]
  have h1 : Value.signRat (decode B).sign ≠ 0 := by
    cases (decode B).sign <;> simp [Value.signRat] <;> decide
  have h2 : ((decode B).sig : Rat) ≠ 0 := by exact_mod_cast hnz
  have h3 := RatPow.two_zpow_ne_zero (decode B).qexp
  intro h0
  rcases Rat.mul_eq_zero.1 h0 with h0 | h0
  · rcases Rat.mul_eq_zero.1 h0 with h0 | h0
    · exact h1 h0
    · exact h2 h0
  · exact h3 h0


theorem isNaN_decode_eq (A : Bits (x86 F)) : Bits.isNaN A = (decode A).isNaN := rfl

theorem decode_nan_quiet (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (A : Bits (x86 F))
    (h : (decode A).isNaN = true) : (decode (NaN.quiet A)).isNaN = true :=
  Bits.isNaN_quiet (x86_wf F hM) h

theorem decode_invalid_isNaN (hM : 2 ≤ F.mantissaBitsWithoutImplicit) :
    (decode (NaN.invalid (x86 F)).1).isNaN = true :=
  NaN.default_isNaN (x86_wf F hM)

theorem sint_eq (f : IEEEFloat.Format) (v : Value f) :
    Ref.sint f v = if v.sign then -(v.sig : Int) else v.sig := rfl

theorem apply_signOf (s : Bool) (n : Int) : (signOf s).apply n = if s then -n else n := by
  cases s <;> rfl

/-- Rounding the exact value of one finite nonzero value, scaled, gives its encoding. -/
theorem finiteInt_single (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (y : Value (x86 F))
    (hv : y.Valid) (hfin : y.isFinite = true) (hnz : y.sig ≠ 0) (j : Nat) (k : Int)
    (hk : k = y.qexp - j) (zs : Bool) :
    (Ref.finiteInt (x86 F) .nearestEven (Ref.sint (x86 F) y * 2 ^ j) k zs).1 = encode y := by
  have h := encode_refRound_self F hM (encode y) (by rw [decode_encode hv]; exact hfin)
    (by rw [decode_encode hv]; exact hnz) j
  rw [decode_encode hv] at h
  have hpos : (0 : Int) < 2 ^ j := Int.pow_pos (by decide)
  have hsig : (0 : Int) < y.sig := by exact_mod_cast Nat.pos_of_ne_zero hnz
  simp only [Ref.finiteInt, Ref.roundBits, sint_eq]
  by_cases hs' : y.sign = true
  case neg =>
    have hs : y.sign = false := by simpa using hs'
    have h0 : (y.sig : Int) * 2 ^ j ≠ 0 := Int.ne_of_gt (Int.mul_pos hsig hpos)
    simp only [hs, Bool.false_eq_true, ite_false, h0]
    rw [hs] at h
    rw [hk, ← h]
    congr 4
  case pos =>
    have hs := hs'
    have h0 : -((y.sig : Int) * 2 ^ j) ≠ 0 :=
      Int.neg_ne_zero.2 (Int.ne_of_gt (Int.mul_pos hsig hpos))
    simp only [hs, ite_true, Int.neg_mul]
    rw [ite_eq_right h0]
    rw [hs] at h
    rw [hk, ← h]
    have hl : decide (-((y.sig : Int) * 2 ^ j) < 0) = true :=
      decide_eq_true (Int.neg_neg_of_pos (Int.mul_pos hsig hpos))
    rw [hl, Int.natAbs_neg, Int.natAbs_mul]
    congr 4

theorem isZero_iff_sig (v : Value (x86 F)) (h : v.isFinite = true) : v.isZero = true ↔ v.sig = 0 := by
  cases v with
  | finite s be m =>
    simp only [Value.isZero, Value.cls, Value.sig]
    by_cases hbe : be = 0
    · subst hbe; by_cases hm : m = 0 <;> simp [hm]
    · have := Nat.two_pow_pos (x86 F).fracBits
      simp [hbe]
  | _ => simp [Value.isFinite] at h

/-- `X86Float.Ref.add`'s result on two values that are not NaNs. -/
def addV (f : IEEEFloat.Format) : Value f → Value f → Bits f
  | .inf s, .inf t => if s == t then Spec.inf f s else (NaN.invalid f).1
  | .inf s, _ => Spec.inf f s
  | _, .inf t => Spec.inf f t
  | x, y => (Ref.finiteInt f .nearestEven (Ref.sumExact f x y).1 (Ref.sumExact f x y).2
      (Spec.sumZeroSign f .nearestEven x y)).1

theorem refAdd_fst (f : IEEEFloat.Format) (A B : Bits f) :
    (X86Float.Ref.add f .nearestEven A B).1 =
      if (decode A).isNaN then NaN.quiet A else if (decode B).isNaN then NaN.quiet B
      else addV f (decode A) (decode B) := by
  simp only [X86Float.Ref.add, IEEEFloat.Ref.add, x86_unpack2, x86_nan2, x86_invalid,
    x86_finiteIntP, NaN.propagate_two]
  by_cases hA : (decode A).isNaN = true
  · have hA' : Bits.isNaN A = true := hA
    simp [hA, hA']
  · have hA' : (Bits.isNaN A) = false := by
      show (decode A).isNaN = false; simpa using hA
    by_cases hB : (decode B).isNaN = true
    · have hB' : Bits.isNaN B = true := hB
      simp [hA, hA', hB, hB']
    · have hB' : (Bits.isNaN B) = false := by
        show (decode B).isNaN = false; simpa using hB
      simp only [hA, hA', hB, hB', Bool.false_eq_true, ite_false]
      split <;> simp_all [addV] <;> split <;> rfl

/-- Core addition of two values that are not NaNs is `X86Float.Ref.add`'s. -/
theorem pack_add_values (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (x y : Value (x86 F))
    (hvA : x.Valid) (hvB : y.Valid) (hA : ¬ x.isNaN = true) (hB : ¬ y.isNaN = true) :
    (pack F (UnpackedFloat.add F (ofValue F x) (ofValue F y))).toNat = (addV (x86 F) x y).toNat ∨
      (UnpackedFloat.add F (ofValue F x) (ofValue F y) = .notANumber ∧
        (decode (addV (x86 F) x y)).isNaN = true) := by
  cases x with
  | nan => simp [Value.isNaN] at hA
  | inf sa =>
    cases y with
    | nan => simp [Value.isNaN] at hB
    | inf sb =>
      by_cases hs : sa = sb
      · subst hs
        left
        simp only [ofValue, UnpackedFloat.add, addV, beq_self_eq_true, ite_true, Spec.inf,
          UnpackedFloat.pack]
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
      · right
        have hs' : (signOf sa == signOf sb) = false := by
          cases sa <;> cases sb <;> simp_all [signOf]
        simp only [ofValue, UnpackedFloat.add, addV, hs', hs, beq_iff_eq, ite_false]
        exact ⟨by simp, decode_invalid_isNaN F hM⟩
    | finite sb eb mb =>
      left
      simp only [ofValue, addV, Spec.inf]
      split <;> simp only [UnpackedFloat.add, UnpackedFloat.pack] <;>
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
  | finite sa ea ma =>
    cases y with
    | nan => simp [Value.isNaN] at hB
    | inf sb =>
      left
      simp only [ofValue, addV, Spec.inf]
      split <;> simp only [UnpackedFloat.add, UnpackedFloat.pack] <;>
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
    | finite sb eb mb =>
      left
      simp only [addV, Ref.sumExact]
      have hfa : (Value.finite sa ea ma : Value (x86 F)).isFinite = true := rfl
      have hfb : (Value.finite sb eb mb : Value (x86 F)).isFinite = true := rfl
      generalize hx : (Value.finite sa ea ma : Value (x86 F)) = x at *
      generalize hy : (Value.finite sb eb mb : Value (x86 F)) = y at *
      have hxs : x.sign = sa := by rw [← hx]; rfl
      have hys : y.sign = sb := by rw [← hy]; rfl
      have hox : ofValue F x = if h : x.sig = 0 then .zero (signOf sa)
          else .finite (signOf sa) x.sig x.qexp (Nat.pos_of_ne_zero h) := by rw [← hx]; rfl
      have hoy : ofValue F y = if h : y.sig = 0 then .zero (signOf sb)
          else .finite (signOf sb) y.sig y.qexp (Nat.pos_of_ne_zero h) := by rw [← hy]; rfl
      rw [hox, hoy]
      have hzx := isZero_iff_sig F x hfa
      have hzy := isZero_iff_sig F y hfb
      have hsx : x.sig = 0 → Ref.sint (x86 F) x = 0 := fun h => by simp [sint_eq, h]
      have hsy : y.sig = 0 → Ref.sint (x86 F) y = 0 := fun h => by simp [sint_eq, h]
      by_cases h0x : x.sig = 0 <;> by_cases h0y : y.sig = 0
      · simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.add, hsx h0x, hsy h0y, Int.zero_mul,
          Int.add_zero, Ref.finiteInt, ite_true, UnpackedFloat.pack]
        rw [toNat_encode_zero, Spec.sumZeroSign, (hzx).2 h0x, (hzy).2 h0y, hxs, hys]
        by_cases hs : sa = sb
        · subst hs; simp [toNat_packedZero]
        · have hs' : (signOf sa == signOf sb) = false := by
            cases sa <;> cases sb <;> simp_all [signOf]
          simp [hs, hs', toNat_packedZero, signBool]
      · simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.add, hsx h0x, Int.zero_mul, Int.zero_add]
        have e : ofValue F y = .finite (signOf sb) y.sig y.qexp (Nat.pos_of_ne_zero h0y) := by
          rw [hoy]; simp [h0y]
        rw [finiteInt_single F hM y hvB hfb h0y _ _ (by lia), ← e,
          pack_ofValue F _ hvB (by rw [← hy]; rfl)]
      · simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.add, hsy h0y, Int.zero_mul, Int.add_zero]
        have e : ofValue F x = .finite (signOf sa) x.sig x.qexp (Nat.pos_of_ne_zero h0x) := by
          rw [hox]; simp [h0x]
        rw [finiteInt_single F hM x hvA hfa h0x _ _ (by lia), ← e,
          pack_ofValue F _ hvA (by rw [← hx]; rfl)]
      · simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.add, decreaseExponent]
        rw [pack_normalize]
        have hz : Spec.sumZeroSign (x86 F) .nearestEven x y = false := by
          have : x.isZero = false := by
            cases h : x.isZero
            · rfl
            · exact absurd (hzx.1 h) h0x
          simp [Spec.sumZeroSign, this]
        rw [hz]
        congr 4
        all_goals
          simp only [apply_signOf, sint_eq, hxs, hys, Nat.shiftLeft_eq]
          split <;> simp [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]

theorem pack_add (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (a b : BitVec F.numBits) :
    pack F (UnpackedFloat.add F (unpack F a) (unpack F b)) =
      pack F (unpack F (ofX F (Spec.add (x86 F) .nearestEven (toX F a) (toX F b)).1)) := by
  rw [← Ref.add_eq_spec]
  apply pack_eq_pack_unpack_ofX'
  rw [unpack_eq_ofValue F a, unpack_eq_ofValue F b, refAdd_fst]
  generalize toX F a = A
  generalize toX F b = B
  by_cases hA : (decode A).isNaN = true
  · right
    rw [ofValue_eq_nan F hA, ite_eq_left hA]
    exact ⟨by simp [UnpackedFloat.add], decode_nan_quiet F hM A hA⟩
  by_cases hB : (decode B).isNaN = true
  · right
    rw [ofValue_eq_nan F hB, ite_eq_right hA, ite_eq_left hB]
    refine ⟨?_, decode_nan_quiet F hM B hB⟩
    cases ofValue F (decode A) <;> simp [UnpackedFloat.add]
  rw [ite_eq_right hA, ite_eq_right hB]
  exact pack_add_values F hM _ _ (decode_valid A) (decode_valid B) hA hB

/-! ### Subtraction -/

/-- Negation of a decoded value. -/
def negV {f : IEEEFloat.Format} : Value f → Value f
  | .finite s be m => .finite (!s) be m
  | .inf s => .inf (!s)
  | v => v

theorem negV_valid {f : IEEEFloat.Format} {v : Value f} (h : v.Valid) : (negV v).Valid := by
  cases v <;> exact h

theorem negV_isNaN {f : IEEEFloat.Format} (v : Value f) : (negV v).isNaN = v.isNaN := by
  cases v <;> rfl

theorem ofValue_negV (v : Value (x86 F)) : ofValue F (negV v) = (ofValue F v).neg := by
  cases v with
  | finite s be m =>
    have h1 : (Value.finite (!s) be m : Value (x86 F)).sig = (Value.finite s be m).sig := rfl
    have h2 : (Value.finite (!s) be m : Value (x86 F)).qexp = (Value.finite s be m).qexp := rfl
    simp only [negV, ofValue, h1, h2]
    by_cases h : (Value.finite s be m : Value (x86 F)).sig = 0 <;>
      simp only [h, ↓reduceDIte, UnpackedFloat.neg] <;> cases s <;> rfl
  | inf s => cases s <;> rfl
  | nan => rfl

theorem sub_eq_add_neg (x y : UnpackedFloat) : UnpackedFloat.sub F x y = UnpackedFloat.add F x y.neg := by
  cases x <;> cases y <;>
    simp [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg]
  rename_i s₂ _ _ _
  cases s₂ <;> simp [Sign.apply, Int.sub_eq_add_neg]

/-- `X86Float.Ref.sub`'s result on two values that are not NaNs. -/
def subV (f : IEEEFloat.Format) : Value f → Value f → Bits f
  | .inf s, .inf t => if s != t then Spec.inf f s else (NaN.invalid f).1
  | .inf s, _ => Spec.inf f s
  | _, .inf t => Spec.inf f (!t)
  | x, y =>
    let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
    (Ref.finiteInt f .nearestEven (Ref.sumExact f x y').1 (Ref.sumExact f x y').2
      (Spec.sumZeroSign f .nearestEven x y')).1

theorem subV_eq (f : IEEEFloat.Format) (x y : Value f) : subV f x y = addV f x (negV y) := by
  cases x <;> cases y <;> simp [subV, addV, negV]
  rename_i s t
  cases s <;> cases t <;> rfl

theorem refSub_fst (f : IEEEFloat.Format) (A B : Bits f) :
    (X86Float.Ref.sub f .nearestEven A B).1 =
      if (decode A).isNaN then NaN.quiet A else if (decode B).isNaN then NaN.quiet B
      else addV f (decode A) (negV (decode B)) := by
  rw [← subV_eq]
  simp only [X86Float.Ref.sub, IEEEFloat.Ref.sub, x86_unpack2, x86_nan2, x86_invalid,
    x86_finiteIntP, NaN.propagate_two]
  by_cases hA : (decode A).isNaN = true
  · have hA' : Bits.isNaN A = true := hA
    simp [hA, hA']
  · have hA' : (Bits.isNaN A) = false := by
      show (decode A).isNaN = false; simpa using hA
    by_cases hB : (decode B).isNaN = true
    · have hB' : Bits.isNaN B = true := hB
      simp [hA, hA', hB, hB']
    · have hB' : (Bits.isNaN B) = false := by
        show (decode B).isNaN = false; simpa using hB
      simp only [hA, hA', hB, hB', Bool.false_eq_true, ite_false]
      split <;> simp_all [subV]
      all_goals first | rfl | (split <;> rfl)

theorem pack_sub (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (a b : BitVec F.numBits) :
    pack F (UnpackedFloat.sub F (unpack F a) (unpack F b)) =
      pack F (unpack F (ofX F (Spec.sub (x86 F) .nearestEven (toX F a) (toX F b)).1)) := by
  rw [← Ref.sub_eq_spec]
  apply pack_eq_pack_unpack_ofX'
  rw [unpack_eq_ofValue F a, unpack_eq_ofValue F b, refSub_fst, sub_eq_add_neg, ← ofValue_negV]
  generalize toX F a = A
  generalize toX F b = B
  by_cases hA : (decode A).isNaN = true
  · right
    rw [ofValue_eq_nan F hA, ite_eq_left hA]
    exact ⟨by simp [UnpackedFloat.add], decode_nan_quiet F hM A hA⟩
  by_cases hB : (decode B).isNaN = true
  · right
    rw [ofValue_eq_nan F (v := negV (decode B)) (by rw [negV_isNaN]; exact hB), ite_eq_right hA,
      ite_eq_left hB]
    refine ⟨?_, decode_nan_quiet F hM B hB⟩
    cases ofValue F (decode A) <;> simp [UnpackedFloat.add]
  rw [ite_eq_right hA, ite_eq_right hB]
  exact pack_add_values F hM _ _ (decode_valid A) (negV_valid (decode_valid B)) hA
    (by rw [negV_isNaN]; exact hB)

/-! ### Multiplication -/

/-- The shape of a finite nonzero value as core sees it. -/
theorem canonical (v : Value (x86 F)) (hv : v.Valid) (hfin : v.isFinite = true) (hnz : v.sig ≠ 0) :
    v.sig < 2 ^ (F.mantissaBitsWithoutImplicit + 1) ∧ F.minExponent ≤ v.qexp ∧
      (v.sig < 2 ^ F.mantissaBitsWithoutImplicit → v.qexp = F.minExponent) ∧
      (2 ^ F.mantissaBitsWithoutImplicit ≤ v.sig ∨ v.qexp = F.minExponent) := by
  cases v with
  | finite s be m =>
    have hmin := minExponent_eq F
    have hB := one_le_two_pow_exponentBits_sub_one F
    have hP := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
    have hpM : 2 ^ (F.mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ F.mantissaBitsWithoutImplicit := by
      rw [Nat.pow_succ]; lia
    simp only [Value.Valid, IEEEFloat.Format.maxBExp, x86_e, x86_fracBits] at hv
    simp only [Value.sig, Value.qexp, x86_bias, x86_fracBits, Float.Model.Format.exponentBias] at *
    rw [hpM]
    by_cases hbe : be = 0
    · subst hbe; simp only [↓reduceIte] at *; lia
    · simp only [hbe, ↓reduceIte] at *; lia
  | _ => simp [Value.isFinite] at hfin

theorem signOf_mul (a b : Bool) : signOf a * signOf b = signOf (a != b) := by
  cases a <;> cases b <;> rfl

/-- `X86Float.Ref.mul`'s result on two values that are not NaNs. -/
def mulV (f : IEEEFloat.Format) (x y : Value f) : Bits f :=
  match x, y with
  | .inf _, y => if y.isZero then (NaN.invalid f).1 else Spec.inf f (x.sign != y.sign)
  | x, .inf _ => if x.isZero then (NaN.invalid f).1 else Spec.inf f (x.sign != y.sign)
  | x, y => if x.sig * y.sig = 0 then encode (Value.zero (x.sign != y.sign))
      else (Ref.roundBits f .nearestEven (x.sign != y.sign) (x.sig * y.sig) 1 (x.qexp + y.qexp)).1

theorem refMul_fst (f : IEEEFloat.Format) (A B : Bits f) :
    (X86Float.Ref.mul f .nearestEven A B).1 =
      if (decode A).isNaN then NaN.quiet A else if (decode B).isNaN then NaN.quiet B
      else mulV f (decode A) (decode B) := by
  simp only [X86Float.Ref.mul, IEEEFloat.Ref.mul, x86_unpack2, x86_nan2, x86_invalid,
    x86_roundBitsP, NaN.propagate_two, ← Ref.decode_sign]
  by_cases hA : (decode A).isNaN = true
  · have hA' : Bits.isNaN A = true := hA
    simp [hA, hA']
  · have hA' : (Bits.isNaN A) = false := by
      show (decode A).isNaN = false; simpa using hA
    by_cases hB : (decode B).isNaN = true
    · have hB' : Bits.isNaN B = true := hB
      simp [hA, hA', hB, hB']
    · have hB' : (Bits.isNaN B) = false := by
        show (decode B).isNaN = false; simpa using hB
      simp only [hA, hA', hB, hB', Bool.false_eq_true, ite_false]
      split <;> simp_all [mulV]
      all_goals first | rfl | (split <;> rfl)

theorem pack_mul_values (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (x y : Value (x86 F))
    (hvA : x.Valid) (hvB : y.Valid) (hA : ¬ x.isNaN = true) (hB : ¬ y.isNaN = true) :
    (pack F (UnpackedFloat.mul F (ofValue F x) (ofValue F y))).toNat = (mulV (x86 F) x y).toNat ∨
      (UnpackedFloat.mul F (ofValue F x) (ofValue F y) = .notANumber ∧
        (decode (mulV (x86 F) x y)).isNaN = true) := by
  cases x with
  | nan => simp [Value.isNaN] at hA
  | inf sa =>
    cases y with
    | nan => simp [Value.isNaN] at hB
    | inf sb =>
      left
      have : (Value.inf sb : Value (x86 F)).isZero = false := rfl
      simp only [ofValue, UnpackedFloat.mul, mulV, Spec.inf, UnpackedFloat.pack, signOf_mul, this,
        Bool.false_eq_true, ite_false, Value.sign]
      rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
    | finite sb eb mb =>
      have hz := isZero_iff_sig F (.finite sb eb mb) rfl
      simp only [ofValue, mulV]
      by_cases h0 : (Value.finite sb eb mb : Value (x86 F)).sig = 0
      · right
        simp only [h0, ↓reduceDIte, UnpackedFloat.mul, hz.2 h0, ite_true, true_and]
        exact decode_invalid_isNaN F hM
      · left
        have h0' : (Value.finite sb eb mb : Value (x86 F)).isZero = false := by
          cases h : (Value.finite sb eb mb : Value (x86 F)).isZero
          · rfl
          · exact absurd (hz.1 h) h0
        simp only [h0, ↓reduceDIte, UnpackedFloat.mul, h0', Bool.false_eq_true, ite_false,
          Spec.inf, UnpackedFloat.pack, signOf_mul, Value.sign]
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
  | finite sa ea ma =>
    have hza := isZero_iff_sig F (.finite sa ea ma) rfl
    cases y with
    | nan => simp [Value.isNaN] at hB
    | inf sb =>
      simp only [ofValue, mulV]
      by_cases h0 : (Value.finite sa ea ma : Value (x86 F)).sig = 0
      · right
        simp only [h0, ↓reduceDIte, UnpackedFloat.mul, hza.2 h0, ite_true, true_and]
        exact decode_invalid_isNaN F hM
      · left
        have h0' : (Value.finite sa ea ma : Value (x86 F)).isZero = false := by
          cases h : (Value.finite sa ea ma : Value (x86 F)).isZero
          · rfl
          · exact absurd (hza.1 h) h0
        simp only [h0, ↓reduceDIte, UnpackedFloat.mul, h0', Bool.false_eq_true, ite_false,
          Spec.inf, UnpackedFloat.pack, signOf_mul, Value.sign]
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
    | finite sb eb mb =>
      left
      simp only [mulV]
      have hfa : (Value.finite sa ea ma : Value (x86 F)).isFinite = true := rfl
      have hfb : (Value.finite sb eb mb : Value (x86 F)).isFinite = true := rfl
      generalize hx : (Value.finite sa ea ma : Value (x86 F)) = x at *
      generalize hy : (Value.finite sb eb mb : Value (x86 F)) = y at *
      have hxs : x.sign = sa := by rw [← hx]; rfl
      have hys : y.sign = sb := by rw [← hy]; rfl
      have hox : ofValue F x = if h : x.sig = 0 then .zero (signOf sa)
          else .finite (signOf sa) x.sig x.qexp (Nat.pos_of_ne_zero h) := by rw [← hx]; rfl
      have hoy : ofValue F y = if h : y.sig = 0 then .zero (signOf sb)
          else .finite (signOf sb) y.sig y.qexp (Nat.pos_of_ne_zero h) := by rw [← hy]; rfl
      rw [hox, hoy, hxs, hys]
      by_cases h0x : x.sig = 0 <;> by_cases h0y : y.sig = 0
      all_goals
        simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.mul, Nat.zero_mul, Nat.mul_zero, ite_true,
          signOf_mul]
      · simp only [UnpackedFloat.pack]; rw [toNat_packedZero, toNat_encode_zero, signBool_signOf]
      · simp only [UnpackedFloat.pack]; rw [toNat_packedZero, toNat_encode_zero, signBool_signOf]
      · simp only [UnpackedFloat.pack]; rw [toNat_packedZero, toNat_encode_zero, signBool_signOf]
      · have hp : x.sig * y.sig ≠ 0 := Nat.mul_ne_zero h0x h0y
        rw [ite_eq_right hp]
        have ⟨hx1, hx2, hx3, _⟩ := canonical F x hvA hfa h0x
        have ⟨hy1, hy2, hy3, _⟩ := canonical F y hvB hfb h0y
        rw [pack_roundWithAccuracy F _ _ _ _ (by simp only [accCode]; lia)]
        · simp only [accCode, Nat.add_zero, Ref.roundBits, signBool_signOf]
          rw [show 4 * (x.sig * y.sig) = x.sig * y.sig * 2 ^ 2 by lia,
            show x.qexp + y.qexp - 2 = x.qexp + y.qexp - ((2 : Nat) : Int) by rfl,
            refRound_mul_two_pow _ _ _ _ _ _ _ Nat.one_pos]
        · have hmin := minExponent_eq F
          have hB := one_le_two_pow_exponentBits_sub_one F
          simp only [Float.Model.Format.targetExponent, totalExponent, Float.Model.Format.mantissaBits]
          by_cases hl : F.mantissaBitsWithoutImplicit ≤ (x.sig * y.sig).log2
          · lia
          · have hlt : x.sig * y.sig < 2 ^ F.mantissaBitsWithoutImplicit :=
              (Nat.log2_lt hp).1 (by lia)
            have e1 := hx3 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0y)) hlt)
            have e2 := hy3 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0x)) hlt)
            lia

theorem pack_mul (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (a b : BitVec F.numBits) :
    pack F (UnpackedFloat.mul F (unpack F a) (unpack F b)) =
      pack F (unpack F (ofX F (Spec.mul (x86 F) .nearestEven (toX F a) (toX F b)).1)) := by
  rw [← Ref.mul_eq_spec]
  apply pack_eq_pack_unpack_ofX'
  rw [unpack_eq_ofValue F a, unpack_eq_ofValue F b, refMul_fst]
  generalize toX F a = A
  generalize toX F b = B
  by_cases hA : (decode A).isNaN = true
  · right
    rw [ofValue_eq_nan F hA, ite_eq_left hA]
    exact ⟨by simp [UnpackedFloat.mul], decode_nan_quiet F hM A hA⟩
  by_cases hB : (decode B).isNaN = true
  · right
    rw [ofValue_eq_nan F hB, ite_eq_right hA, ite_eq_left hB]
    refine ⟨?_, decode_nan_quiet F hM B hB⟩
    cases ofValue F (decode A) <;> simp [UnpackedFloat.mul]
  rw [ite_eq_right hA, ite_eq_right hB]
  exact pack_mul_values F hM _ _ (decode_valid A) (decode_valid B) hA hB

end AsmExtern.FloatBridge
