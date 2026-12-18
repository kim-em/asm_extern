/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.FloatBridge.Ops
public import AsmExtern.FloatBridge.Compress

@[expose] public section

/-!
# Division

`pack_div` is the division analogue of `pack_mul`.
-/

open Float.Model UnpackedFloat
open X86Float IEEEFloat

namespace AsmExtern.FloatBridge

variable (F : Float.Model.Format)

/-- Round-to-odd of `4 m / d` is core's quarter-unit code for the quotient `m / d`. -/
theorem rto_four_mul (m d : Nat) (hd : 0 < d) :
    Fast.rto (4 * m) d = 4 * (m / d) + accCode (accuracyOfFraction (m % d) d) := by
  have hdm := Nat.div_add_mod m d
  have hr := Nat.mod_lt m hd
  generalize m / d = q at hdm
  generalize m % d = r at hdm hr
  subst hdm
  have h4 : 4 * (d * q + r) = (4 * r) + d * (4 * q) := by grind
  have hq : (4 * (d * q + r)) / d = 4 * q + (4 * r) / d := by
    rw [h4, Nat.add_mul_div_left _ _ hd]; lia
  have hm : (4 * (d * q + r)) % d = (4 * r) % d := by
    rw [h4, Nat.add_mul_mod_self_left]
  have ha := Nat.div_add_mod (4 * r) d
  have hb := Nat.mod_lt (4 * r) hd
  have ha4 : 4 * r / d < 4 := (Nat.div_lt_iff_lt_mul hd).2 (by lia)
  generalize 4 * r / d = a at ha ha4 hq
  generalize 4 * r % d = b at ha hb hm
  rw [Fast.rto_eq, hq, hm]
  have hcmp : compare (2 * r) d =
      if 2 * r < d then .lt else if 2 * r = d then .eq else .gt := by
    rcases Nat.lt_trichotomy (2 * r) d with h | h | h
    · rw [Nat.compare_eq_lt.2 h]; simp [h]
    · rw [Nat.compare_eq_eq.2 h]; simp [h]
    · rw [Nat.compare_eq_gt.2 h]; simp [Nat.not_lt.2 (Nat.le_of_lt h), Nat.ne_of_gt h]
  simp only [accuracyOfFraction, hcmp]
  have hda : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by lia
  rcases hda with rfl | rfl | rfl | rfl <;>
  by_cases hr0 : r = 0 <;> by_cases h1 : 2 * r < d <;> by_cases h2 : 2 * r = d <;>
  simp only [hr0, h1, h2, Nat.lt_irrefl, ↓reduceIte, accCode] <;> split <;> lia

theorem signOf_div (a b : Bool) : signOf a / signOf b = signOf (a != b) := by
  cases a <;> cases b <;> rfl

/-- `X86Float.Ref.div`'s result on two values that are not NaNs. -/
def divV (f : IEEEFloat.Format) (x y : Value f) : Bits f :=
  match x, y with
  | .inf _, .inf _ => (NaN.invalid f).1
  | .inf _, _ => Spec.inf f (x.sign != y.sign)
  | _, .inf _ => Spec.zero f (x.sign != y.sign)
  | x, y => if y.isZero then (if x.isZero then (NaN.invalid f).1 else Spec.inf f (x.sign != y.sign))
      else if x.sig = 0 then encode (Value.zero (x.sign != y.sign))
      else (Ref.roundBits f .nearestEven (x.sign != y.sign) x.sig y.sig (x.qexp - y.qexp)).1

theorem refDiv_fst (f : IEEEFloat.Format) (A B : Bits f) :
    (X86Float.Ref.div f .nearestEven A B).1 =
      if (decode A).isNaN then NaN.quiet A else if (decode B).isNaN then NaN.quiet B
      else divV f (decode A) (decode B) := by
  simp only [X86Float.Ref.div, IEEEFloat.Ref.div, x86_unpack2, x86_nan2, x86_invalid,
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
      split <;> simp_all [divV]
      all_goals first | rfl | (split <;> rfl) | (split <;> split <;> rfl)

/-- The finite nonzero case of division. -/
theorem pack_div_finite (s : Sign) (n d : Nat) (qx qy : Int) (hn : 0 < n) (hd : 0 < d) :
    (pack F (match divCore F n qx d qy with
      | (m, e, acc) => roundWithAccuracy F s m e acc)).toNat =
      (Ref.roundBits (x86 F) .nearestEven (signBool s) n d (qx - qy)).1.toNat := by
  simp only [divCore]
  generalize hT0 : F.targetExponent (totalExponent n qx - totalExponent d qy) = T0
  generalize he : min (qx - qy) T0 = e
  have hek : e ≤ qx - qy := by lia
  generalize hsh : (qx - qy - e).toNat = sh
  have hsh' : (sh : Int) = qx - qy - e := by lia
  rw [Nat.shiftLeft_eq]
  have hm0 : 0 < n * 2 ^ sh := Nat.mul_pos hn (Nat.two_pow_pos _)
  generalize hmdef : n * 2 ^ sh = m at hm0
  have hc := accCode_lt (accuracyOfFraction (m % d) d)
  have hpos : 4 * (m / d) + accCode (accuracyOfFraction (m % d) d) ≠ 0 := by
    rcases Nat.eq_zero_or_pos (m / d) with h0 | h0
    · have hdm := Nat.div_add_mod m d
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
      have : m % d ≠ 0 := by lia
      simp only [accuracyOfFraction, this, ite_false, h0]
      generalize compare (2 * (m % d)) d = o
      cases o <;> simp [accCode]
    · lia
  have hM := F.hm
  have hmin := minExponent_eq F
  -- the rounding lands no lower than `e`
  have hle : e ≤ F.targetExponent (totalExponent (m / d) e) := by
    simp only [Float.Model.Format.targetExponent, totalExponent, Float.Model.Format.mantissaBits]
      at hT0 ⊢
    by_cases hemin : e ≤ F.minExponent
    · lia
    · have hT0e : T0 = (n.log2 : Int) + 1 + qx - ((d.log2 : Int) + 1 + qy) -
          (F.mantissaBitsWithoutImplicit + 1) := by lia
      have hl : d.log2 + F.mantissaBitsWithoutImplicit + 1 ≤ n.log2 + sh := by lia
      have h1 : 2 ^ (d.log2 + F.mantissaBitsWithoutImplicit + 1) ≤ m := by
        rw [← hmdef]
        calc 2 ^ (d.log2 + F.mantissaBitsWithoutImplicit + 1)
            ≤ 2 ^ (n.log2 + sh) := Nat.pow_le_pow_right (by decide) hl
          _ = 2 ^ n.log2 * 2 ^ sh := Nat.pow_add _ _ _
          _ ≤ n * 2 ^ sh := Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hn))
      have h2 : 2 ^ F.mantissaBitsWithoutImplicit ≤ m / d := by
        rw [Nat.le_div_iff_mul_le hd]
        have hd2 := @Nat.lt_log2_self d
        have : 2 ^ F.mantissaBitsWithoutImplicit * d ≤
            2 ^ F.mantissaBitsWithoutImplicit * 2 ^ (d.log2 + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hd2)
        rw [← Nat.pow_add] at this
        rw [show F.mantissaBitsWithoutImplicit + (d.log2 + 1) =
          d.log2 + F.mantissaBitsWithoutImplicit + 1 by lia] at this
        lia
      have h3 : F.mantissaBitsWithoutImplicit ≤ (m / d).log2 :=
        (Nat.le_log2 (by have := Nat.two_pow_pos F.mantissaBitsWithoutImplicit; lia)).2 h2
      lia
  rw [pack_roundWithAccuracy F s _ _ _ hpos hle]
  simp only [Ref.roundBits]
  congr 2
  have hrto : Fast.rtoAt n d (qx - qy - (e - 2)) = 4 * (m / d) + accCode (accuracyOfFraction (m % d) d) := by
    unfold Fast.rtoAt
    rw [Fast.scale_eq]
    have e1 : (qx - qy - (e - 2)).toNat = sh + 2 := by lia
    have e2 : (-(qx - qy - (e - 2))).toNat = 0 := by lia
    rw [e1, e2, Nat.pow_zero, Nat.mul_one, ← rto_four_mul m d hd, ← hmdef, Nat.pow_add]
    congr 1; grind
  rw [round_fst_rto (x86 F) _ n d (qx - qy) (e - 2) hn hd, hrto]
  rw [hrto, ← Fast.log2_c _ _ (by lia), quantumExp_eq_targetExponent F hc hpos hle]
  lia

theorem pack_div_values (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (x y : Value (x86 F))
    (hvA : x.Valid) (hvB : y.Valid) (hA : ¬ x.isNaN = true) (hB : ¬ y.isNaN = true) :
    (pack F (UnpackedFloat.div F (ofValue F x) (ofValue F y))).toNat = (divV (x86 F) x y).toNat ∨
      (UnpackedFloat.div F (ofValue F x) (ofValue F y) = .notANumber ∧
        (decode (divV (x86 F) x y)).isNaN = true) := by
  cases x with
  | nan => simp [Value.isNaN] at hA
  | inf sa =>
    cases y with
    | nan => simp [Value.isNaN] at hB
    | inf sb =>
      right
      exact ⟨rfl, decode_invalid_isNaN F hM⟩
    | finite sb eb mb =>
      left
      simp only [ofValue, divV]
      by_cases h0 : (Value.finite sb eb mb : Value (x86 F)).sig = 0
      all_goals
        simp only [h0, ↓reduceDIte, UnpackedFloat.div, Spec.inf, UnpackedFloat.pack, signOf_div,
          Value.sign]
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
  | finite sa ea ma =>
    have hza := isZero_iff_sig F (.finite sa ea ma) rfl
    cases y with
    | nan => simp [Value.isNaN] at hB
    | inf sb =>
      left
      simp only [ofValue, divV]
      by_cases h0 : (Value.finite sa ea ma : Value (x86 F)).sig = 0
      all_goals
        simp only [h0, ↓reduceDIte, UnpackedFloat.div, Spec.zero, UnpackedFloat.pack, signOf_div,
          Value.sign]
        rw [toNat_packedZero, toNat_encode_zero, signBool_signOf]
    | finite sb eb mb =>
      have hzb := isZero_iff_sig F (.finite sb eb mb) rfl
      simp only [divV]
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
      · right
        simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.div, hza.2 h0x, hzb.2 h0y, ite_true,
          true_and]
        exact decode_invalid_isNaN F hM
      · left
        have hyz : y.isZero = false := by
          cases h : y.isZero
          · rfl
          · exact absurd (hzb.1 h) h0y
        simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.div, hyz, Bool.false_eq_true, ite_false,
          ite_true, signOf_div, UnpackedFloat.pack]
        rw [toNat_packedZero, toNat_encode_zero, signBool_signOf]
      · left
        have hxz : x.isZero = false := by
          cases h : x.isZero
          · rfl
          · exact absurd (hza.1 h) h0x
        simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.div, hzb.2 h0y, hxz, Bool.false_eq_true,
          ite_false, ite_true, signOf_div, UnpackedFloat.pack, Spec.inf]
        rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
      · left
        have hyz : y.isZero = false := by
          cases h : y.isZero
          · rfl
          · exact absurd (hzb.1 h) h0y
        simp only [h0x, h0y, ↓reduceDIte, UnpackedFloat.div, hyz, Bool.false_eq_true, ite_false,
          signOf_div]
        have := pack_div_finite F (signOf (sa != sb)) x.sig y.sig x.qexp y.qexp
          (Nat.pos_of_ne_zero h0x) (Nat.pos_of_ne_zero h0y)
        rw [signBool_signOf] at this
        exact this

theorem pack_div (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (a b : BitVec F.numBits) :
    pack F (UnpackedFloat.div F (unpack F a) (unpack F b)) =
      pack F (unpack F (ofX F (Spec.div (x86 F) .nearestEven (toX F a) (toX F b)).1)) := by
  rw [← Ref.div_eq_spec]
  apply pack_eq_pack_unpack_ofX'
  rw [unpack_eq_ofValue F a, unpack_eq_ofValue F b, refDiv_fst]
  generalize toX F a = A
  generalize toX F b = B
  by_cases hA : (decode A).isNaN = true
  · right
    rw [ofValue_eq_nan F hA, ite_eq_left hA]
    exact ⟨by simp [UnpackedFloat.div], decode_nan_quiet F hM A hA⟩
  by_cases hB : (decode B).isNaN = true
  · right
    rw [ofValue_eq_nan F hB, ite_eq_right hA, ite_eq_left hB]
    refine ⟨?_, decode_nan_quiet F hM B hB⟩
    cases ofValue F (decode A) <;> simp [UnpackedFloat.div]
  rw [ite_eq_right hA, ite_eq_right hB]
  exact pack_div_values F hM _ _ (decode_valid A) (decode_valid B) hA hB

end AsmExtern.FloatBridge
