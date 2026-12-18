/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.AsmExtern.Sqrt
public import X86Float.Theory.ClassTables
public import X86Float.Theory.ToInt

/-!
# hardwarefloat's operations over the reals

For a core format `F` with at least two trailing significand bits and finite operands `a` and `b`,
the encodings hardwarefloat's `Spec.add`, `Spec.sub`, `Spec.mul`, `Spec.div` and `Spec.sqrt`
(to nearest even) produce, as `Real.toNearest F` of the exact real result when that is not zero,
and the signed zero otherwise; division by zero and the square root of a negative number;
`Spec.ofInt` as `Real.toNearest F` of the integer; `Spec.toInt?` as the truncation of the real
value toward zero.

Here `F.toReal a.toNat` is the real value of the bit pattern `a`, and `2 ^ (w + t)` (the sign
bit) is the encoding of `-0`.
-/

@[expose] public section

open X86Float IEEEFloat Float.Model AsmExtern.FloatBridge

namespace MathlibFloat.AsmExtern

variable {F : Float.Model.Format}

/-! ### Zeros and signs -/

theorem toNat_finite (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {q : ℚ} (zs : Bool)
    (hq : (q : ℝ) ≠ 0) :
    (Spec.finite (x86 F) .nearestEven q zs).1.toNat = Real.toNearest F q := by
  have : q ≠ 0 := by exact_mod_cast hq
  simp only [Spec.finite, this, ite_false]
  exact toNat_encode_round hM q

theorem toNat_finite_zero (zs : Bool) :
    (Spec.finite (x86 F) .nearestEven 0 zs).1.toNat =
      if zs then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  simp only [Spec.finite, ite_true]
  exact toNat_encode_zero zs

theorem isZero_iff_toReal_eq_zero {a : Bits (x86 F)} (ha : a.isFinite = true) :
    a.isZero = true ↔ F.toReal a.toNat = 0 := by
  obtain ⟨h₁, h₂⟩ := toNat_of_isFinite ha
  rw [isZero_iff_of_isFinite ha]
  have hI := Format.infEnc_lt (F := F)
  have hA : F.toReal a.toNat = (if a.sign then -1 else 1) *
      F.absValue (a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac) := by
    rw [h₁]
    cases a.sign
    · simp [Format.toReal_of_lt_infEnc h₂]
    · simp [Format.toReal_two_pow_add (h₂.trans hI), Format.toReal_of_lt_infEnc h₂]
  rw [hA]
  generalize a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac = N at h₂ ⊢
  constructor
  · rintro rfl; simp
  · intro h
    have h' : F.absValue N = 0 := by split_ifs at h <;> linarith
    by_contra hN
    have := (Format.absValue_lt_absValue_iff (F := F) (m := 0) (n := N) (by lia)
      (by lia)).2 (by lia)
    simp only [Format.absValue_zero] at this
    linarith

/-- A finite zero is `+0` or `-0` according to its sign bit. -/
theorem toNat_of_isZero {a : Bits (x86 F)} (ha : a.isFinite = true) (hz : a.isZero = true) :
    a.toNat = if a.sign then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  obtain ⟨h₁, -⟩ := toNat_of_isFinite ha
  rw [h₁, (isZero_iff_of_isFinite ha).1 hz, add_zero]

theorem toNat_eq_negZero_iff {a : Bits (x86 F)} (ha : a.isFinite = true) :
    a.toNat = 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) ↔
      a.isZero = true ∧ a.sign = true := by
  obtain ⟨h₁, h₂⟩ := toNat_of_isFinite ha
  have hI := Format.infEnc_lt (F := F)
  rw [isZero_iff_of_isFinite ha, h₁]
  cases a.sign
  · simp only [Bool.false_eq_true, ite_false, zero_add, and_false, iff_false]
    lia
  · simp

theorem toNat_eq_zero_iff {a : Bits (x86 F)} (ha : a.isFinite = true) :
    a.toNat = 0 ↔ a.isZero = true ∧ a.sign = false := by
  obtain ⟨h₁, h₂⟩ := toNat_of_isFinite ha
  rw [isZero_iff_of_isFinite ha, h₁]
  cases a.sign <;> simp

theorem sign_eq_false_of_pos {a : Bits (x86 F)} (ha : a.isFinite = true)
    (h : 0 < F.toReal a.toNat) : a.sign = false := by
  obtain ⟨h₁, h₂⟩ := toNat_of_isFinite ha
  cases hs : a.sign
  · rfl
  · simp only [h₁, hs, ↓reduceIte] at h
    rw [Format.toReal_two_pow_add (h₂.trans Format.infEnc_lt),
      Format.toReal_of_lt_infEnc h₂] at h
    have := Format.absValue_nonneg (F := F) (a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac)
    linarith

theorem sign_eq_true_of_neg {a : Bits (x86 F)} (ha : a.isFinite = true)
    (h : F.toReal a.toNat < 0) : a.sign = true := by
  obtain ⟨h₁, h₂⟩ := toNat_of_isFinite ha
  cases hs : a.sign
  · rw [h₁, hs] at h
    simp only [Bool.false_eq_true, ite_false, zero_add, Format.toReal_of_lt_infEnc h₂] at h
    have := Format.absValue_nonneg (F := F) (a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac)
    linarith
  · rfl

theorem isZero_eq_false {a : Bits (x86 F)} (ha : a.isFinite = true)
    (h : F.toReal a.toNat ≠ 0) : a.isZero = false := by
  cases hz : a.isZero
  · rfl
  · exact absurd ((isZero_iff_toReal_eq_zero ha).1 hz) h

/-! ### Arithmetic -/

theorem rat_add_cast {a b : Bits (x86 F)} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    ((((decode a).rat + (decode b).rat : ℚ)) : ℝ) = F.toReal a.toNat + F.toReal b.toNat := by
  rw [Rat.cast_add, rat_decode ha, rat_decode hb]

/-- Addition is the rounding of the exact sum, when that is not zero. -/
theorem toNat_add (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a b : Bits (x86 F)}
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : F.toReal a.toNat + F.toReal b.toNat ≠ 0) :
    (Spec.add (x86 F) .nearestEven a b).1.toNat =
      Real.toNearest F (F.toReal a.toNat + F.toReal b.toNat) := by
  rw [Spec.add_finite ha hb, toNat_finite hM _ (by rwa [rat_add_cast ha hb]), rat_add_cast ha hb]

/-- An exact zero sum is `-0` if both operands are `-0`, and `+0` otherwise. -/
theorem toNat_add_of_eq_zero {a b : Bits (x86 F)} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h : F.toReal a.toNat + F.toReal b.toNat = 0) :
    (Spec.add (x86 F) .nearestEven a b).1.toNat =
      if a.toNat = 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) ∧
        b.toNat = 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit)
      then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  have hq : (decode a).rat + (decode b).rat = 0 := by
    have := rat_add_cast ha hb
    rw [h] at this
    exact_mod_cast this
  rw [Spec.add_finite ha hb, hq, toNat_finite_zero]
  simp only [toNat_eq_negZero_iff ha, toNat_eq_negZero_iff hb]
  simp only [Spec.sumZeroSign, Ref.decode_sign]
  change (if (if a.isZero && b.isZero && a.sign == b.sign then a.sign else _) = true then _
    else _) = _
  cases a.isZero <;> cases b.isZero <;> cases a.sign <;> cases b.sign <;> simp

/-- Subtraction is the rounding of the exact difference, when that is not zero. -/
theorem toNat_sub (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a b : Bits (x86 F)}
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : F.toReal a.toNat - F.toReal b.toNat ≠ 0) :
    (Spec.sub (x86 F) .nearestEven a b).1.toNat =
      Real.toNearest F (F.toReal a.toNat - F.toReal b.toNat) := by
  have e : ((((decode a).rat - (decode b).rat : ℚ)) : ℝ) = F.toReal a.toNat - F.toReal b.toNat :=
    by rw [Rat.cast_sub, rat_decode ha, rat_decode hb]
  rw [Spec.sub_finite ha hb, toNat_finite hM _ (by rwa [e]), e]

/-- An exact zero difference is `-0` if `a` is `-0` and `b` is `+0`, and `+0` otherwise. -/
theorem toNat_sub_of_eq_zero {a b : Bits (x86 F)} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h : F.toReal a.toNat - F.toReal b.toNat = 0) :
    (Spec.sub (x86 F) .nearestEven a b).1.toNat =
      if a.toNat = 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) ∧ b.toNat = 0
      then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  have hq : (decode a).rat - (decode b).rat = 0 := by
    have : ((((decode a).rat - (decode b).rat : ℚ)) : ℝ) = 0 := by
      rw [Rat.cast_sub, rat_decode ha, rat_decode hb, h]
    exact_mod_cast this
  rw [Spec.sub_finite ha hb, hq, toNat_finite_zero]
  simp only [toNat_eq_negZero_iff ha, toNat_eq_zero_iff hb]
  have hd := decode_of_isFinite hb
  have hz : (decode (Spec.neg (x86 F) b)).isZero = b.isZero := by
    rw [Spec.decode_neg, hd, Bits.isZero, hd]; rfl
  have hs : (decode (Spec.neg (x86 F) b)).sign = !b.sign := by
    rw [Spec.decode_neg, hd]; rfl
  simp only [Spec.sumZeroSign, Ref.decode_sign, hz, hs]
  change (if (if a.isZero && b.isZero && a.sign == !b.sign then a.sign else _) = true then _
    else _) = _
  cases a.isZero <;> cases b.isZero <;> cases a.sign <;> cases b.sign <;> simp

/-- Multiplication is the rounding of the exact product, when that is not zero. -/
theorem toNat_mul (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a b : Bits (x86 F)}
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : F.toReal a.toNat * F.toReal b.toNat ≠ 0) :
    (Spec.mul (x86 F) .nearestEven a b).1.toNat =
      Real.toNearest F (F.toReal a.toNat * F.toReal b.toNat) := by
  have e : ((((decode a).rat * (decode b).rat : ℚ)) : ℝ) = F.toReal a.toNat * F.toReal b.toNat :=
    by rw [Rat.cast_mul, rat_decode ha, rat_decode hb]
  rw [Spec.mul_finite ha hb, toNat_finite hM _ (by rwa [e]), e]

/-- An exact zero product is the zero with the exclusive or of the operands' signs. -/
theorem toNat_mul_of_eq_zero {a b : Bits (x86 F)} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (h : F.toReal a.toNat * F.toReal b.toNat = 0) :
    (Spec.mul (x86 F) .nearestEven a b).1.toNat =
      if a.sign != b.sign then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  have hq : (decode a).rat * (decode b).rat = 0 := by
    have : ((((decode a).rat * (decode b).rat : ℚ)) : ℝ) = 0 := by
      rw [Rat.cast_mul, rat_decode ha, rat_decode hb, h]
    exact_mod_cast this
  rw [Spec.mul_finite ha hb, hq, toNat_finite_zero]

/-- Division by a nonzero number is the rounding of the exact quotient, when that is not zero. -/
theorem toNat_div (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a b : Bits (x86 F)}
    (ha : a.isFinite = true) (hb : b.isFinite = true) (hb0 : F.toReal b.toNat ≠ 0)
    (h : F.toReal a.toNat ≠ 0) :
    (Spec.div (x86 F) .nearestEven a b).1.toNat =
      Real.toNearest F (F.toReal a.toNat / F.toReal b.toNat) := by
  have e : ((((decode a).rat / (decode b).rat : ℚ)) : ℝ) = F.toReal a.toNat / F.toReal b.toNat :=
    by rw [Rat.cast_div, rat_decode ha, rat_decode hb]
  have hbz := isZero_eq_false hb hb0
  rw [Spec.div_finite ha hb hbz, toNat_finite hM _ (by rw [e]; exact div_ne_zero h hb0), e]

/-- Zero divided by a nonzero number is the zero with the exclusive or of the signs. -/
theorem toNat_div_of_eq_zero {a b : Bits (x86 F)} (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hb0 : F.toReal b.toNat ≠ 0) (h : F.toReal a.toNat = 0) :
    (Spec.div (x86 F) .nearestEven a b).1.toNat =
      if a.sign != b.sign then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0 := by
  have hbz := isZero_eq_false hb hb0
  have hq : (decode a).rat / (decode b).rat = 0 := by
    have : ((((decode a).rat / (decode b).rat : ℚ)) : ℝ) = 0 := by
      rw [Rat.cast_div, rat_decode ha, rat_decode hb, h, zero_div]
    exact_mod_cast this
  rw [Spec.div_finite ha hb hbz, hq, toNat_finite_zero]

/-- A nonzero number divided by zero is the infinity with the exclusive or of the signs. -/
theorem toNat_div_zero {a b : Bits (x86 F)} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hb0 : F.toReal b.toNat = 0) (h : F.toReal a.toNat ≠ 0) :
    (Spec.div (x86 F) .nearestEven a b).1.toNat =
      (if a.sign != b.sign then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0) +
        F.infEnc := by
  have haz := isZero_eq_false ha h
  rw [Spec.div_by_zero ha haz ((isZero_iff_toReal_eq_zero hb).2 hb0)]
  exact toNat_encode_inf _

/-- Zero divided by zero is a NaN. -/
theorem isNaN_div_zero {a b : Bits (x86 F)} (hM : 2 ≤ F.mantissaBitsWithoutImplicit)
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (ha0 : F.toReal a.toNat = 0) (hb0 : F.toReal b.toNat = 0) :
    (Spec.div (x86 F) .nearestEven a b).1.isNaN = true := by
  rw [Spec.div_zero_zero ((isZero_iff_toReal_eq_zero ha).2 ha0)
    ((isZero_iff_toReal_eq_zero hb).2 hb0)]
  exact NaN.default_isNaN (x86_wf F hM)

/-- The square root of a positive number is the rounding of its real square root. -/
theorem toNat_sqrt (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a : Bits (x86 F)}
    (ha : a.isFinite = true) (h : 0 < F.toReal a.toNat) :
    (Spec.sqrt (x86 F) .nearestEven a).1.toNat =
      Real.toNearest F (Real.sqrt (F.toReal a.toNat)) := by
  have hz := isZero_eq_false ha h.ne'
  have hs := sign_eq_false_of_pos ha h
  rw [Spec.sqrt_pos_finite ha hz hs]
  exact toNat_sqrtPos hM ha hs hz

/-- The square root of a zero is that zero. -/
theorem sqrt_of_toReal_eq_zero {a : Bits (x86 F)} (ha : a.isFinite = true)
    (h : F.toReal a.toNat = 0) : (Spec.sqrt (x86 F) .nearestEven a).1 = a := by
  rw [Spec.sqrt_zero ((isZero_iff_toReal_eq_zero ha).2 h)]

/-- The square root of a negative number is a NaN. -/
theorem isNaN_sqrt_of_neg (hM : 2 ≤ F.mantissaBitsWithoutImplicit) {a : Bits (x86 F)}
    (ha : a.isFinite = true) (h : F.toReal a.toNat < 0) :
    (Spec.sqrt (x86 F) .nearestEven a).1.isNaN = true := by
  have hz := isZero_eq_false ha h.ne
  have hs := sign_eq_true_of_neg ha h
  rw [Spec.sqrt_neg_finite ha hz hs]
  exact NaN.default_isNaN (x86_wf F hM)

/-! ### Conversions -/

/-- Conversion from an integer is the rounding of the integer. -/
theorem toNat_ofInt (hM : 2 ≤ F.mantissaBitsWithoutImplicit) (n : ℤ) :
    (Spec.ofInt (x86 F) .nearestEven n).1.toNat = Real.toNearest F n := by
  change (Spec.finite (x86 F) .nearestEven (n : ℚ) false).1.toNat = _
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero]
    rw [toNat_finite_zero, Real.toNearest_zero]
    rfl
  · rw [toNat_finite hM _ (by exact_mod_cast hn)]
    simp

/-- Truncation toward zero of the real value of a finite encoding. -/
theorem truncate_eq {a : Bits (x86 F)} (ha : a.isFinite = true) :
    Spec.truncate (x86 F) (decode a) =
      if F.toReal a.toNat < 0 then ⌈F.toReal a.toNat⌉ else ⌊F.toReal a.toNat⌋ := by
  rw [← rat_decode ha]
  by_cases h : (decode a).rat < 0
  · rw [Spec.truncate_of_nonpos h.le, ite_eq_left (by exact_mod_cast h), Rat.ceil_cast]
    rw [show (-(decode a).rat).floor = ⌊-(decode a).rat⌋ from rfl, Int.floor_neg, neg_neg]
  · rw [Spec.truncate_of_nonneg (not_lt.1 h), ite_eq_right (by exact_mod_cast h), Rat.floor_cast]
    rfl

theorem toInt?_eq {a : Bits (x86 F)} (ha : a.isFinite = true) (lo hi : ℤ) :
    Spec.toInt? (x86 F) lo hi a =
      let t := if F.toReal a.toNat < 0 then ⌈F.toReal a.toNat⌉ else ⌊F.toReal a.toNat⌋
      if lo ≤ t ∧ t ≤ hi then some t else none := by
  rw [← truncate_eq ha]
  unfold Spec.toInt?
  rw [decode_of_isFinite ha]

/-- In range, conversion to an integer truncates toward zero. For a range `lo ≤ 0 ≤ hi`, the
condition is on the real value: `lo - 1 < x < hi + 1`. -/
theorem toInt?_eq_some {a : Bits (x86 F)} (ha : a.isFinite = true) {lo hi : ℤ} (hlo : lo ≤ 0)
    (hhi : 0 ≤ hi) (h₁ : (lo : ℝ) - 1 < F.toReal a.toNat) (h₂ : F.toReal a.toNat < hi + 1) :
    Spec.toInt? (x86 F) lo hi a =
      some (if F.toReal a.toNat < 0 then ⌈F.toReal a.toNat⌉ else ⌊F.toReal a.toNat⌋) := by
  rw [toInt?_eq ha]
  simp only
  rw [ite_eq_left]
  split_ifs with h
  · have h₃ := Int.le_ceil (F.toReal a.toNat)
    have h₄ : ⌈F.toReal a.toNat⌉ ≤ 0 := Int.ceil_le.2 (by simpa using h.le)
    have : (lo : ℝ) - 1 < ⌈F.toReal a.toNat⌉ := by linarith
    have : lo - 1 < ⌈F.toReal a.toNat⌉ := by exact_mod_cast this
    lia
  · have h₃ := Int.floor_le (F.toReal a.toNat)
    have h₄ : 0 ≤ ⌊F.toReal a.toNat⌋ := Int.floor_nonneg.2 (not_lt.1 h)
    have : (⌊F.toReal a.toNat⌋ : ℝ) < hi + 1 := by linarith
    have : ⌊F.toReal a.toNat⌋ < hi + 1 := by exact_mod_cast this
    lia

/-- Out of a range `lo ≤ 0 ≤ hi`, conversion to an integer fails. -/
theorem toInt?_eq_none {a : Bits (x86 F)} (ha : a.isFinite = true) {lo hi : ℤ} (hlo : lo ≤ 0)
    (hhi : 0 ≤ hi) (h : F.toReal a.toNat ≤ (lo : ℝ) - 1 ∨ (hi : ℝ) + 1 ≤ F.toReal a.toNat) :
    Spec.toInt? (x86 F) lo hi a = none := by
  rw [toInt?_eq ha]
  simp only
  rw [ite_eq_right]
  have hlo' : (lo : ℝ) ≤ 0 := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  rintro ⟨h₁, h₂⟩
  rcases h with h | h
  · rw [ite_eq_left (by linarith)] at h₁
    have : ⌈F.toReal a.toNat⌉ ≤ lo - 1 := Int.ceil_le.2 (by push_cast; exact h)
    lia
  · rw [ite_eq_right (by linarith)] at h₂
    have : hi + 1 ≤ ⌊F.toReal a.toNat⌋ := Int.le_floor.2 (by push_cast; exact h)
    lia

end MathlibFloat.AsmExtern
