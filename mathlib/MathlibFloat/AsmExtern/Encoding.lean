/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat
public import AsmExtern.FloatBridge
public import IEEEFloat.Theory.Characterisation

/-!
# `X86Float` values as encodings with a real value

For a core format `F`, a finite `X86Float.Value (x86 F)` with biased exponent `be` and fraction
`m` is the encoding `be * 2 ^ t + m` (with the sign bit set if it is negative), and its rational
value is the real value `Float.Model.Format.toReal` of that encoding. The representable rationals
of `X86Float` are thus the values `Float.Model.Format.absValue` of the finite encodings, up to
sign.
-/

@[expose] public section

open X86Float IEEEFloat Float.Model AsmExtern.FloatBridge

namespace MathlibFloat.AsmExtern

variable (F : Float.Model.Format)

theorem x86_wf (hM : 2 ≤ F.mantissaBitsWithoutImplicit) : (x86 F).WF :=
  ⟨F.he, by simp only [x86]; lia⟩

/-- Core's `Rat.abs` is the absolute value. -/
theorem rat_abs_eq (q : ℚ) : q.abs = |q| := by
  unfold Rat.abs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.1 h)).symm

theorem cast_rat_abs (q : ℚ) : ((q.abs : ℚ) : ℝ) = |(q : ℝ)| := by
  rw [rat_abs_eq, Rat.cast_abs]

variable {F}

/-- The rational value of a finite `X86Float` value is the real value of its encoding. -/
theorem rat_finite (s : Bool) {be m : ℕ} (hbe : be < 2 ^ F.exponentBits)
    (hm : m < 2 ^ F.mantissaBitsWithoutImplicit) :
    (((Value.finite s be m : Value (x86 F)).rat : ℚ) : ℝ) =
      (if s then -1 else 1) * F.absValue (be * 2 ^ F.mantissaBitsWithoutImplicit + m) := by
  simp only [Value.rat, Value.toRat?, Option.getD_some, Value.sig, Value.qexp,
    Format.absValue, Format.biasedExp_mul_add hbe hm, Format.trailingSig_mul_add _ hm,
    x86_fracBits, x86_bias]
  have hs : ((Value.signRat s : ℚ) : ℝ) = if s then -1 else 1 := by
    cases s <;> simp [Value.signRat]
  by_cases h : be = 0
  · subst h
    simp only [ite_true, Rat.cast_mul, hs, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
    norm_num
  · have hmax : ((max be 1 : ℕ) : ℤ) = be := by lia
    simp only [h, ite_false, Rat.cast_mul, hs, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat,
      hmax]
    push_cast
    ring

/-- The number an encoding assembled from its fields is. -/
theorem toNat_ofFields (s : Bool) {be m : ℕ} (hbe : be < 2 ^ F.exponentBits)
    (hm : m < 2 ^ F.mantissaBitsWithoutImplicit) :
    (Bits.ofFields s be m : Bits (x86 F)).toNat =
      (if s then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0) +
        (be * 2 ^ F.mantissaBitsWithoutImplicit + m) := by
  have h := Format.mul_add_lt (F := F) hbe hm
  simp only [Bits.ofFields, BitVec.toNat_ofNat, x86_fracBits, x86_e, IEEEFloat.Format.width]
  rw [Nat.mod_eq_of_lt] <;> [ring; skip]
  rw [show 1 + F.exponentBits + F.mantissaBitsWithoutImplicit =
    (F.exponentBits + F.mantissaBitsWithoutImplicit) + 1 by ring, pow_succ]
  split_ifs <;> lia

theorem lt_infEnc_of_lt {be m : ℕ} (hbe : be < 2 ^ F.exponentBits - 1)
    (hm : m < 2 ^ F.mantissaBitsWithoutImplicit) :
    be * 2 ^ F.mantissaBitsWithoutImplicit + m < F.infEnc := by
  unfold Format.infEnc
  calc be * 2 ^ F.mantissaBitsWithoutImplicit + m
      < (be + 1) * 2 ^ F.mantissaBitsWithoutImplicit := by rw [add_mul, one_mul]; lia
    _ ≤ _ := Nat.mul_le_mul_right _ (by lia)

theorem toNat_encode_inf (s : Bool) :
    (encode (Value.inf s : Value (x86 F))).toNat =
      (if s then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0) + F.infEnc := by
  have := Nat.one_le_two_pow (n := F.exponentBits)
  rw [encode_eq_encodeFields, encodeFields,
    toNat_ofFields s (by simp only [IEEEFloat.Format.maxBExp, x86_e]; lia)
    (Nat.two_pow_pos _), add_zero]
  rfl

/-- The real value of the encoding of a finite value is its rational value. -/
theorem toReal_encode_finite {s : Bool} {be m : ℕ}
    (hv : (Value.finite s be m : Value (x86 F)).Valid) :
    F.toReal (encode (Value.finite s be m : Value (x86 F))).toNat =
      ((Value.finite s be m : Value (x86 F)).rat : ℝ) := by
  obtain ⟨hbe, hm⟩ := hv
  simp only [IEEEFloat.Format.maxBExp, x86_e, x86_fracBits] at hbe hm
  have hbe' : be < 2 ^ F.exponentBits := by lia
  have hn := lt_infEnc_of_lt (F := F) hbe hm
  rw [encode_eq_encodeFields, encodeFields, toNat_ofFields s hbe' hm, rat_finite s hbe' hm]
  cases s
  · simp [Format.toReal_of_lt_infEnc hn]
  · simp [Format.toReal_two_pow_add (hn.trans Format.infEnc_lt), Format.toReal_of_lt_infEnc hn]

theorem isFinite_toNat_iff (a : Bits (x86 F)) : F.IsFinite a.toNat ↔ a.isFinite = true := by
  simp only [Format.IsFinite, Format.biasedExp, Bits.isFinite, decode_eq_decodeFields, decodeFields]
  have : a.bexp = a.toNat / 2 ^ F.mantissaBitsWithoutImplicit % 2 ^ F.exponentBits := by
    simp [Bits.bexp, x86_fracBits, x86_e]
  rw [this]
  split_ifs with h₁ h₂ <;> simp_all [Value.isFinite, IEEEFloat.Format.maxBExp, x86_e]

/-- The rational value of a finite encoding is its real value. -/
theorem rat_decode {a : Bits (x86 F)} (ha : a.isFinite = true) :
    (((decode a).rat : ℚ) : ℝ) = F.toReal a.toNat := by
  have hv := decode_valid a
  unfold Bits.isFinite at ha
  conv_rhs => rw [← encode_decode a]
  generalize decode a = v at hv ha ⊢
  cases v with
  | finite s be m => exact (toReal_encode_finite hv).symm
  | inf => simp [Value.isFinite] at ha
  | nan => simp [Value.isFinite] at ha

/-- The finite value with the fields of a finite nonnegative encoding. -/
def valueOf (s : Bool) (k : ℕ) : Value (x86 F) :=
  .finite s (F.biasedExp k) (F.trailingSig k)

theorem valid_valueOf (s : Bool) {k : ℕ} (hk : k < F.infEnc) :
    (valueOf s k : Value (x86 F)).Valid := by
  have h₁ := (Format.isFinite_iff_lt_infEnc (F := F) (hk.trans Format.infEnc_lt)).2 hk
  have h₂ := Format.biasedExp_lt (F := F) k
  refine ⟨?_, ?_⟩
  · simp only [IEEEFloat.Format.maxBExp, x86_e]
    exact lt_of_le_of_ne (by lia) h₁
  · rw [x86_fracBits]; exact Format.trailingSig_lt k

theorem rat_valueOf (s : Bool) {k : ℕ} (hk : k < F.infEnc) :
    (((valueOf s k : Value (x86 F)).rat : ℚ) : ℝ) = (if s then -1 else 1) * F.absValue k := by
  rw [valueOf, rat_finite s (Format.biasedExp_lt k) (Format.trailingSig_lt k),
    Format.biasedExp_mul_add_trailingSig (hk.trans Format.infEnc_lt)]

theorem representable_valueOf (s : Bool) {k : ℕ} (hk : k < F.infEnc) :
    Representable (x86 F) (valueOf s k : Value (x86 F)).rat :=
  ⟨_, valid_valueOf s hk, rfl⟩

theorem decode_of_isFinite {a : Bits (x86 F)} (ha : a.isFinite = true) :
    decode a = .finite a.sign a.bexp a.frac := by
  rw [decode_eq_decodeFields]; unfold decodeFields
  rw [ite_eq_right ((Bits.isFinite_iff a).1 ha)]

/-- A finite bit pattern is its sign bit and the encoding `bexp * 2 ^ t + frac` of its
magnitude, which is finite. -/
theorem toNat_of_isFinite {a : Bits (x86 F)} (ha : a.isFinite = true) :
    a.toNat = (if a.sign then 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) else 0) +
        (a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac) ∧
      a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac < F.infEnc := by
  have hv := decode_valid a
  rw [decode_of_isFinite ha] at hv
  obtain ⟨hbe, hm⟩ := hv
  simp only [IEEEFloat.Format.maxBExp, x86_e, x86_fracBits] at hbe hm
  refine ⟨?_, lt_infEnc_of_lt hbe hm⟩
  conv_lhs => rw [← encode_decode a, decode_of_isFinite ha, encode_eq_encodeFields, encodeFields]
  exact toNat_ofFields _ (by lia) hm

theorem isZero_iff_of_isFinite {a : Bits (x86 F)} (ha : a.isFinite = true) :
    a.isZero = true ↔ a.bexp * 2 ^ F.mantissaBitsWithoutImplicit + a.frac = 0 := by
  simp only [Bits.isZero, decode_of_isFinite ha, Value.isZero, Value.cls]
  have := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  constructor
  · intro h
    split_ifs at h with h₁ h₂ <;> simp_all
  · intro h
    have h₁ : a.bexp = 0 := by
      rcases Nat.eq_zero_or_pos a.bexp with h' | h'
      · exact h'
      · nlinarith
    have h₂ : a.frac = 0 := by lia
    simp [h₁, h₂]

end MathlibFloat.AsmExtern
