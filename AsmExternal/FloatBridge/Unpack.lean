/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Round

@[expose] public section

/-!
# Core and `X86Float` encodings

`toX`/`ofX` move bit patterns between `BitVec F.numBits` and `Bits (x86 F)`; `ofValue` maps a
decoded `X86Float.Value` to core's `UnpackedFloat`. `unpack_eq_ofValue` says core's `unpack` is
`ofValue ∘ decode`, and `pack_eq_pack_unpack_ofX'` is the criterion every operation uses: two
results give the same core float when their bits agree, or when both are NaNs.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

/-- The core sign of an `X86Float` sign bit. -/
def signOf : Bool → Sign
  | true => .negative
  | false => .positive

@[simp] theorem signBool_signOf (b : Bool) : signBool (signOf b) = b := by cases b <;> rfl
@[simp] theorem signOf_signBool (s : Sign) : signOf (signBool s) = s := by cases s <;> rfl

variable (F : Float.Model.Format)

theorem x86_width : (x86 F).width = F.numBits := by
  simp only [X86Float.Format.width, x86_fracBits, x86_e, Float.Model.Format.numBits]

/-- A core bit pattern as an `X86Float` one. -/
def toX (b : BitVec F.numBits) : Bits (x86 F) := BitVec.ofNat _ b.toNat

/-- An `X86Float` bit pattern as a core one. -/
def ofX (b : Bits (x86 F)) : BitVec F.numBits := BitVec.ofNat _ b.toNat

theorem toNat_toX (b : BitVec F.numBits) : (toX F b).toNat = b.toNat := by
  simp only [toX, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by rw [x86_width]; exact b.isLt)

theorem toNat_ofX (b : Bits (x86 F)) : (ofX F b).toNat = b.toNat := by
  simp only [ofX, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by rw [← x86_width]; exact b.isLt)

theorem ofX_toX (b : BitVec F.numBits) : ofX F (toX F b) = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ofX, toNat_toX]

theorem toX_ofX (b : Bits (x86 F)) : toX F (ofX F b) = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_toX, toNat_ofX]

/-- The core unpacked float of a decoded `X86Float` value. -/
def ofValue : Value (x86 F) → UnpackedFloat
  | .nan _ _ => .notANumber
  | .inf s => .infinity (signOf s)
  | v@(.finite s _ _) => if h : v.sig = 0 then .zero (signOf s)
      else .finite (signOf s) v.sig v.qexp (Nat.pos_of_ne_zero h)

theorem toNat_unpackMantissa (b : BitVec F.numBits) :
    (unpackMantissa b).toNat = b.toNat % 2 ^ F.mantissaBitsWithoutImplicit := by
  simp [unpackMantissa]

theorem toNat_unpackExponent (b : BitVec F.numBits) :
    (unpackExponent b).toNat = b.toNat / 2 ^ F.mantissaBitsWithoutImplicit % 2 ^ F.exponentBits := by
  simp [unpackExponent, Nat.shiftRight_eq_div_pow]

theorem toNat_unpackSign (b : BitVec F.numBits) :
    (unpackSign b).toNat =
      b.toNat / 2 ^ (F.mantissaBitsWithoutImplicit + F.exponentBits) % 2 := by
  simp [unpackSign, Nat.shiftRight_eq_div_pow]

theorem sign_toX (b : BitVec F.numBits) :
    Bits.sign (toX F b) = (b.toNat / 2 ^ (F.mantissaBitsWithoutImplicit + F.exponentBits) % 2 == 1) := by
  simp only [Bits.sign, toNat_toX, x86_e, x86_fracBits, Nat.add_comm F.exponentBits]

theorem bexp_toX (b : BitVec F.numBits) :
    Bits.bexp (toX F b) = b.toNat / 2 ^ F.mantissaBitsWithoutImplicit % 2 ^ F.exponentBits := by
  simp only [Bits.bexp, toNat_toX, x86_e, x86_fracBits]

theorem frac_toX (b : BitVec F.numBits) :
    Bits.frac (toX F b) = b.toNat % 2 ^ F.mantissaBitsWithoutImplicit := by
  simp only [Bits.frac, toNat_toX, x86_fracBits]

theorem signOf_unpackSign (b : BitVec F.numBits) :
    Sign.ofBitVec (unpackSign b) = signOf (Bits.sign (toX F b)) := by
  have h := toNat_unpackSign F b
  rw [sign_toX]
  simp only [Sign.ofBitVec]
  have h2 : b.toNat / 2 ^ (F.mantissaBitsWithoutImplicit + F.exponentBits) % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  by_cases h0 : unpackSign b = 0#1
  · rw [ite_eq_left h0]
    rw [h0] at h; simp at h
    rw [← h]; rfl
  · rw [ite_eq_right h0]
    have : (unpackSign b).toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by simpa using h'))
    have h1 : b.toNat / 2 ^ (F.mantissaBitsWithoutImplicit + F.exponentBits) % 2 = 1 := by omega
    rw [h1]; rfl

theorem unpackExponent_eq_neg_one_iff (b : BitVec F.numBits) :
    unpackExponent b = -1#_ ↔ Bits.bexp (toX F b) = (x86 F).maxBExp := by
  rw [← BitVec.toNat_inj, toNat_unpackExponent, bexp_toX, BitVec.toNat_neg]
  simp only [X86Float.Format.maxBExp, x86_e, BitVec.toNat_ofNat]
  have := Nat.two_pow_pos F.exponentBits
  have := one_le_two_pow_exponentBits_sub_one F
  have := two_pow_exponentBits F
  rw [Nat.mod_eq_of_lt (show 1 < 2 ^ F.exponentBits by omega),
    Nat.mod_eq_of_lt (show 2 ^ F.exponentBits - 1 < 2 ^ F.exponentBits by omega)]

theorem unpackMantissa_eq_zero_iff (b : BitVec F.numBits) :
    unpackMantissa b = 0#_ ↔ Bits.frac (toX F b) = 0 := by
  rw [← BitVec.toNat_inj, toNat_unpackMantissa, frac_toX]; simp

/-- **Core's `unpack` is `X86Float`'s `decode`.** -/
theorem unpack_eq_ofValue (b : BitVec F.numBits) :
    unpack F b = ofValue F (decode (toX F b)) := by
  have hE1 := unpackExponent_eq_neg_one_iff F b
  have hE0 : unpackExponent b = 0#_ ↔ Bits.bexp (toX F b) = 0 := by
    rw [← BitVec.toNat_inj, toNat_unpackExponent, bexp_toX]; simp
  have hM0 := unpackMantissa_eq_zero_iff F b
  have hS := signOf_unpackSign F b
  have hEn : (unpackExponent b).toNat = Bits.bexp (toX F b) := by
    rw [toNat_unpackExponent, bexp_toX]
  have hMn : (unpackMantissa b).toNat = Bits.frac (toX F b) := by
    rw [toNat_unpackMantissa, frac_toX]
  have hmax : (x86 F).maxBExp ≠ 0 := by
    have := one_le_two_pow_exponentBits_sub_one F
    have := two_pow_exponentBits F
    simp only [X86Float.Format.maxBExp, x86_e]; omega
  simp only [UnpackedFloat.unpack, decode]
  by_cases h1 : unpackExponent b = -1#_
  · rw [ite_eq_left h1, ite_eq_left (hE1.1 h1)]
    by_cases h2 : unpackMantissa b = 0#_
    · rw [ite_eq_left h2, ite_eq_left (hM0.1 h2), hS]; rfl
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hM0.2 h))]; rfl
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hE1.2 h))]
    simp only [ofValue, Value.sig, Value.qexp, x86_bias, x86_fracBits]
    by_cases h2 : unpackExponent b = 0#_
    · have h2' := hE0.1 h2
      rw [ite_eq_left h2]
      simp only [h2', ↓reduceIte]
      by_cases h3 : unpackMantissa b = 0#_
      · have h3' := hM0.1 h3
        simp only [h3, h3', ↓reduceDIte, hS]
      · have h3' : Bits.frac (toX F b) ≠ 0 := fun h => h3 (hM0.2 h)
        simp only [h3, h3', ↓reduceDIte, hS, hMn, hEn, h2']
        congr 1
        simp
        omega
    · have h2' : Bits.bexp (toX F b) ≠ 0 := fun h => h2 (hE0.2 h)
      rw [ite_eq_right h2]
      simp only [h2', ↓reduceIte, hS]
      have hn : (1#1 ++ unpackMantissa b).toNat =
          2 ^ F.mantissaBitsWithoutImplicit + Bits.frac (toX F b) := by
        rw [BitVec.toNat_append_eq_mul_add, ← hMn]; simp
      have hne : 2 ^ F.mantissaBitsWithoutImplicit + Bits.frac (toX F b) ≠ 0 := by
        have := Nat.two_pow_pos F.mantissaBitsWithoutImplicit; omega
      simp only [hne, ↓reduceDIte, hn, hEn]
      congr 1
      omega


/-- Packing a valid value that is not a NaN gives its encoding. -/
theorem pack_ofValue (v : Value (x86 F)) (hv : v.Valid) (hn : v.isNaN = false) :
    (pack F (ofValue F v)).toNat = (encode v).toNat := by
  have hB := one_le_two_pow_exponentBits_sub_one F
  have hE := two_pow_exponentBits F
  have hP := Nat.two_pow_pos F.mantissaBitsWithoutImplicit
  have hbias : (F.exponentBias : Int) = ((2 ^ (F.exponentBits - 1) : Nat) : Int) - 1 := by
    simp only [Float.Model.Format.exponentBias]; omega
  cases v with
  | nan _ _ => simp [Value.isNaN] at hn
  | inf s =>
    simp only [ofValue, UnpackedFloat.pack]
    rw [toNat_packedInfinity, toNat_encode_inf, signBool_signOf]
  | finite s be m =>
    simp only [Value.Valid, X86Float.Format.maxBExp, x86_e, x86_fracBits] at hv
    simp only [ofValue, Value.sig, Value.qexp, x86_bias, x86_fracBits]
    rw [toNat_encode_finite F s (by omega) hv.2]
    by_cases hbe : be = 0
    · subst hbe
      simp only [↓reduceIte]
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceDIte, UnpackedFloat.pack]
        rw [toNat_packedZero, signBool_signOf]; simp
      · simp only [hm, ↓reduceDIte]
        rw [toNat_pack_finite, signBool_signOf]
        have h1 : ¬ 2 ^ F.exponentBits ≤ ((((max 0 1 : Nat) : Int) - F.exponentBias -
            F.mantissaBitsWithoutImplicit) + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat
              + 1 := by omega
        have hlog : m.log2 < F.mantissaBitsWithoutImplicit := (Nat.log2_lt hm).2 hv.2
        have h2 : ¬ m.log2 + 1 = F.mantissaBits := by
          simp only [Float.Model.Format.mantissaBits]; omega
        rw [ite_eq_right h1, ite_eq_right h2, Nat.mod_eq_of_lt hv.2]; simp
    · have hne : 2 ^ F.mantissaBitsWithoutImplicit + m ≠ 0 := by omega
      simp only [hbe, ↓reduceIte, hne, ↓reduceDIte]
      rw [toNat_pack_finite, signBool_signOf]
      have h1 : ¬ 2 ^ F.exponentBits ≤ ((((max be 1 : Nat) : Int) - F.exponentBias -
          F.mantissaBitsWithoutImplicit) + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat
            + 1 := by omega
      have hlog : (2 ^ F.mantissaBitsWithoutImplicit + m).log2 = F.mantissaBitsWithoutImplicit := by
        rw [Nat.log2_eq_iff hne, Nat.pow_succ]; omega
      have h2 : (2 ^ F.mantissaBitsWithoutImplicit + m).log2 + 1 = F.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits]; omega
      have e1 : ((((max be 1 : Nat) : Int) - F.exponentBias -
          F.mantissaBitsWithoutImplicit) + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat = be := by
        omega
      rw [ite_eq_right h1, ite_eq_left h2, e1, Nat.mod_eq_of_lt (by omega)]
      have : (2 ^ F.mantissaBitsWithoutImplicit + m) % 2 ^ F.mantissaBitsWithoutImplicit = m := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hv.2]
      rw [this]

theorem unpack_ofX (r : Bits (x86 F)) : unpack F (ofX F r) = ofValue F (decode r) := by
  rw [unpack_eq_ofValue, toX_ofX]

/-- Unpacking and packing a bit pattern that is not a NaN gives it back. -/
theorem pack_unpack (b : BitVec F.numBits) (h : (decode (toX F b)).isNaN = false) :
    pack F (unpack F b) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [unpack_eq_ofValue, pack_ofValue F _ (decode_valid _) h, encode_decode, toNat_toX]

theorem ofValue_eq_nan {v : Value (x86 F)} (h : v.isNaN = true) : ofValue F v = .notANumber := by
  cases v <;> simp_all [Value.isNaN, ofValue]

theorem unpack_pack_unpack (b : BitVec F.numBits) : unpack F (pack F (unpack F b)) = unpack F b := by
  cases h : (decode (toX F b)).isNaN
  · rw [pack_unpack F b h]
  · rw [unpack_eq_ofValue F b, ofValue_eq_nan F h]
    simp only [UnpackedFloat.pack, UnpackedFloat.unpack, packedNaN,
      unpackExponent_packComponents, unpackMantissa_packComponents]
    have hne : 1#F.mantissaBitsWithoutImplicit <<< (F.mantissaBitsWithoutImplicit - 1) ≠
        0#F.mantissaBitsWithoutImplicit := by
      intro h0
      have h1 := congrArg BitVec.toNat h0
      have hM := F.hm
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at h1
      exact absurd h1 (Nat.ne_of_gt (Nat.two_pow_pos _))
    simp only [ite_true, hne, ite_false]

/-- To show that a core result `u` is the canonical form of an `X86Float` result `r`, it is
enough that `u` is NaN when `r` is, and has the bits of `r` otherwise. -/
theorem pack_eq_pack_unpack_ofX (u : UnpackedFloat) (r : Bits (x86 F))
    (hnan : (decode r).isNaN = true → u = .notANumber)
    (hval : (decode r).isNaN = false → (pack F u).toNat = r.toNat) :
    pack F u = pack F (unpack F (ofX F r)) := by
  rw [unpack_ofX]
  cases h : (decode r).isNaN
  · apply BitVec.eq_of_toNat_eq
    rw [hval h, pack_ofValue F _ (decode_valid _) h, encode_decode]
  · rw [hnan h, ofValue_eq_nan F h]


/-- Packing and unpacking a valid core bit pattern gives it back. -/
theorem pack_unpack_of_valid (c : BitVec F.numBits) (hc : F.Valid c) : pack F (unpack F c) = c := by
  cases h : (decode (toX F c)).isNaN
  · exact pack_unpack F c h
  · have h' : Bits.isNaN (toX F c) = true := h
    rw [Bits.isNaN_iff] at h'
    have e := hc.eq_packedNaN ((unpackExponent_eq_neg_one_iff F c).2 h'.1)
      (fun h0 => h'.2 ((unpackMantissa_eq_zero_iff F c).1 h0))
    rw [unpack_eq_ofValue F c, ofValue_eq_nan F h]
    exact e.symm

/-- The criterion used for every operation: a core result `u` is the canonical form of an
`X86Float` result `r` if `u` packs to the bits of `r`, or both are NaN. -/
theorem pack_eq_pack_unpack_ofX' (u : UnpackedFloat) (r : Bits (x86 F))
    (h : (pack F u).toNat = r.toNat ∨ (u = .notANumber ∧ (decode r).isNaN = true)) :
    pack F u = pack F (unpack F (ofX F r)) := by
  rcases h with h | ⟨h1, h2⟩
  · have e : ofX F r = pack F u := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_ofX, h]
    rw [e, pack_unpack_of_valid F _ valid_pack]
  · rw [unpack_ofX, h1, ofValue_eq_nan F h2]

end AsmExternal.FloatBridge
