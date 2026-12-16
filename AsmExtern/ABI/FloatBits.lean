/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Init

/-!
# Bit-level facts about `Float` (binary64)

Characterisations of `Float.ofBits`, `Float.toBits` and `Float.abs` in terms of the raw
IEEE-754 binary64 bit patterns, as `AsmExtern.ABI.Float32Bits` gives them for `Float32`.
-/

@[expose] public section

open Float.Model UnpackedFloat

namespace AsmExtern.F64

/-- The bit pattern is a NaN: exponent all ones and nonzero mantissa. -/
def isNaNBits (b : BitVec 64) : Bool := 0x7ff0000000000000#64 < (b &&& 0x7fffffffffffffff#64)
/-- Replace any NaN pattern by the canonical quiet NaN `0x7ff8000000000000`. -/
def canon (b : BitVec 64) : BitVec 64 := if isNaNBits b then 0x7ff8000000000000#64 else b

private theorem uE (b : BitVec 64) : (unpackExponent (spec := .binary64) b).toNat = b.toNat / 2 ^ 52 % 2048 := by
  simp [unpackExponent, Nat.shiftRight_eq_div_pow]
private theorem uM (b : BitVec 64) : (unpackMantissa (spec := .binary64) b).toNat = b.toNat % 2 ^ 52 := by
  simp [unpackMantissa]
private theorem uS (b : BitVec 64) : (unpackSign (spec := .binary64) b).toNat = b.toNat / 2 ^ 63 := by
  simp [unpackSign, Nat.shiftRight_eq_div_pow]; have := b.isLt; lia

private theorem isNaNBits_iff (b : BitVec 64) :
    isNaNBits b = true ↔ (b.toNat / 2 ^ 52 % 2048 = 2047 ∧ b.toNat % 2 ^ 52 ≠ 0) := by
  have h : (b &&& 0x7fffffffffffffff#64).toNat = b.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63
  simp only [isNaNBits, decide_eq_true_eq, BitVec.lt_def, h]
  have := b.isLt; simp; lia

private theorem packComponents_toNat (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    (packComponents .binary64 s e m).toNat = s.toBitVec.toNat * 2 ^ 63 + e.toNat * 2 ^ 52 + m.toNat := by
  simp only [packComponents]
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add]
  lia


private theorem sign_roundtrip (s : BitVec 1) : (Sign.ofBitVec s).toBitVec = s := by
  unfold Sign.ofBitVec; split <;> rename_i h
  · simp [Sign.toBitVec, h]
  · simp only [Sign.toBitVec]; bv_omega

private theorem log2_lt52 (m : Nat) (h : m < 2 ^ 52) : m.log2 < 52 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Nat.log2_lt (by lia)).2 h

private theorem log2_normal (m : Nat) (h : m < 2 ^ 52) : (2 ^ 52 + m).log2 = 52 := by
  rw [Nat.log2_eq_iff] <;> lia

private theorem pack_unpack (b : BitVec 64) :
    UnpackedFloat.pack .binary64 (UnpackedFloat.unpack .binary64 b) = canon b := by
  have hE := uE b; have hM := uM b; have hS := uS b; have hb := b.isLt
  have hN := isNaNBits_iff b
  simp only [UnpackedFloat.unpack]
  generalize unpackExponent (spec := .binary64) b = E at *
  have hsr := sign_roundtrip (unpackSign (spec := .binary64) b)
  have hMl : (unpackMantissa (spec := .binary64) b).toNat < 2 ^ 52 :=
    (unpackMantissa (spec := .binary64) b).isLt
  by_cases h1 : E = -1#11
  · have he : E.toNat = 2047 := by simp [h1]
    by_cases h2 : unpackMantissa (spec := .binary64) b = 0#52
    · have hm : (unpackMantissa (spec := .binary64) b).toNat = 0 := by simp [h2]
      simp only [h1, h2, ite_true, UnpackedFloat.pack, packedInfinity]
      have : isNaNBits b = false := by
        cases h : isNaNBits b; rfl; exact absurd (hN.1 h) (by lia)
      simp only [canon, this]
      apply BitVec.eq_of_toNat_eq
      rw [packComponents_toNat, hsr]; simp; lia
    · have hm : (unpackMantissa (spec := .binary64) b).toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [h1, h2, ite_true, ite_false, UnpackedFloat.pack, packedNaN]
      simp only [canon, hN.2 ⟨by lia, by lia⟩, ite_true]
      decide
  · have he : E.toNat ≠ 2047 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    have hnan : isNaNBits b = false := by
      cases h : isNaNBits b; rfl; exact absurd (hN.1 h).1 (by lia)
    simp only [canon, hnan, Bool.false_eq_true, ite_false]
    by_cases h3 : E = 0#11
    · subst h3
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hE
      have hne : ((0#11 : BitVec 11) = -1#11) = False := by decide
      simp only [hne, ite_false, ite_true]
      by_cases h2 : unpackMantissa (spec := .binary64) b = 0#52
      · have hm : (unpackMantissa (spec := .binary64) b).toNat = 0 := by simp [h2]
        simp only [h2, dite_true, UnpackedFloat.pack, packedZero]
        apply BitVec.eq_of_toNat_eq
        rw [packComponents_toNat, hsr]; simp; lia
      · have hm : (unpackMantissa (spec := .binary64) b).toNat ≠ 0 :=
          fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
        simp only [h2, dite_false, UnpackedFloat.pack, Format.exponentBias, Format.mantissaBits]
        have hl := log2_lt52 (unpackMantissa (spec := .binary64) b).toNat hMl
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.reducePow, Nat.reduceSub, Int.cast_ofNat_Int,
          Int.reduceAdd, Int.reduceSub, Int.reduceToNat, Nat.reduceAdd,
          Nat.reduceLeDiff, ite_false, show ¬ ((unpackMantissa (spec := .binary64) b).toNat.log2 + 1 = 53) by lia]
        apply BitVec.eq_of_toNat_eq
        rw [packComponents_toNat, hsr]; simp; lia
    · have he0 : E.toNat ≠ 0 := fun h => h3 (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [h1, h3, ite_false, UnpackedFloat.pack, Format.exponentBias, Format.mantissaBits]
      have hm' : (1#1 ++ unpackMantissa (spec := .binary64) b).toNat =
          2 ^ 52 + (unpackMantissa (spec := .binary64) b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]; simp
      rw [hm', log2_normal _ hMl]
      have hE8 := E.isLt
      simp only [Nat.reducePow, Nat.reduceSub, Int.cast_ofNat_Int, Nat.reduceAdd, ite_true]
      have hz : ((E.toNat : Int) - (1023 + 52) + 1023 + 52).toNat = E.toNat := by lia
      rw [hz]
      simp only [show ¬ (2048 ≤ E.toNat + 1) by lia, ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [packComponents_toNat, hsr]; simp; lia

theorem toBits_ofBits (b : UInt64) : (Float.ofBits b).toBits.toBitVec = canon b.toBitVec := by
  simp only [Float.ofBits, Float.toBits, Float.Model.ofBits, Float.Model.pack,
    UInt64.toBitVec_ofBitVec]
  exact pack_unpack _

private theorem canon_of_valid (b : BitVec 64) (h : Format.binary64.Valid b) : canon b = b := by
  unfold canon
  cases hn : isNaNBits b
  · rfl
  · have := (isNaNBits_iff b).1 hn
    have hb := h.eq_packedNaN (BitVec.eq_of_toNat_eq (by rw [uE]; simp; lia))
      (fun h0 => by have := congrArg BitVec.toNat h0; rw [uM] at this; simp at this; lia)
    rw [hb]; decide

theorem canon_toBits (x : Float) : canon x.toBits.toBitVec = x.toBits.toBitVec :=
  canon_of_valid _ x.toModel.valid

theorem ofBits_toBits (x : Float) : Float.ofBits x.toBits = x := by
  rcases x with ⟨⟨t, v⟩⟩
  have h := toBits_ofBits t
  simp only [Float.toBits] at h ⊢
  rw [canon_of_valid _ v] at h
  simp only [Float.ofBits, Float.ofModel.injEq]
  rcases hm : Float.Model.ofBits t with ⟨t', v'⟩
  simp only [Float.ofBits, hm] at h
  simp only [Float.Model.mk.injEq]
  exact UInt64.toBitVec_inj.mp h

private theorem and_mask_toNat (b : BitVec 64) : (b &&& 0x7fffffffffffffff#64).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63

private theorem unpack_and_mask (b : BitVec 64) :
    UnpackedFloat.unpack .binary64 (b &&& 0x7fffffffffffffff#64) = (UnpackedFloat.unpack .binary64 b).abs := by
  have h := and_mask_toNat b
  have hb := b.isLt
  have hE : unpackExponent (spec := .binary64) (b &&& 0x7fffffffffffffff#64) = unpackExponent (spec := .binary64) b :=
    BitVec.eq_of_toNat_eq (by rw [uE, uE, h]; lia)
  have hM : unpackMantissa (spec := .binary64) (b &&& 0x7fffffffffffffff#64) = unpackMantissa (spec := .binary64) b :=
    BitVec.eq_of_toNat_eq (by rw [uM, uM, h]; lia)
  have hS : unpackSign (spec := .binary64) (b &&& 0x7fffffffffffffff#64) = 0#1 :=
    BitVec.eq_of_toNat_eq (by rw [uS, h]; simp)
  simp only [UnpackedFloat.unpack, hE, hM, hS]
  simp only [Sign.ofBitVec, ite_true]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

theorem toBits_abs (x : Float) :
    (Float.abs x).toBits.toBitVec = x.toBits.toBitVec &&& 0x7fffffffffffffff#64 := by
  simp only [Float.abs, Float.toBits, Float.Model.abs, Float.Model.pack, Float.Model.unpack,
    UInt64.toBitVec_ofBitVec]
  rw [← unpack_and_mask, pack_unpack]
  have hv := canon_toBits x
  simp only [Float.toBits] at hv
  generalize x.toModel.toBits.toBitVec = b at hv ⊢
  unfold canon at hv ⊢
  have h := and_mask_toNat b
  have hb := b.isLt
  cases hn : isNaNBits b <;> simp only [hn] at hv
  · have : isNaNBits (b &&& 0x7fffffffffffffff#64) = false := by
      cases h' : isNaNBits (b &&& 0x7fffffffffffffff#64); rfl
      have := (isNaNBits_iff _).1 h'; rw [h] at this
      have := (isNaNBits_iff b).2 ⟨by lia, by lia⟩; simp_all
    simp [this]
  · simp only [ite_true] at hv; subst hv; decide

private theorem isNaN_unpack (b : BitVec 64) :
    (UnpackedFloat.unpack .binary64 b).isNaN = isNaNBits b := by
  have hE := uE b; have hM := uM b; have hN := isNaNBits_iff b
  simp only [UnpackedFloat.unpack]
  generalize unpackExponent (spec := .binary64) b = E at *
  by_cases h1 : E = -1#11
  · have he : E.toNat = 2047 := by simp [h1]
    by_cases h2 : unpackMantissa (spec := .binary64) b = 0#52
    · have hm : (unpackMantissa (spec := .binary64) b).toNat = 0 := by simp [h2]
      simp only [h1, h2, ite_true, UnpackedFloat.isNaN]
      cases h : isNaNBits b; rfl; exact absurd (hN.1 h) (by lia)
    · have hm : (unpackMantissa (spec := .binary64) b).toNat ≠ 0 :=
        fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [h1, h2, ite_true, ite_false, UnpackedFloat.isNaN]
      exact (hN.2 ⟨by lia, by lia⟩).symm
  · have he : E.toNat ≠ 2047 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    have hnan : isNaNBits b = false := by
      cases h : isNaNBits b; rfl; exact absurd (hN.1 h).1 (by lia)
    rw [hnan]
    simp only [h1, ite_false]
    split
    · split <;> rfl
    · rfl

/-- `isNaN` of a `Float` is `isNaNBits` of its bits. -/
theorem isNaN_eq_isNaNBits (x : Float) : x.isNaN = isNaNBits x.toBits.toBitVec :=
  isNaN_unpack _

private theorem xor_sign_and_mask (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 = b &&& 0x7fffffffffffffff#64 := by
  have h : ∀ m k : BitVec 64, (b ^^^ m) &&& k = (b &&& k) ^^^ (m &&& k) := by
    intro m k; ext i hi; simp [Bool.and_xor_distrib_right]
  rw [h, show (0x8000000000000000#64 &&& 0x7fffffffffffffff#64) = 0#64 by decide, BitVec.xor_zero]

/-- A sign flip keeps a NaN pattern a NaN pattern. -/
theorem isNaNBits_xor_sign (b : BitVec 64) :
    isNaNBits (b ^^^ 0x8000000000000000#64) = isNaNBits b := by
  simp only [isNaNBits, xor_sign_and_mask]

private theorem unpack_xor_sign (b : BitVec 64) :
    UnpackedFloat.unpack .binary64 (b ^^^ 0x8000000000000000#64) =
      (UnpackedFloat.unpack .binary64 b).neg := by
  have h := congrArg BitVec.toNat (xor_sign_and_mask b)
  rw [and_mask_toNat, and_mask_toNat] at h
  have hb := b.isLt
  have hb' := (b ^^^ 0x8000000000000000#64).isLt
  have hmsb : (b ^^^ 0x8000000000000000#64).msb = !b.msb := by
    rw [BitVec.msb_xor]; simp [show (0x8000000000000000#64).msb = true by decide]
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide] at hmsb
  have hE : unpackExponent (spec := .binary64) (b ^^^ 0x8000000000000000#64) =
      unpackExponent (spec := .binary64) b :=
    BitVec.eq_of_toNat_eq (by rw [uE, uE]; lia)
  have hM : unpackMantissa (spec := .binary64) (b ^^^ 0x8000000000000000#64) =
      unpackMantissa (spec := .binary64) b :=
    BitVec.eq_of_toNat_eq (by rw [uM, uM]; lia)
  have hS : Sign.ofBitVec (unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000#64)) =
      -Sign.ofBitVec (unpackSign (spec := .binary64) b) := by
    have h1 := uS b; have h2 := uS (b ^^^ 0x8000000000000000#64)
    have hm : (2 ^ 63 ≤ (b ^^^ 0x8000000000000000#64).toNat) ↔ ¬ 2 ^ 63 ≤ b.toNat := by
      have := congrArg (· = true) hmsb
      simpa using this
    simp only [Sign.ofBitVec]
    by_cases hs : 2 ^ 63 ≤ b.toNat
    · have : unpackSign (spec := .binary64) b ≠ 0#1 := fun h0 => by
        have := congrArg BitVec.toNat h0; simp at this; lia
      have : unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000#64) = 0#1 :=
        BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, h2]
          have : ¬ 2 ^ 63 ≤ (b ^^^ 0x8000000000000000#64).toNat := fun h' => hm.1 h' hs
          lia)
      simp_all; rfl
    · have : unpackSign (spec := .binary64) b = 0#1 := BitVec.eq_of_toNat_eq (by simp; lia)
      have : unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000#64) ≠ 0#1 := fun h0 => by
        have := congrArg BitVec.toNat h0; have := hm.2 hs; simp at this; lia
      simp_all; rfl
  simp only [UnpackedFloat.unpack, hE, hM, hS]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

theorem toBits_neg (x : Float) :
    (-x).toBits.toBitVec = canon (x.toBits.toBitVec ^^^ 0x8000000000000000#64) := by
  simp only [Neg.neg, Float.neg, Float.toBits, Float.Model.neg, Float.Model.pack,
    Float.Model.unpack, UInt64.toBitVec_ofBitVec]
  rw [← unpack_xor_sign, pack_unpack]

end AsmExtern.F64
