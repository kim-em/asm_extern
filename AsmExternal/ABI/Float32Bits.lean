/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Init

/-!
# Bit-level facts about `Float32`

Characterisations of `Float32.ofBits`, `Float32.toBits`, `Float32.abs` and `Float32.minimum`
in terms of the raw IEEE-754 binary32 bit patterns.
-/

@[expose] public section

open Float.Model UnpackedFloat

namespace AsmExternal.F32

/-- The bit pattern is a NaN: exponent all ones and nonzero mantissa. -/
def isNaNBits (b : BitVec 32) : Bool := 0x7f800000#32 < (b &&& 0x7fffffff#32)
/-- Replace any NaN pattern by the canonical quiet NaN `0x7fc00000`. -/
def canon (b : BitVec 32) : BitVec 32 := if isNaNBits b then 0x7fc00000#32 else b
/-- A monotone integer key: for non-NaN patterns, unsigned order on `key` is float order
(with `-0 < +0`). -/
def key (b : BitVec 32) : BitVec 32 := b ^^^ (b.sshiftRight 31 ||| 0x80000000#32)

private theorem uE (b : BitVec 32) : (unpackExponent (spec := .binary32) b).toNat = b.toNat / 2 ^ 23 % 256 := by
  simp [unpackExponent, Nat.shiftRight_eq_div_pow]
private theorem uM (b : BitVec 32) : (unpackMantissa (spec := .binary32) b).toNat = b.toNat % 2 ^ 23 := by
  simp [unpackMantissa]
private theorem uS (b : BitVec 32) : (unpackSign (spec := .binary32) b).toNat = b.toNat / 2 ^ 31 := by
  simp [unpackSign, Nat.shiftRight_eq_div_pow]; have := b.isLt; omega

private theorem isNaNBits_iff (b : BitVec 32) :
    isNaNBits b = true ↔ (b.toNat / 2 ^ 23 % 256 = 255 ∧ b.toNat % 2 ^ 23 ≠ 0) := by
  have h : (b &&& 0x7fffffff#32).toNat = b.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  simp only [isNaNBits, decide_eq_true_eq, BitVec.lt_def, h]
  have := b.isLt; simp; omega

private theorem packComponents_toNat (s : Sign) (e : BitVec 8) (m : BitVec 23) :
    (packComponents .binary32 s e m).toNat = s.toBitVec.toNat * 2 ^ 31 + e.toNat * 2 ^ 23 + m.toNat := by
  simp only [packComponents]
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add]
  omega


private theorem sign_roundtrip (s : BitVec 1) : (Sign.ofBitVec s).toBitVec = s := by
  unfold Sign.ofBitVec; split <;> rename_i h
  · simp [Sign.toBitVec, h]
  · simp only [Sign.toBitVec]; bv_omega

private theorem log2_lt23 (m : Nat) (h : m < 2 ^ 23) : m.log2 < 23 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Nat.log2_lt (by omega)).2 h

private theorem log2_normal (m : Nat) (h : m < 2 ^ 23) : (2 ^ 23 + m).log2 = 23 := by
  rw [Nat.log2_eq_iff] <;> omega

private theorem pack_unpack (b : BitVec 32) :
    UnpackedFloat.pack .binary32 (UnpackedFloat.unpack .binary32 b) = canon b := by
  have hE := uE b; have hM := uM b; have hS := uS b; have hb := b.isLt
  have hN := isNaNBits_iff b
  simp only [UnpackedFloat.unpack]
  generalize unpackExponent (spec := .binary32) b = E at *
  have hsr := sign_roundtrip (unpackSign (spec := .binary32) b)
  have hMl : (unpackMantissa (spec := .binary32) b).toNat < 2 ^ 23 :=
    (unpackMantissa (spec := .binary32) b).isLt
  by_cases h1 : E = -1#8
  · have he : E.toNat = 255 := by simp [h1]
    by_cases h2 : unpackMantissa (spec := .binary32) b = 0#23
    · have hm : (unpackMantissa (spec := .binary32) b).toNat = 0 := by simp [h2]
      simp only [h1, h2, ite_true, UnpackedFloat.pack, packedInfinity]
      have : isNaNBits b = false := by
        cases h : isNaNBits b; rfl; exact absurd (hN.1 h) (by omega)
      simp only [canon, this]
      apply BitVec.eq_of_toNat_eq
      rw [packComponents_toNat, hsr]; simp; omega
    · have hm : (unpackMantissa (spec := .binary32) b).toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [h1, h2, ite_true, ite_false, UnpackedFloat.pack, packedNaN]
      simp only [canon, hN.2 ⟨by omega, by omega⟩, ite_true]
      decide
  · have he : E.toNat ≠ 255 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    have hnan : isNaNBits b = false := by
      cases h : isNaNBits b; rfl; exact absurd (hN.1 h).1 (by omega)
    simp only [canon, hnan, Bool.false_eq_true, ite_false]
    by_cases h3 : E = 0#8
    · subst h3
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hE
      have hne : ((0#8 : BitVec 8) = -1#8) = False := by decide
      simp only [hne, ite_false, ite_true]
      by_cases h2 : unpackMantissa (spec := .binary32) b = 0#23
      · have hm : (unpackMantissa (spec := .binary32) b).toNat = 0 := by simp [h2]
        simp only [h2, dite_true, UnpackedFloat.pack, packedZero]
        apply BitVec.eq_of_toNat_eq
        rw [packComponents_toNat, hsr]; simp; omega
      · have hm : (unpackMantissa (spec := .binary32) b).toNat ≠ 0 :=
          fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
        simp only [h2, dite_false, UnpackedFloat.pack, Format.exponentBias, Format.mantissaBits]
        have hl := log2_lt23 (unpackMantissa (spec := .binary32) b).toNat hMl
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.reducePow, Nat.reduceSub, Int.cast_ofNat_Int,
          Int.reduceAdd, Int.reduceSub, Int.reduceToNat, Nat.reduceAdd,
          Nat.reduceLeDiff, ite_false, show ¬ ((unpackMantissa (spec := .binary32) b).toNat.log2 + 1 = 24) by omega]
        apply BitVec.eq_of_toNat_eq
        rw [packComponents_toNat, hsr]; simp; omega
    · have he0 : E.toNat ≠ 0 := fun h => h3 (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [h1, h3, ite_false, UnpackedFloat.pack, Format.exponentBias, Format.mantissaBits]
      have hm' : (1#1 ++ unpackMantissa (spec := .binary32) b).toNat =
          2 ^ 23 + (unpackMantissa (spec := .binary32) b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]; simp
      rw [hm', log2_normal _ hMl]
      have hE8 := E.isLt
      simp only [Nat.reducePow, Nat.reduceSub, Int.cast_ofNat_Int, Nat.reduceAdd, ite_true]
      have hz : ((E.toNat : Int) - (127 + 23) + 127 + 23).toNat = E.toNat := by omega
      rw [hz]
      simp only [show ¬ (256 ≤ E.toNat + 1) by omega, ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [packComponents_toNat, hsr]; simp; omega

theorem toBits_ofBits (b : UInt32) : (Float32.ofBits b).toBits.toBitVec = canon b.toBitVec := by
  simp only [Float32.ofBits, Float32.toBits, Float32.Model.ofBits, Float32.Model.pack,
    UInt32.toBitVec_ofBitVec]
  exact pack_unpack _

private theorem canon_of_valid (b : BitVec 32) (h : Format.binary32.Valid b) : canon b = b := by
  unfold canon
  cases hn : isNaNBits b
  · rfl
  · have := (isNaNBits_iff b).1 hn
    have hb := h.eq_packedNaN (BitVec.eq_of_toNat_eq (by rw [uE]; simp; omega))
      (fun h0 => by have := congrArg BitVec.toNat h0; rw [uM] at this; simp at this; omega)
    rw [hb]; decide

theorem canon_toBits (x : Float32) : canon x.toBits.toBitVec = x.toBits.toBitVec :=
  canon_of_valid _ x.toModel.valid

theorem ofBits_toBits (x : Float32) : Float32.ofBits x.toBits = x := by
  rcases x with ⟨⟨t, v⟩⟩
  have h := toBits_ofBits t
  simp only [Float32.toBits] at h ⊢
  rw [canon_of_valid _ v] at h
  simp only [Float32.ofBits, Float32.ofModel.injEq]
  rcases hm : Float32.Model.ofBits t with ⟨t', v'⟩
  simp only [Float32.ofBits, hm] at h
  simp only [Float32.Model.mk.injEq]
  exact UInt32.toBitVec_inj.mp h

private theorem and_mask_toNat (b : BitVec 32) : (b &&& 0x7fffffff#32).toNat = b.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31

private theorem unpack_and_mask (b : BitVec 32) :
    UnpackedFloat.unpack .binary32 (b &&& 0x7fffffff#32) = (UnpackedFloat.unpack .binary32 b).abs := by
  have h := and_mask_toNat b
  have hb := b.isLt
  have hE : unpackExponent (spec := .binary32) (b &&& 0x7fffffff#32) = unpackExponent (spec := .binary32) b :=
    BitVec.eq_of_toNat_eq (by rw [uE, uE, h]; omega)
  have hM : unpackMantissa (spec := .binary32) (b &&& 0x7fffffff#32) = unpackMantissa (spec := .binary32) b :=
    BitVec.eq_of_toNat_eq (by rw [uM, uM, h]; omega)
  have hS : unpackSign (spec := .binary32) (b &&& 0x7fffffff#32) = 0#1 :=
    BitVec.eq_of_toNat_eq (by rw [uS, h]; simp)
  simp only [UnpackedFloat.unpack, hE, hM, hS]
  simp only [Sign.ofBitVec, ite_true]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

theorem toBits_abs (x : Float32) :
    (Float32.abs x).toBits.toBitVec = x.toBits.toBitVec &&& 0x7fffffff#32 := by
  simp only [Float32.abs, Float32.toBits, Float32.Model.abs, Float32.Model.pack, Float32.Model.unpack,
    UInt32.toBitVec_ofBitVec]
  rw [← unpack_and_mask, pack_unpack]
  have hv := canon_toBits x
  simp only [Float32.toBits] at hv
  generalize x.toModel.toBits.toBitVec = b at hv ⊢
  unfold canon at hv ⊢
  have h := and_mask_toNat b
  have hb := b.isLt
  cases hn : isNaNBits b <;> simp only [hn] at hv
  · have : isNaNBits (b &&& 0x7fffffff#32) = false := by
      cases h' : isNaNBits (b &&& 0x7fffffff#32); rfl
      have := (isNaNBits_iff _).1 h'; rw [h] at this
      have := (isNaNBits_iff b).2 ⟨by omega, by omega⟩; simp_all
    simp [this]
  · simp only [ite_true] at hv; subst hv; decide

private theorem key_toNat (b : BitVec 32) :
    (key b).toNat = if b.toNat < 2 ^ 31 then b.toNat + 2 ^ 31 else 2 ^ 32 - 1 - b.toNat := by
  have hb := b.isLt
  unfold key
  split
  · rename_i h
    have hm : b.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
    have hs : b.sshiftRight 31 ||| 0x80000000#32 = 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_sshiftRight_of_msb_false hm, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt h]
      simp
    rw [hs, BitVec.toNat_xor]
    have h1 : (b.toNat ^^^ (0x80000000#32).toNat) % 2 ^ 31 = b.toNat % 2 ^ 31 := by
      rw [Nat.xor_mod_two_pow]; simp
    have h2 : (b.toNat ^^^ (0x80000000#32).toNat) / 2 ^ 31 = 1 := by
      rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h]; simp
    have := Nat.div_add_mod (b.toNat ^^^ (0x80000000#32).toNat) (2 ^ 31)
    omega
  · rename_i h
    have hm : b.msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge]; omega
    have hs : b.sshiftRight 31 ||| 0x80000000#32 = BitVec.allOnes 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_sshiftRight_of_msb_true hm, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (by omega)]
      simp
    rw [hs, BitVec.xor_allOnes, BitVec.toNat_not]

private theorem sign_cases (b : BitVec 32) :
    (Sign.ofBitVec (unpackSign (spec := .binary32) b) = .positive ∧ b.toNat < 2 ^ 31) ∨
    (Sign.ofBitVec (unpackSign (spec := .binary32) b) = .negative ∧ ¬ b.toNat < 2 ^ 31) := by
  have h := uS b
  have hb := b.isLt
  unfold Sign.ofBitVec
  by_cases h0 : unpackSign (spec := .binary32) b = 0#1
  · left; simp only [h0, ite_true, true_and]; rw [h0] at h; simp at h; omega
  · right; simp only [h0, ite_false, true_and]
    have : (unpackSign (spec := .binary32) b).toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by simp [h']))
    omega

/-- The unpacked form of a non-NaN pattern. -/
private theorem unpack_class (b : BitVec 32) (hn : isNaNBits b = false) :
    (b.toNat / 2 ^ 23 % 256 = 255 ∧ b.toNat % 2 ^ 23 = 0 ∧
      UnpackedFloat.unpack .binary32 b = .infinity (Sign.ofBitVec (unpackSign (spec := .binary32) b))) ∨
    (b.toNat / 2 ^ 23 % 256 = 0 ∧ b.toNat % 2 ^ 23 = 0 ∧
      UnpackedFloat.unpack .binary32 b = .zero (Sign.ofBitVec (unpackSign (spec := .binary32) b))) ∨
    (b.toNat / 2 ^ 23 % 256 = 0 ∧ ∃ h, UnpackedFloat.unpack .binary32 b =
      .finite (Sign.ofBitVec (unpackSign (spec := .binary32) b)) (b.toNat % 2 ^ 23) (-149) h) ∨
    (0 < b.toNat / 2 ^ 23 % 256 ∧ b.toNat / 2 ^ 23 % 256 < 255 ∧ ∃ h, UnpackedFloat.unpack .binary32 b =
      .finite (Sign.ofBitVec (unpackSign (spec := .binary32) b)) (2 ^ 23 + b.toNat % 2 ^ 23)
        ((b.toNat / 2 ^ 23 % 256 : Nat) - 150) h) := by
  have hE := uE b; have hM := uM b; have hb := b.isLt
  have hN := isNaNBits_iff b
  have hMl : (unpackMantissa (spec := .binary32) b).toNat < 2 ^ 23 :=
    (unpackMantissa (spec := .binary32) b).isLt
  simp only [UnpackedFloat.unpack]
  generalize unpackExponent (spec := .binary32) b = E at *
  have hE' : BitVec.toNat (w := 8) E = b.toNat / 2 ^ 23 % 256 := hE
  clear hE
  have hM' : BitVec.toNat (w := 23) (unpackMantissa (spec := .binary32) b) = b.toNat % 2 ^ 23 := hM
  by_cases h1 : E = -1#8
  · have he : E.toNat = 255 := by simp [h1]
    by_cases h2 : unpackMantissa (spec := .binary32) b = 0#23
    · left; have : (unpackMantissa (spec := .binary32) b).toNat = 0 := by simp [h2]
      refine ⟨by omega, by omega, ?_⟩; simp only [h1, h2, ite_true]
    · exfalso
      have : (unpackMantissa (spec := .binary32) b).toNat ≠ 0 :=
        fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
      have := hN.2 ⟨by omega, by omega⟩; simp_all
  · have he : E.toNat ≠ 255 := fun h => h1 (BitVec.eq_of_toNat_eq (by simp [h]))
    simp only [h1, ite_false]
    by_cases h3 : E = 0#8
    · subst h3
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hE'
      simp only [ite_true]
      by_cases h2 : unpackMantissa (spec := .binary32) b = 0#23
      · right; left; have : (unpackMantissa (spec := .binary32) b).toNat = 0 := by simp [h2]
        refine ⟨by omega, by omega, ?_⟩; simp only [h2, dite_true]
      · right; right; left
        have : (unpackMantissa (spec := .binary32) b).toNat ≠ 0 :=
          fun h => h2 (BitVec.eq_of_toNat_eq (by simp [h]))
        simp only [h2, dite_false]
        refine ⟨by omega, by omega, ?_⟩
        simp only [UnpackedFloat.finite.injEq, true_and, hM]
        simp [Format.exponentBias]
    · have he0 : E.toNat ≠ 0 := fun h => h3 (BitVec.eq_of_toNat_eq (by simp [h]))
      right; right; right
      simp only [h3, ite_false]
      refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [UnpackedFloat.finite.injEq, true_and]
      have hm' : (1#1 ++ unpackMantissa (spec := .binary32) b).toNat =
          2 ^ 23 + (unpackMantissa (spec := .binary32) b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]; simp
      rw [hm', hM', hE']
      simp [Format.exponentBias]

private theorem cmp_int (a b : Int) : compare a b = if a < b then .lt else if a = b then .eq else .gt := by
  split
  · exact Int.compare_eq_lt.2 ‹_›
  · split
    · exact Int.compare_eq_eq.2 ‹_›
    · exact Int.compare_eq_gt.2 (by omega)

private theorem cmp_nat (a b : Nat) : compare a b = if a < b then .lt else if a = b then .eq else .gt := by
  split
  · exact Nat.compare_eq_lt.2 ‹_›
  · split
    · exact Nat.compare_eq_eq.2 ‹_›
    · exact Nat.compare_eq_gt.2 (by omega)

private theorem key_lt_iff (a b : BitVec 32) :
    key b < key a ↔ (if b.toNat < 2 ^ 31 then b.toNat + 2 ^ 31 else 2 ^ 32 - 1 - b.toNat) <
      (if a.toNat < 2 ^ 31 then a.toNat + 2 ^ 31 else 2 ^ 32 - 1 - a.toNat) := by
  rw [BitVec.lt_def, key_toNat, key_toNat]

/-- The numeric order of non-NaN patterns, with both zeros at `0`. -/
private def val (b : BitVec 32) : Int :=
  if b.toNat < 2 ^ 31 then ((b.toNat % 2 ^ 31 : Nat) : Int) else -((b.toNat % 2 ^ 31 : Nat) : Int)

private theorem sign_cmp_pp : compare Sign.positive Sign.positive = .eq := rfl
private theorem sign_cmp_pn : compare Sign.positive Sign.negative = .gt := rfl
private theorem sign_cmp_np : compare Sign.negative Sign.positive = .lt := rfl
private theorem sign_cmp_nn : compare Sign.negative Sign.negative = .eq := rfl

private theorem le_unpack (a b : BitVec 32) (ha : isNaNBits a = false) (hb : isNaNBits b = false) :
    (UnpackedFloat.unpack .binary32 a).le (UnpackedFloat.unpack .binary32 b) = decide (val a ≤ val b) := by
  have hal := a.isLt; have hbl := b.isLt
  have da := Nat.div_add_mod a.toNat (2 ^ 23); have db := Nat.div_add_mod b.toNat (2 ^ 23)
  have da' := Nat.div_add_mod (a.toNat / 2 ^ 23) 256; have db' := Nat.div_add_mod (b.toNat / 2 ^ 23) 256
  unfold val
  rcases sign_cases a with ⟨hsa, hsa'⟩ | ⟨hsa, hsa'⟩ <;>
  rcases sign_cases b with ⟨hsb, hsb'⟩ | ⟨hsb, hsb'⟩ <;>
  simp only [hsa', hsb', ite_true, ite_false] <;>
  rcases unpack_class a ha with ⟨ea, ma, hua⟩ | ⟨ea, ma, hua⟩ | ⟨ea, ⟨_, hua⟩⟩ | ⟨ea, ea', ⟨_, hua⟩⟩ <;>
  rcases unpack_class b hb with ⟨eb, mb, hub⟩ | ⟨eb, mb, hub⟩ | ⟨eb, ⟨_, hub⟩⟩ | ⟨eb, eb', ⟨_, hub⟩⟩ <;>
  rw [hua, hub] <;> rw [hsa] <;> rw [hsb] <;>
  simp only [UnpackedFloat.le, UnpackedFloat.compare, cmp_int, cmp_nat, sign_cmp_pp, sign_cmp_pn,
    sign_cmp_np, sign_cmp_nn] <;>
  (repeat' split) <;> simp [Ordering.then, Ordering.swap, Option.any, Ordering.isLE] <;> first | omega | contradiction

private theorem minimum_eq (x y : UnpackedFloat) (hx : x ≠ .notANumber) (hy : y ≠ .notANumber)
    (hz : (∀ s, x ≠ .zero s) ∨ (∀ t, y ≠ .zero t)) :
    UnpackedFloat.minimum x y = if x.le y then x else y := by
  cases x <;> cases y <;> (try (rename_i s t; cases s <;> cases t)) <;>
    simp_all [UnpackedFloat.minimum]

private theorem unpack_ne_nan (a : BitVec 32) (ha : isNaNBits a = false) :
    UnpackedFloat.unpack .binary32 a ≠ .notANumber := by
  rcases unpack_class a ha with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩⟩ | ⟨_, _, ⟨_, h⟩⟩ <;> rw [h] <;>
    simp

private theorem mag_of_zero (a : BitVec 32) (ha : isNaNBits a = false) (s : Sign)
    (h : UnpackedFloat.unpack .binary32 a = .zero s) : a.toNat % 2 ^ 31 = 0 := by
  have := Nat.div_add_mod a.toNat (2 ^ 23); have := Nat.div_add_mod (a.toNat / 2 ^ 23) 256
  rcases unpack_class a ha with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, ⟨_, h'⟩⟩ | ⟨_, _, ⟨_, h'⟩⟩ <;>
    rw [h'] at h <;> first | omega | simp at h

private theorem min_unpack (a b : BitVec 32) (ha : isNaNBits a = false) (hb : isNaNBits b = false) :
    UnpackedFloat.minimum (UnpackedFloat.unpack .binary32 a) (UnpackedFloat.unpack .binary32 b) =
      if key b < key a then UnpackedFloat.unpack .binary32 b else UnpackedFloat.unpack .binary32 a := by
  have hal := a.isLt; have hbl := b.isLt
  have da := Nat.div_add_mod a.toNat (2 ^ 23); have db := Nat.div_add_mod b.toNat (2 ^ 23)
  have da' := Nat.div_add_mod (a.toNat / 2 ^ 23) 256; have db' := Nat.div_add_mod (b.toNat / 2 ^ 23) 256
  simp only [key_lt_iff]
  by_cases hz : a.toNat % 2 ^ 31 = 0 ∧ b.toNat % 2 ^ 31 = 0
  · rcases sign_cases a with ⟨hsa, hsa'⟩ | ⟨hsa, hsa'⟩ <;>
    rcases sign_cases b with ⟨hsb, hsb'⟩ | ⟨hsb, hsb'⟩ <;>
    rcases unpack_class a ha with ⟨ea, ma, hua⟩ | ⟨ea, ma, hua⟩ | ⟨ea, ⟨_, hua⟩⟩ | ⟨ea, ea', ⟨_, hua⟩⟩ <;>
    rcases unpack_class b hb with ⟨eb, mb, hub⟩ | ⟨eb, mb, hub⟩ | ⟨eb, ⟨_, hub⟩⟩ | ⟨eb, eb', ⟨_, hub⟩⟩ <;>
    first
      | (exfalso; omega)
      | (rw [hua, hub, hsa, hsb]; simp only [hsa', hsb', ite_true, ite_false]
         simp only [UnpackedFloat.minimum]
         first | (rw [ite_eq_left (by omega)]) | (rw [ite_eq_right (by omega)]))
  · rw [minimum_eq _ _ (unpack_ne_nan a ha) (unpack_ne_nan b hb)
      (by
        by_cases h : a.toNat % 2 ^ 31 = 0
        · right; intro t ht; exact hz ⟨h, mag_of_zero b hb t ht⟩
        · left; intro s hs; exact h (mag_of_zero a ha s hs)),
      le_unpack a b ha hb]
    unfold val
    rcases sign_cases a with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
    rcases sign_cases b with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
    simp only [h1, h2, ite_true, ite_false] <;>
    split <;> rename_i hc1 <;> split <;> rename_i hc2 <;> simp only [decide_eq_true_eq] at hc1 <;>
    first | rfl | (exfalso; omega)

private theorem unpack_nan (a : BitVec 32) (ha : isNaNBits a = true) :
    UnpackedFloat.unpack .binary32 a = .notANumber := by
  have hE := uE a; have hM := uM a
  rw [isNaNBits_iff] at ha
  simp only [UnpackedFloat.unpack]
  generalize unpackExponent (spec := .binary32) a = E at *
  have hE' : BitVec.toNat (w := 8) E = a.toNat / 2 ^ 23 % 256 := hE
  have h1 : E = BitVec.allOnes _ := by apply BitVec.eq_of_toNat_eq; simp; omega
  have h2 : unpackMantissa (spec := .binary32) a ≠ 0 := by
    intro h; rw [h] at hM; simp at hM; omega
  simp only [h1]
  simp; exact h2

private theorem pack_min (a b : BitVec 32) (hx : canon a = a) (hy : canon b = b) :
    UnpackedFloat.pack .binary32
        ((UnpackedFloat.unpack .binary32 a).minimum (UnpackedFloat.unpack .binary32 b)) =
      if isNaNBits a || isNaNBits b then 0x7fc00000#32
      else if key b < key a then b else a := by
  cases ha : isNaNBits a
  · cases hb : isNaNBits b
    · rw [min_unpack a b ha hb]
      simp only [Bool.or_false, Bool.false_eq_true, ite_false]
      split
      · rw [pack_unpack, hy]
      · rw [pack_unpack, hx]
    · rw [unpack_nan b hb]
      cases UnpackedFloat.unpack .binary32 a <;> rfl
  · rw [unpack_nan a ha]
    rfl

theorem toBits_minimum (x y : Float32) :
    (Float32.minimum x y).toBits.toBitVec =
      if isNaNBits x.toBits.toBitVec || isNaNBits y.toBits.toBitVec then 0x7fc00000#32
      else if key y.toBits.toBitVec < key x.toBits.toBitVec then y.toBits.toBitVec
      else x.toBits.toBitVec := by
  have hx := canon_toBits x; have hy := canon_toBits y
  simp only [Float32.minimum, Float32.toBits, Float32.Model.minimum, Float32.Model.pack,
    Float32.Model.unpack, UInt32.toBitVec_ofBitVec] at hx hy ⊢
  exact pack_min _ _ hx hy

end AsmExternal.F32