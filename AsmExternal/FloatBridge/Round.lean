/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Shift
public import X86Float.Spec.Bijection

@[expose] public section

/-!
# Core rounding is `Ref.round`

The format `x86 F` is the `X86Float` format with the field widths of the core format `F`.
`pack_roundWithAccuracy` says that packing `roundWithAccuracy F s t e acc` gives the bits of
`Ref.round` to nearest even of the quarter-unit value `(4 t + accCode acc) / 4 · 2 ^ e`, provided
`e` is at most the exponent the rounding lands on.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

/-- The `X86Float` format with the field widths of a core `Float.Model.Format`. -/
def x86 (F : Float.Model.Format) : X86Float.Format :=
  ⟨F.exponentBits, F.mantissaBitsWithoutImplicit + 1⟩

/-- The sign bit of a core sign, as `X86Float` writes it. -/
def signBool : Sign → Bool
  | .negative => true
  | .positive => false

variable (F : Float.Model.Format)

theorem x86_fracBits : (x86 F).fracBits = F.mantissaBitsWithoutImplicit := by
  simp [x86, X86Float.Format.fracBits]

theorem x86_p : (x86 F).p = F.mantissaBitsWithoutImplicit + 1 := rfl
theorem x86_e : (x86 F).e = F.exponentBits := rfl
theorem x86_bias : (x86 F).bias = F.exponentBias := rfl

theorem toNat_packComponents (s : Sign) (e : BitVec F.exponentBits)
    (m : BitVec F.mantissaBitsWithoutImplicit) :
    (packComponents F s e m).toNat =
      (if signBool s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
        e.toNat * 2 ^ F.mantissaBitsWithoutImplicit + m.toNat := by
  simp only [packComponents]
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add, Nat.pow_add]
  cases s <;> simp [Sign.toBitVec, signBool, Nat.add_mul]


/-- The value `Ref.round` gives (to nearest even) once the rounded significand `r` at
quantum `2 ^ Q` is known. -/
def refFinal (f : X86Float.Format) (neg : Bool) (r : Nat) (Q : Int) : Value f :=
  let mQ : Nat × Int := if r = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (r, Q)
  if f.maxQuantumExp < mQ.2 then .inf neg
  else if mQ.1 < 2 ^ f.fracBits then .finite neg 0 mQ.1
  else .finite neg (mQ.2 - (f.emin - f.fracBits) + 1).toNat (mQ.1 - 2 ^ f.fracBits)

theorem refRound_fst (f : X86Float.Format) (neg : Bool) (n d : Nat) (k : Int) (hn : n ≠ 0) :
    (Ref.round f .nearestEven neg n d k).1 =
      refFinal f neg
        (Ref.roundDiv .nearestEven neg (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).1
          (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).2).1
        (f.quantumExp (Ref.log2 n d k)) := by
  unfold Ref.round refFinal
  simp only [hn, ite_false]
  split <;> simp_all [overflowValue] <;> split <;> simp_all <;> split <;> simp_all

/-! ### Exponent arithmetic -/

theorem two_pow_exponentBits :
    2 ^ F.exponentBits = 2 * 2 ^ (F.exponentBits - 1) := by
  have := F.he
  rw [← Nat.pow_succ']; congr 1; omega

theorem one_le_two_pow_exponentBits_sub_one : 2 ≤ 2 ^ (F.exponentBits - 1) := by
  have := F.he
  have : 2 ^ 1 ≤ 2 ^ (F.exponentBits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using this

theorem minExponent_eq :
    F.minExponent = 2 - ((2 ^ (F.exponentBits - 1) : Nat) : Int) - F.mantissaBitsWithoutImplicit := by
  simp only [Float.Model.Format.minExponent, Float.Model.Format.mantissaBits]
  push_cast; omega

theorem x86_emin :
    (x86 F).emin = 2 - ((2 ^ (F.exponentBits - 1) : Nat) : Int) := by
  have := one_le_two_pow_exponentBits_sub_one F
  simp only [X86Float.Format.emin, x86_bias, Float.Model.Format.exponentBias]
  omega

theorem x86_maxQuantumExp :
    (x86 F).maxQuantumExp =
      ((2 ^ (F.exponentBits - 1) : Nat) : Int) - 1 - F.mantissaBitsWithoutImplicit := by
  have := one_le_two_pow_exponentBits_sub_one F
  simp only [X86Float.Format.maxQuantumExp, X86Float.Format.emax, x86_bias, x86_fracBits,
    Float.Model.Format.exponentBias]
  omega

theorem log2_four_mul_add {t c : Nat} (ht : t ≠ 0) (hc : c < 4) :
    Nat.log2 (4 * t + c) = Nat.log2 t + 2 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ht
  have h2 := @Nat.lt_log2_self t
  have e1 : 2 ^ (Nat.log2 t + 2) = 4 * 2 ^ Nat.log2 t := by rw [Nat.pow_add]; omega
  have e2 : 2 ^ (Nat.log2 t + 2 + 1) = 4 * 2 ^ (Nat.log2 t + 1) := by
    rw [show Nat.log2 t + 2 + 1 = (Nat.log2 t + 1) + 2 by omega, Nat.pow_add]; omega
  rw [e1, e2]
  constructor <;> omega

theorem log2_lt_two {c : Nat} (hc : c < 4) : Nat.log2 c ≤ 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp
  · have := (Nat.log2_lt (k := 2) (n := c) (by omega)).2 (by simpa using hc); omega

/-- The quantum `Ref.round` uses for the quarter-unit value is core's target exponent. -/
theorem quantumExp_eq_targetExponent {t c : Nat} {e : Int} (hc : c < 4) (hpos : 4 * t + c ≠ 0)
    (he : e ≤ F.targetExponent (totalExponent t e)) :
    (x86 F).quantumExp (Ref.log2 (4 * t + c) 1 (e - 2)) = F.targetExponent (totalExponent t e) := by
  rw [Fast.log2_c _ _ (by omega)]
  have hmin := minExponent_eq F
  have hemin := x86_emin F
  have hM := F.hm
  simp only [X86Float.Format.quantumExp, x86_fracBits, Float.Model.Format.targetExponent,
    totalExponent, Float.Model.Format.mantissaBits] at he ⊢
  rw [hemin]
  rw [hmin] at he ⊢
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have := log2_lt_two hc
    simp only [Nat.mul_zero, Nat.zero_add, Nat.log2_zero] at he ⊢
    omega
  · rw [log2_four_mul_add (by omega) hc]
    omega


theorem roundWithAccuracy_eq (s : Sign) (t : Nat) (e : Int) (acc : Accuracy) :
    roundWithAccuracy F s t e acc =
      let T := F.targetExponent (totalExponent t e)
      let r := (Ref.roundDiv .nearestEven (signBool s) (4 * t + accCode acc)
        (2 ^ (T - e).toNat * 2 ^ 2)).1
      let k := (F.targetExponent (totalExponent r (e + (T - e).toNat)) - (e + (T - e).toNat)).toNat
      if h : r / 2 ^ k = 0 then .zero s
      else .finite s (r / 2 ^ k) (e + (T - e).toNat + k) (Nat.pos_of_ne_zero h) := by
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent]
  simp only [roundedMantissa_shiftRight _ _ _ (signBool s)]
  simp only [mantissa_shiftRight]


theorem toNat_encode_finite (neg : Bool) {be m : Nat} (hbe : be < 2 ^ F.exponentBits)
    (hm : m < 2 ^ F.mantissaBitsWithoutImplicit) :
    (encode (Value.finite neg be m : Value (x86 F))).toNat =
      (if neg then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
        be * 2 ^ F.mantissaBitsWithoutImplicit + m := by
  simp only [encode]
  rw [Bits.toNat_ofFields (by exact hbe) (by rw [x86_fracBits]; exact hm), x86_fracBits]
  cases neg <;> simp [x86_e]

theorem toNat_encode_inf (neg : Bool) :
    (encode (Value.inf neg : Value (x86 F))).toNat =
      (if neg then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
        (2 ^ F.exponentBits - 1) * 2 ^ F.mantissaBitsWithoutImplicit := by
  simp only [encode]
  have := Nat.two_pow_pos F.exponentBits
  rw [Bits.toNat_ofFields (by simp [X86Float.Format.maxBExp, x86_e]; omega)
    (by exact Nat.two_pow_pos _), x86_fracBits]
  cases neg <;> simp [x86_e, X86Float.Format.maxBExp]

theorem toNat_packedInfinity (s : Sign) :
    (packedInfinity F s).toNat =
      (if signBool s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
        (2 ^ F.exponentBits - 1) * 2 ^ F.mantissaBitsWithoutImplicit := by
  rw [packedInfinity, toNat_packComponents]
  have := one_le_two_pow_exponentBits_sub_one F
  have h := two_pow_exponentBits F
  simp [BitVec.toNat_neg, Nat.mod_eq_of_lt (show 1 < 2 ^ F.exponentBits by omega)]

theorem toNat_packedZero (s : Sign) :
    (packedZero F s).toNat =
      (if signBool s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) := by
  rw [packedZero, toNat_packComponents]
  simp


theorem toNat_pack_finite (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    (pack F (.finite s m e hm)).toNat =
      if 2 ^ F.exponentBits ≤ (e + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat + 1 then
        (if signBool s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
          (2 ^ F.exponentBits - 1) * 2 ^ F.mantissaBitsWithoutImplicit
      else if m.log2 + 1 = F.mantissaBits then
        (if signBool s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
          (e + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat % 2 ^ F.exponentBits *
            2 ^ F.mantissaBitsWithoutImplicit + m % 2 ^ F.mantissaBitsWithoutImplicit
      else
        (if signBool s then 1 else 0) * 2 ^ (F.exponentBits + F.mantissaBitsWithoutImplicit) +
          m % 2 ^ F.mantissaBitsWithoutImplicit := by
  simp only [UnpackedFloat.pack]
  split
  · exact toNat_packedInfinity F s
  · split
    · rw [toNat_packComponents]; simp
    · rw [toNat_packComponents]; simp

/-- Packing the result of the final shift: `r` is the rounded significand at quantum `2 ^ T`,
which carries into the next binade when `r = 2 ^ p`. -/
theorem pack_final (s : Sign) (r : Nat) (T : Int)
    (hr : r ≤ 2 ^ (F.mantissaBitsWithoutImplicit + 1)) (hT : F.minExponent ≤ T)
    (hsub : r < 2 ^ F.mantissaBitsWithoutImplicit → T = F.minExponent) :
    (pack F (if h : r / 2 ^ (F.targetExponent (totalExponent r T) - T).toNat = 0 then .zero s
      else .finite s (r / 2 ^ (F.targetExponent (totalExponent r T) - T).toNat)
        (T + (F.targetExponent (totalExponent r T) - T).toNat) (Nat.pos_of_ne_zero h))).toNat =
      (encode (refFinal (x86 F) (signBool s) r T)).toNat := by
  have hmin := minExponent_eq F
  have hemin := x86_emin F
  have hmaxq := x86_maxQuantumExp F
  have hB := one_le_two_pow_exponentBits_sub_one F
  have hE := two_pow_exponentBits F
  have hM := F.hm
  have hbias : (F.exponentBias : Int) = ((2 ^ (F.exponentBits - 1) : Nat) : Int) - 1 := by
    simp only [Float.Model.Format.exponentBias]; omega
  have hpM : 2 ^ (F.mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ F.mantissaBitsWithoutImplicit := by
    rw [Nat.pow_succ]; omega
  have hp : (x86 F).p = F.mantissaBitsWithoutImplicit + 1 := rfl
  simp only [refFinal, hp, x86_fracBits]
  simp only [Float.Model.Format.targetExponent, totalExponent, Float.Model.Format.mantissaBits]
  generalize hBdef : 2 ^ (F.exponentBits - 1) = B at *
  generalize hMdef : 2 ^ F.mantissaBitsWithoutImplicit = P at *
  have hP : 0 < P := hMdef ▸ Nat.two_pow_pos _
  rcases Nat.lt_or_ge r P with hrP | hrP
  · -- subnormal or zero, at the minimum exponent
    have hT' := hsub hrP
    have hlog : r.log2 < F.mantissaBitsWithoutImplicit := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · simp [h0, hM]
      · exact (Nat.log2_lt (by omega)).2 (by omega)
    have hk : (max (↑r.log2 + 1 + T - ↑(1 + F.mantissaBitsWithoutImplicit)) F.minExponent - T).toNat
        = 0 := by omega
    have hr2 : r ≠ 2 ^ (F.mantissaBitsWithoutImplicit + 1) := by omega
    have hov : ¬ (x86 F).maxQuantumExp < T := by omega
    simp only [hk, Nat.pow_zero, Nat.div_one, Int.natCast_zero, Int.add_zero, hr2, ite_false,
      hov, hrP, ite_true]
    rw [toNat_encode_finite F _ (by omega) (by omega)]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [dite_true]
      simp only [UnpackedFloat.pack]
      rw [toNat_packedZero]; simp
    · simp only [hr0, ↓reduceDIte]
      rw [toNat_pack_finite]
      have h1 : ¬ 2 ^ F.exponentBits ≤ (T + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat + 1 := by
        omega
      have h2 : ¬ r.log2 + 1 = F.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits]; omega
      rw [ite_eq_right h1, ite_eq_right h2, hMdef, Nat.mod_eq_of_lt hrP]
      simp
  · rcases Nat.lt_or_eq_of_le hr with hr' | hr'
    · -- a normal number
      have hlog : r.log2 = F.mantissaBitsWithoutImplicit := by
        rw [Nat.log2_eq_iff (by omega), hMdef, Nat.pow_succ, hMdef]; omega
      have hk : (max (↑r.log2 + 1 + T - ↑(1 + F.mantissaBitsWithoutImplicit)) F.minExponent -
          T).toNat = 0 := by omega
      have hr2 : r ≠ 2 ^ (F.mantissaBitsWithoutImplicit + 1) := by omega
      have hr0 : r ≠ 0 := by omega
      simp only [hk, Nat.pow_zero, Nat.div_one, Int.natCast_zero, Int.add_zero, hr2, ite_false,
        hr0, ↓reduceDIte]
      rw [toNat_pack_finite]
      have h2 : r.log2 + 1 = F.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits]; omega
      by_cases hov : (x86 F).maxQuantumExp < T
      · have h1 : 2 ^ F.exponentBits ≤ (T + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat + 1 := by
          omega
        rw [ite_eq_left h1, ite_eq_left hov, toNat_encode_inf]
      · have h1 : ¬ 2 ^ F.exponentBits ≤ (T + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat + 1 := by
          omega
        have hrP' : ¬ r < P := by omega
        rw [ite_eq_right h1, ite_eq_right hov, ite_eq_right hrP', ite_eq_left h2,
          toNat_encode_finite F _ (by omega) (by omega), hMdef]
        have e1 : (T - ((x86 F).emin - ↑F.mantissaBitsWithoutImplicit) + 1).toNat =
            (T + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat := by omega
        rw [e1, Nat.mod_eq_of_lt (by omega)]
        have : r % P = r - P := by
          rw [Nat.mod_eq_sub_mod hrP, Nat.mod_eq_of_lt (by omega)]
        rw [this]
    · -- carry into the next binade
      have hlog : r.log2 = F.mantissaBitsWithoutImplicit + 1 := by
        rw [hr', Nat.log2_two_pow]
      have hk : (max (↑r.log2 + 1 + T - ↑(1 + F.mantissaBitsWithoutImplicit)) F.minExponent -
          T).toNat = 1 := by omega
      have hrd : r / 2 ^ 1 = P := by rw [hr', hpM]; omega
      have hP0 : P ≠ 0 := by omega
      simp only [hk, hrd, hP0, ↓reduceDIte]
      simp only [hr', ite_true]
      rw [toNat_pack_finite]
      have h2 : P.log2 + 1 = F.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits, ← hMdef, Nat.log2_two_pow]; omega
      by_cases hov : (x86 F).maxQuantumExp < T + 1
      · have h1 : 2 ^ F.exponentBits ≤
            (T + ((1 : Nat) : Int) + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat + 1 := by
          omega
        rw [ite_eq_left h1, ite_eq_left hov, toNat_encode_inf]
      · have h1 : ¬ 2 ^ F.exponentBits ≤
            (T + ((1 : Nat) : Int) + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat + 1 := by
          omega
        rw [ite_eq_right h1, ite_eq_right hov, ite_eq_left h2, ite_eq_right (Nat.lt_irrefl P),
          toNat_encode_finite F _ (by omega) (by omega), hMdef]
        have e1 : (T + 1 - ((x86 F).emin - ↑F.mantissaBitsWithoutImplicit) + 1).toNat =
            (T + ((1 : Nat) : Int) + F.exponentBias + F.mantissaBitsWithoutImplicit).toNat := by
          omega
        rw [e1, Nat.mod_eq_of_lt (by omega), Nat.mod_self, Nat.sub_self]


theorem roundDiv_fst_cases (neg : Bool) (N D : Nat) :
    (Ref.roundDiv .nearestEven neg N D).1 = N / D ∨ (Ref.roundDiv .nearestEven neg N D).1 = N / D + 1 := by
  simp only [Ref.roundDiv]
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · split
      · exact .inl rfl
      · exact .inr rfl

theorem four_mul_add_div {t c : Nat} (hc : c < 4) (k : Nat) :
    (4 * t + c) / (2 ^ k * 2 ^ 2) = t / 2 ^ k := by
  rw [Nat.mul_comm (2 ^ k), ← Nat.div_div_eq_div_mul]
  congr 1
  show (4 * t + c) / 4 = t
  omega

/-- **Core rounding is `Ref.round`.** Rounding an extended mantissa `t` at exponent `e` with
accuracy `acc` (`roundWithAccuracy`) gives, as a bit pattern, `Ref.round` to nearest even of the
quarter-unit value `(4 t + c) / 4 · 2 ^ e`, where `c` codes `acc`. The hypothesis says that `e` is
no larger than the exponent the rounding lands on, which is how every core operation calls it. -/
theorem pack_roundWithAccuracy (s : Sign) (t : Nat) (e : Int) (acc : Accuracy)
    (hpos : 4 * t + accCode acc ≠ 0) (he : e ≤ F.targetExponent (totalExponent t e)) :
    (pack F (roundWithAccuracy F s t e acc)).toNat =
      (encode (Ref.round (x86 F) .nearestEven (signBool s) (4 * t + accCode acc) 1 (e - 2)).1).toNat := by
  have hc := accCode_lt acc
  rw [refRound_fst _ _ _ _ _ hpos, quantumExp_eq_targetExponent F hc hpos he, roundWithAccuracy_eq]
  simp only []
  have hmin := minExponent_eq F
  have hM := F.hm
  have hTmin : F.minExponent ≤ F.targetExponent (totalExponent t e) := by
    simp only [Float.Model.Format.targetExponent]; omega
  generalize hTdef : F.targetExponent (totalExponent t e) = T at he hTmin
  have heT : e + ((T - e).toNat : Int) = T := by omega
  rw [heT]
  have hsc : Ref.scale (4 * t + accCode acc) 1 (e - 2 - T) =
      (4 * t + accCode acc, 2 ^ (T - e).toNat * 2 ^ 2) := by
    rw [Fast.scale_eq]
    have : (e - 2 - T).toNat = 0 := by omega
    rw [this, ← Nat.pow_add]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    congr 2; omega
  rw [hsc]
  -- the bounds on the rounded significand
  have hdiv := four_mul_add_div (t := t) hc (T - e).toNat
  have hcases := roundDiv_fst_cases (signBool s) (4 * t + accCode acc) (2 ^ (T - e).toNat * 2 ^ 2)
  rw [hdiv] at hcases
  generalize (Ref.roundDiv .nearestEven (signBool s) (4 * t + accCode acc)
    (2 ^ (T - e).toNat * 2 ^ 2)).1 = r at hcases ⊢
  have hT' := hTdef
  simp only [Float.Model.Format.targetExponent, totalExponent, Float.Model.Format.mantissaBits]
    at hT'
  apply pack_final F s r T _ hTmin
  · intro hr
    false_or_by_contra
    rename_i hne
    have hT2 : T = (t.log2 : Int) + e - F.mantissaBitsWithoutImplicit := by omega
    have ht0 : t ≠ 0 := by
      rintro rfl; simp at hT2; omega
    have hk : (T - e).toNat + F.mantissaBitsWithoutImplicit = t.log2 := by omega
    have h1 : 2 ^ F.mantissaBitsWithoutImplicit ≤ t / 2 ^ (T - e).toNat := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm, hk]
      exact Nat.log2_self_le ht0
    omega
  · have hk : t.log2 + 1 ≤ (T - e).toNat + (F.mantissaBitsWithoutImplicit + 1) := by omega
    have h1 : t / 2 ^ (T - e).toNat < 2 ^ (F.mantissaBitsWithoutImplicit + 1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm]
      exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hk)
    omega

end AsmExternal.FloatBridge
