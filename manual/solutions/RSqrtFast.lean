/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import MathlibFloat
import Mathlib.Analysis.Real.Sqrt
import Challenge.ContractReal
import Kraken.Tactics
import Kraken.X64.Parser
import X86Float

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly. -/

/-! # The solution

The routine (`rsqrt_prog` below) is

```
  z = bits⁻¹ (0xdf0b3a00 - bits(x') / 2) = -y₀   (the guess 0x5f0b3a00 - bits(x')/2, negated
                                                  through the sign bit)
  y = (x' z z - A) z = y₀ (A - x' y₀²),           A = 0x3ff20c00 = 15491/8192
```

where `x' = maxss(x, 2⁻¹²⁶)`. The clamp makes every NaN, negative, zero or subnormal input into
`2⁻¹²⁶`, so the output never depends on a NaN payload and is never a NaN (`+∞` gives `-∞`). The
model, `rsqrt_prototype`, is the same sequence of `X86Float` operations on the bits, so `rsqrt_spec`
is symbolic execution.

The accuracy proof (`rsqrt_accurate`) has three parts:
* **The guess** (`guess`): with `s₀ = x y₀²`, on each of the three affine pieces of the guess
  `s₀ = X Y² 2ᴷ` with `X = 2²³ + F`, `Y = C - ⌊F/2⌋`, and `0.58 ≤ s₀ ≤ 0.68` is checked by the
  kernel on 128 cells per piece, using that `X` increases and `Y` decreases (`cellOk`).
* **The Newton step** (`chain`): with `t ≈ s₀` the computed `x y₀²`, the result satisfies
  `y² x ≈ t (A - t)²`; this cubic is above its chord on `[0.5799, 0.6801]` (`E_lower`) and at most
  `4A³/27` (`E_upper`).
* **The rounding** (`round_rel`): each of the four operations is in the normal range, where
  round-to-nearest has relative error at most `2⁻²⁴` (`X86Float.round_error_normal_nearest`).
The exact (unrounded) relative error of this routine is at most `0.000883`; the bound is
`ε = 0.00176`. -/

namespace RSqrtProof

open X86Float RatPow

/-- The Newton constant `A = 0x3ff20c00`. -/
local notation "A" => (15491 / 8192 : Rat)
/-- The unit roundoff of binary32, `2⁻²⁴`. -/
local notation "u" => (1 / 16777216 : Rat)
local notation "ε" => (176 / 100000 : Rat)
local notation "fmt" => Format.binary32
/-- The clamp of `maxss`: the smallest positive normal, `2⁻¹²⁶`. -/
local notation "c₀" => (0x00800000#32 : BitVec 32)

/-! ## Rational inequalities -/

theorem mul_le_mul' {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a ≤ b) (h2 : c ≤ d) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc)
    (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1))

theorem sq_nonneg' (x : Rat) : 0 ≤ x ^ 2 := by
  rw [show x ^ 2 = x * x by grind]
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have : 0 ≤ -x := by grind
    have := Rat.mul_nonneg this this
    grind

theorem abs_le' {x c : Rat} (h : x.abs ≤ c) : -c ≤ x ∧ x ≤ c := by
  constructor <;> grind [Rat.abs]

theorem abs_of_pos' {x : Rat} (h : 0 < x) : x.abs = x := by grind [Rat.abs]
theorem abs_of_neg' {x : Rat} (h : x < 0) : x.abs = -x := by grind [Rat.abs]

/-- On `[a, b]`, below the third root `2B - a - b`, the cubic `σ (B - σ)²` lies above its chord,
so above the smaller of its values at the ends. -/
theorem E_lower {B a b σ m : Rat} (h1 : a ≤ σ) (h2 : σ ≤ b) (hc : σ ≤ 2 * B - a - b)
    (hab : a < b) (ha : m ≤ a * (B - a) ^ 2) (hb : m ≤ b * (B - b) ^ 2) :
    m ≤ σ * (B - σ) ^ 2 := by
  have hid : (b - a) * (σ * (B - σ) ^ 2) - (a * (B - a) ^ 2) * (b - σ) - (b * (B - b) ^ 2) * (σ - a)
      = (b - a) * (σ - a) * (b - σ) * (2 * B - a - b - σ) := by grind
  have hp : 0 ≤ (b - a) * (σ - a) * (b - σ) * (2 * B - a - b - σ) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)) (by grind)
  have e1 : m * (b - σ) ≤ (a * (B - a) ^ 2) * (b - σ) := Rat.mul_le_mul_of_nonneg_right ha (by grind)
  have e2 : m * (σ - a) ≤ (b * (B - b) ^ 2) * (σ - a) := Rat.mul_le_mul_of_nonneg_right hb (by grind)
  have : (b - a) * m ≤ (b - a) * (σ * (B - σ) ^ 2) := by grind
  exact Rat.le_of_mul_le_mul_left this (by grind)

/-- The maximum of `σ (B - σ)²` on `[0, 4B/3]` is `4B³/27`, at `σ = B/3`. -/
theorem E_upper {B σ : Rat} (h1 : σ ≤ 4 * B / 3) : σ * (B - σ) ^ 2 ≤ 4 * B ^ 3 / 27 := by
  have hid : 4 * B ^ 3 / 27 - σ * (B - σ) ^ 2 = (4 * B / 3 - σ) * (σ - B / 3) ^ 2 := by grind
  have : 0 ≤ (4 * B / 3 - σ) * (σ - B / 3) ^ 2 := Rat.mul_nonneg (by grind) (sq_nonneg' _)
  grind


/-! ## The Newton step with four roundings -/


/-- The Newton step with four roundings, each of relative error at most `u`, from an initial
guess `y` with `v y² ∈ [0.58, 0.68]`. -/
theorem chain {v y r1 t d o : Rat} (hv : 0 < v) (hy : 0 < y)
    (hs1 : 58 / 100 ≤ v * y * y) (hs2 : v * y * y ≤ 68 / 100)
    (h1 : (r1 - v * -y).abs ≤ (v * -y).abs * u)
    (h2 : (t - r1 * -y).abs ≤ (r1 * -y).abs * u)
    (h3 : (d - (t - A)).abs ≤ (t - A).abs * u)
    (h4 : (o - d * -y).abs ≤ (d * -y).abs * u) :
    0 < o ∧ (1 - ε) ^ 2 ≤ o ^ 2 * v ∧ o ^ 2 * v ≤ (1 + ε) ^ 2 := by
  have ha : 0 < v * y := Rat.mul_pos hv hy
  -- the first product, `v · (-y) = -a`
  have e1 : (v * -y).abs = v * y := by
    rw [show v * -y = -(v * y) by grind, abs_of_neg' (by grind)]; grind
  rw [e1] at h1
  have h1' := abs_le' h1
  -- the second, `r1 · (-y) = P y` with `P = -r1`
  have hP1 : v * y * (1 - u) * y ≤ -r1 * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have hP2 : -r1 * y ≤ v * y * (1 + u) * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have hPy : 0 < -r1 * y := by
    have := Rat.mul_pos ha hy; grind
  have e2 : (r1 * -y).abs = -r1 * y := by rw [show r1 * -y = -r1 * y by grind, abs_of_pos' hPy]
  rw [e2] at h2
  have h2' := abs_le' h2
  have ht1 : v * y * y * (1 - u) * (1 - u) ≤ t := by grind
  have ht2 : t ≤ v * y * y * (1 + u) * (1 + u) := by grind
  -- the subtraction, `t - A = -w`
  have hw : 0 < A - t := by grind
  have e3 : (t - A).abs = A - t := by rw [abs_of_neg' (show t - A < 0 by grind)]; grind
  rw [e3] at h3
  have h3' := abs_le' h3
  -- the last product, `d · (-y) = D y` with `D = -d`
  have hD1 : (A - t) * (1 - u) * y ≤ -d * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have hD2 : -d * y ≤ (A - t) * (1 + u) * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have hDy : 0 < -d * y := by
    have := Rat.mul_pos (Rat.mul_pos hw (show (0 : Rat) < 1 - u by grind)) hy; grind
  have e4 : (d * -y).abs = -d * y := by rw [show d * -y = -d * y by grind, abs_of_pos' hDy]
  rw [e4] at h4
  have h4' := abs_le' h4
  have hL : 0 < (A - t) * y * (1 - u) ^ 2 := Rat.mul_pos (Rat.mul_pos hw hy) (by grind)
  have ho1 : (A - t) * y * (1 - u) ^ 2 ≤ o := by grind
  have ho2 : o ≤ (A - t) * y * (1 + u) ^ 2 := by grind
  have hoo1 := mul_le_mul' (Rat.le_of_lt hL) (Rat.le_of_lt hL) ho1 ho1
  have hoo2 := mul_le_mul' (by grind) (by grind) ho2 ho2
  have hv1 := Rat.mul_le_mul_of_nonneg_right hoo1 (Rat.le_of_lt hv)
  have hv2 := Rat.mul_le_mul_of_nonneg_right hoo2 (Rat.le_of_lt hv)
  have hww : 0 ≤ (A - t) * (A - t) := Rat.mul_nonneg (by grind) (by grind)
  have hs3 := Rat.mul_le_mul_of_nonneg_left ht2 hww
  have hs4 := Rat.mul_le_mul_of_nonneg_left ht1 hww
  have hE1 : 623 / 625 ≤ t * (A - t) ^ 2 :=
    E_lower (a := 5799 / 10000) (b := 6801 / 10000) (by grind) (by grind) (by grind) (by grind)
      (by decide +kernel) (by decide +kernel)
  have hE2 : t * (A - t) ^ 2 ≤ 4 * A ^ 3 / 27 := E_upper (by grind)
  have hA3 : 4 * A ^ 3 / 27 * (1 + u) ^ 4 ≤ (1 + ε) ^ 2 * (1 - u) ^ 2 := by
    decide +kernel
  have hlo : (1 - ε) ^ 2 * (1 + u) ^ 2 ≤ 623 / 625 * (1 - u) ^ 4 := by
    decide +kernel
  refine ⟨by grind, ?_, ?_⟩
  · grind
  · grind


/-! ## Rounding in the normal range -/

section
open X86Float.Grid


/-- Round to nearest in the normal range, without overflow: relative error at most `2⁻²⁴`. -/
theorem round_rel {q : Rat} (hq : q ≠ 0) (h1 : (2 : Rat) ^ (-126 : Int) ≤ q.abs)
    (h2 : q.abs ≤ (2 : Rat) ^ (127 : Int)) :
    ∃ r, (round fmt .nearestEven q).1.toRat? = some r ∧ (r - q).abs ≤ q.abs * u := by
  have hf := Format.binary32_wf
  have ha := abs_pos_of_ne hq
  have hn : Format.binary32.emin ≤ Rat'.log2 q.abs := le_log2_of_pow_le ha h1
  have hm : rmag fmt .nearestEven (decide (q < 0)) q.abs ≤ Format.binary32.maxFiniteRat := by
    have e := rmag_of_onGrid hf (pow_pos 127) (pow_onGrid hf (E := 127) (by decide))
      .nearestEven (decide (q < 0))
    have := rmag_mono hf .nearestEven (decide (q < 0)) ha h2
    rw [e] at this
    exact Rat.le_trans this (pow_emax_le_maxFiniteRat hf)
  obtain ⟨-, -, -, -, -, -, ho, -⟩ := (round_cases hf .nearestEven hq).2 hm
  obtain ⟨r, hr, e1, e2⟩ := round_error_normal_nearest hf (Or.inl rfl) hq hn ho
  refine ⟨r, hr, Rat.le_trans e1 ?_⟩
  rw [show (2 : Rat) ^ (-((Format.binary32.p : Nat) : Int)) = u by decide +kernel] at e2
  exact e2

theorem isFinite_of_toRat? {a : Bits fmt} {va : Rat} (h : a.toRat? = some va) :
    a.isFinite = true ∧ (decode a).rat = va := by
  unfold Bits.toRat? at h
  unfold Bits.isFinite Value.rat
  rw [h]
  revert h
  cases decode a <;> simp [Value.toRat?, Value.isFinite]

theorem toRat?_encode_round (q : Rat) :
    Bits.toRat? (f := fmt) (encode (round fmt .nearestEven q).1) =
      (round fmt .nearestEven q).1.toRat? := by
  unfold Bits.toRat?
  rw [decode_encode (round_valid Format.binary32_wf _ _)]

theorem finite_fst_of_ne {q : Rat} (hq : q ≠ 0) (s : Bool) :
    (Spec.finite fmt .nearestEven q s).1 = encode (round fmt .nearestEven q).1 := by
  simp [Spec.finite, hq, roundBits]

/-- `mulss` in the normal range. -/
theorem mul_rel {a b : BitVec 32} {va vb : Rat} (ha : F32.toRat? a = some va)
    (hb : F32.toRat? b = some vb) (hq : va * vb ≠ 0)
    (h1 : (2 : Rat) ^ (-126 : Int) ≤ (va * vb).abs) (h2 : (va * vb).abs ≤ (2 : Rat) ^ (127 : Int)) :
    ∃ r, F32.toRat? (F32.mul a b) = some r ∧ (r - va * vb).abs ≤ (va * vb).abs * u := by
  obtain ⟨fa, ra⟩ := isFinite_of_toRat? ha
  obtain ⟨fb, rb⟩ := isFinite_of_toRat? hb
  have e : F32.mul a b = encode (round fmt .nearestEven (va * vb)).1 := by
    show (Spec.mul fmt .nearestEven a b).1 = _
    rw [Spec.mul_finite fa fb, ra, rb, finite_fst_of_ne hq]
  obtain ⟨r, hr, he⟩ := round_rel hq h1 h2
  exact ⟨r, by unfold F32.toRat?; rw [e, toRat?_encode_round, hr], he⟩

/-- `subss` in the normal range. -/
theorem sub_rel {a b : BitVec 32} {va vb : Rat} (ha : F32.toRat? a = some va)
    (hb : F32.toRat? b = some vb) (hq : va - vb ≠ 0)
    (h1 : (2 : Rat) ^ (-126 : Int) ≤ (va - vb).abs) (h2 : (va - vb).abs ≤ (2 : Rat) ^ (127 : Int)) :
    ∃ r, F32.toRat? (F32.sub a b) = some r ∧ (r - (va - vb)).abs ≤ (va - vb).abs * u := by
  obtain ⟨fa, ra⟩ := isFinite_of_toRat? ha
  obtain ⟨fb, rb⟩ := isFinite_of_toRat? hb
  have e : F32.sub a b = encode (round fmt .nearestEven (va - vb)).1 := by
    show (Spec.sub fmt .nearestEven a b).1 = _
    rw [Spec.sub_finite fa fb, ra, rb, finite_fst_of_ne hq]
  obtain ⟨r, hr, he⟩ := round_rel hq h1 h2
  exact ⟨r, by unfold F32.toRat?; rw [e, toRat?_encode_round, hr], he⟩


end

/-! ## Values of encodings -/

theorem decode_eq (b : BitVec 32) :
    decode (f := Format.binary32) b =
      if b.toNat / 8388608 % 256 = 255 then
        (if b.toNat % 8388608 = 0 then .inf (b.toNat / 2147483648 % 2 == 1)
         else .nan (b.toNat / 2147483648 % 2 == 1) (b.toNat % 8388608))
      else .finite (b.toNat / 2147483648 % 2 == 1) (b.toNat / 8388608 % 256) (b.toNat % 8388608) :=
  rfl

/-- The value of a normal binary32 encoding with sign `s`, exponent field `e` and fraction `F`. -/
theorem toRat?_normal {b : BitVec 32} {s : Bool} {e F : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 254)
    (hF : F < 2 ^ 23) (hb : b.toNat = (if s then 2 ^ 31 else 0) + e * 2 ^ 23 + F) :
    F32.toRat? b = some ((if s then -1 else 1) * ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150)) := by
  have h1 : b.toNat / 8388608 % 256 = e := by cases s <;> simp at hb <;> lia
  have h2 : b.toNat % 8388608 = F := by cases s <;> simp at hb <;> lia
  have h3 : (b.toNat / 2147483648 % 2 == 1) = s := by cases s <;> simp at hb ⊢ <;> lia
  unfold F32.toRat? Bits.toRat?
  rw [decode_eq, h1, h2, h3]
  simp only [show ¬ e = 255 by lia, ↓reduceIte]
  simp only [Value.toRat?, Value.sig, Value.qexp, show ¬ e = 0 by lia, ↓reduceIte, Value.signRat]
  have hq : ((max e 1 : Nat) : Int) - (F32.fmt.bias : Nat) - (F32.fmt.fracBits : Nat) = e - 150 := by
    show ((max e 1 : Nat) : Int) - 127 - 23 = e - 150
    lia
  rw [hq]
  congr 3


theorem mkRat_pow (a : Int) (k : Nat) : mkRat a (2 ^ k) = (a : Rat) * 2 ^ (-(k : Int)) := by
  rw [Rat.mkRat_eq_div, Rat.zpow_neg, Rat.zpow_natCast, Rat.div_def]
  push_cast; rfl

/-- `Challenge`'s exact value of a `Float32` is the value `X86Float` decodes from its bits. -/
theorem toRat?_bridge (x : Float32) : x.toRat? = F32.toRat? x.toBits.toBitVec := by
  unfold Float32.toRat? Float32.expField Float32.fracField Float32.signField Challenge.finiteValue
  unfold F32.toRat? Bits.toRat?
  rw [decode_eq]
  have hn : x.toBits.toBitVec.toNat = x.toBits.toNat := rfl
  have hlt : x.toBits.toNat < 2 ^ 32 := x.toBits.toBitVec.isLt
  rw [hn]
  generalize x.toBits.toNat = n at *
  simp only [show (2 : Nat) ^ 23 = 8388608 from rfl, show (2 : Nat) ^ 8 = 256 from rfl]
  by_cases he : n / 8388608 % 256 = 255
  · simp only [he, ↓reduceIte]; split <;> rfl
  · simp only [he, ↓reduceIte, Value.toRat?, Value.sig, Value.qexp, Value.signRat]
    have hs : decide (2 ^ 31 ≤ n) = (n / 2147483648 % 2 == 1) := by
      by_cases h : 2 ^ 31 ≤ n
      · rw [decide_eq_true h]; exact (beq_iff_eq.mpr (by lia)).symm
      · rw [decide_eq_false h]; exact (beq_eq_false_iff_ne.mpr (by lia)).symm
    rw [hs]
    congr 1
    generalize (n / 2147483648 % 2 == 1) = s
    have hlt' : n / 8388608 % 256 < 255 := by lia
    generalize n / 8388608 % 256 = e at *
    generalize n % 8388608 = F
    have hv : (if e = 0 then mkRat (F : Int) (2 ^ 149)
        else mkRat ((2 ^ 23 + (F : Int)) * 2 ^ e) (2 ^ 150)) =
        ((if e = 0 then F else 2 ^ F32.fmt.fracBits + F : Nat) : Rat) *
          2 ^ (((max e 1 : Nat) : Int) - (F32.fmt.bias : Nat) - (F32.fmt.fracBits : Nat)) := by
      by_cases h0 : e = 0
      · subst h0
        simp only [↓reduceIte, mkRat_pow]
        rfl
      · simp only [h0, ↓reduceIte, mkRat_pow]
        have : (((max e 1 : Nat) : Int) - (F32.fmt.bias : Nat) - (F32.fmt.fracBits : Nat))
            = (e : Int) + (-(150 : Nat) : Int) := by
          show ((max e 1 : Nat) : Int) - 127 - 23 = _
          lia
        rw [this, RatPow.two_zpow_add, Rat.zpow_natCast, ← Rat.mul_assoc]
        push_cast
        rfl
    rw [hv, Rat.mul_assoc]
    cases s
    · simp
    · simp; grind


/-! ## The initial guess -/

/-- One cell of the subdivision: on `F ∈ [a, b]`, the cell `i` of width `2^16` clipped to
`[lo, hi]`, the bounds `58 S ≤ 100 X Y² ≤ 68 S` hold at the worst corners, where
`X = 2^23 + F` increases and `Y = C - ⌊F/2⌋` decreases. -/
def cellOk (C S lo hi i : Nat) : Bool :=
  let a := max lo (i * 65536)
  let b := min hi (i * 65536 + 65535)
  decide (b < a) ||
    (decide (58 * S ≤ 100 * ((2 ^ 23 + a) * (C - b / 2) * (C - b / 2))) &&
      decide (100 * ((2 ^ 23 + b) * (C - a / 2) * (C - a / 2)) ≤ 68 * S))

def allCells (C S lo hi : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => cellOk C S lo hi n && allCells C S lo hi n

theorem allCells_spec {C S lo hi n : Nat} (h : allCells C S lo hi n = true) :
    ∀ i < n, cellOk C S lo hi i = true := by
  induction n with
  | zero => intro i hi; lia
  | succ n ih =>
    simp only [allCells, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · exact ih h.2 i h'
    · subst h'; exact h.1

theorem bound_of_cells {C S lo hi : Nat} (h : allCells C S lo hi 128 = true) {F : Nat}
    (h1 : lo ≤ F) (h2 : F ≤ hi) (h3 : F < 2 ^ 23) :
    58 * S ≤ 100 * ((2 ^ 23 + F) * (C - F / 2) * (C - F / 2)) ∧
      100 * ((2 ^ 23 + F) * (C - F / 2) * (C - F / 2)) ≤ 68 * S := by
  have hc := allCells_spec h (F / 65536) (by lia)
  simp only [cellOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | ⟨hl, hu⟩
  · lia
  have ha : max lo (F / 65536 * 65536) ≤ F := by lia
  have hb : F ≤ min hi (F / 65536 * 65536 + 65535) := by lia
  generalize max lo (F / 65536 * 65536) = a at *
  generalize min hi (F / 65536 * 65536 + 65535) = b at *
  have hY1 : C - b / 2 ≤ C - F / 2 := Nat.sub_le_sub_left (Nat.div_le_div_right hb) _
  have hY2 : C - F / 2 ≤ C - a / 2 := Nat.sub_le_sub_left (Nat.div_le_div_right ha) _
  have hX1 : 2 ^ 23 + a ≤ 2 ^ 23 + F := by lia
  have hX2 : 2 ^ 23 + F ≤ 2 ^ 23 + b := by lia
  constructor
  · refine Nat.le_trans hl (Nat.mul_le_mul_left _ ?_)
    exact Nat.mul_le_mul (Nat.mul_le_mul hX1 hY1) hY1
  · refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) hu
    exact Nat.mul_le_mul (Nat.mul_le_mul hX2 hY2) hY2

/-! The three affine pieces of the initial guess `0x5f0b3a00 - ⌊b/2⌋`. With `e = 2j + p`:
* `p = 0`, `⌊F/2⌋ ≤ 0x0b3a00`: `Y = 2^23 + 0x0b3a00 - ⌊F/2⌋`, `s₀ = X Y² 2⁻⁷⁰`;
* `p = 0`, `⌊F/2⌋ > 0x0b3a00` (a borrow): `Y = 2^24 + 0x0b3a00 - ⌊F/2⌋`, `s₀ = X Y² 2⁻⁷²`;
* `p = 1` (always a borrow): `Y = 2^24 - 2^22 + 0x0b3a00 - ⌊F/2⌋`, `s₀ = X Y² 2⁻⁷¹`. -/

theorem cells0 : allCells (2 ^ 23 + 735744) (2 ^ 70) 0 1471489 128 = true := by decide +kernel
theorem cells1 : allCells (2 ^ 24 + 735744) (2 ^ 72) 1471490 (2 ^ 23 - 1) 128 = true := by
  decide +kernel
theorem cells2 : allCells (2 ^ 24 - 2 ^ 22 + 735744) (2 ^ 71) 0 (2 ^ 23 - 1) 128 = true := by
  decide +kernel


theorem neg_one_mul_mul (a b : Rat) : -1 * a * b = -(a * b) := by grind

theorem scaled {X Y K : Nat} {a c : Int} (hK : a + c + c = -(K : Int))
    (L : 58 * 2 ^ K ≤ 100 * (X * Y * Y)) (U : 100 * (X * Y * Y) ≤ 68 * 2 ^ K) :
    58 / 100 ≤ (X : Rat) * 2 ^ a * ((Y : Rat) * 2 ^ c) * ((Y : Rat) * 2 ^ c) ∧
      (X : Rat) * 2 ^ a * ((Y : Rat) * 2 ^ c) * ((Y : Rat) * 2 ^ c) ≤ 68 / 100 := by
  have e1 : (X : Rat) * 2 ^ a * ((Y : Rat) * 2 ^ c) * ((Y : Rat) * 2 ^ c) =
      ((X * Y * Y : Nat) : Rat) * 2 ^ (a + c + c) := by
    rw [RatPow.two_zpow_add, RatPow.two_zpow_add]; push_cast; grind
  have e2 : (2 : Rat) ^ (a + c + c) * ((2 ^ K : Nat) : Rat) = 1 := by
    rw [hK, ← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add, Int.add_left_neg]; rfl
  rw [e1]
  generalize (2 : Rat) ^ (a + c + c) = w at *
  have hN : (0 : Rat) < ((2 ^ K : Nat) : Rat) := by
    have := Nat.two_pow_pos K; exact_mod_cast this
  have L' : (58 : Rat) * ((2 ^ K : Nat) : Rat) ≤ 100 * ((X * Y * Y : Nat) : Rat) := by exact_mod_cast L
  have U' : (100 : Rat) * ((X * Y * Y : Nat) : Rat) ≤ 68 * ((2 ^ K : Nat) : Rat) := by exact_mod_cast U
  generalize ((2 ^ K : Nat) : Rat) = N at *
  generalize ((X * Y * Y : Nat) : Rat) = P at *
  have e3 : P * w * N = P := by rw [Rat.mul_assoc, e2, Rat.mul_one]
  constructor
  · false_or_by_contra
    rename_i h
    have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp h) hN
    rw [e3] at this
    grind
  · false_or_by_contra
    rename_i h
    have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp h) hN
    rw [e3] at this
    grind

/-- The initial guess `z = 0xdf0b3a00 - (b >>> 1)` is `-y` with `v y² ∈ [0.58, 0.68]`. -/
theorem guess {b : BitVec 32} {e F : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 254) (hF : F < 2 ^ 23)
    (hb : b.toNat = e * 2 ^ 23 + F) :
    ∃ y : Rat, F32.toRat? (0xdf0b3a00#32 - (b >>> 1)) = some (-y) ∧ 0 < y ∧
      (2 : Rat) ^ (-65 : Int) ≤ y ∧ y ≤ 2 ^ (63 : Int) ∧
      58 / 100 ≤ ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) * y * y ∧
      ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) * y * y ≤ 68 / 100 := by
  have hz : (0xdf0b3a00#32 - (b >>> 1)).toNat =
      2 ^ 31 + (0x5f0b3a00 - b.toNat / 2) / 2 ^ 23 * 2 ^ 23 + (0x5f0b3a00 - b.toNat / 2) % 2 ^ 23 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    lia
  generalize hg : 0x5f0b3a00 - b.toNat / 2 = g at hz
  have hge1 : 62 ≤ g / 2 ^ 23 := by lia
  have hge2 : g / 2 ^ 23 ≤ 189 := by lia
  have hv := toRat?_normal (b := 0xdf0b3a00#32 - (b >>> 1)) (s := true) (e := g / 2 ^ 23) (F := g % 2 ^ 23) (by lia) (by lia)
    (Nat.mod_lt g (Nat.two_pow_pos 23)) (by simp only [↓reduceIte]; exact hz)
  refine ⟨((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) * 2 ^ (((g / 2 ^ 23 : Nat) : Int) - 150),
    hv.trans (by simp only [↓reduceIte]; exact congrArg some (neg_one_mul_mul _ _)),
    ?_, ?_, ?_, ?_⟩
  · exact Rat.mul_pos (Rat.natCast_pos.mpr (by lia)) (RatPow.two_zpow_pos _)
  · have h1 : ((2 ^ 23 : Nat) : Rat) ≤ ((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (RatPow.two_zpow_pos
      (((g / 2 ^ 23 : Nat) : Int) - 150)))
    refine Rat.le_trans ?_ h2
    rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add]
    exact RatPow.two_zpow_le (by lia)
  · have h1 : ((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) ≤ ((2 ^ 24 : Nat) : Rat) := by
      exact_mod_cast (show 2 ^ 23 + g % 2 ^ 23 ≤ 2 ^ 24 by lia)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (RatPow.two_zpow_pos
      (((g / 2 ^ 23 : Nat) : Int) - 150)))
    refine Rat.le_trans h2 ?_
    rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add]
    exact RatPow.two_zpow_le (by lia)
  · -- the three pieces
    have key : ∀ (C K : Nat), 2 ^ 23 + g % 2 ^ 23 = C - F / 2 →
        ((e : Int) - 150) + (((g / 2 ^ 23 : Nat) : Int) - 150) + (((g / 2 ^ 23 : Nat) : Int) - 150) = -(K : Int) →
        58 * 2 ^ K ≤ 100 * ((2 ^ 23 + F) * (C - F / 2) * (C - F / 2)) →
        100 * ((2 ^ 23 + F) * (C - F / 2) * (C - F / 2)) ≤ 68 * 2 ^ K →
        58 / 100 ≤ ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) *
            (((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) * 2 ^ (((g / 2 ^ 23 : Nat) : Int) - 150)) *
            (((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) * 2 ^ (((g / 2 ^ 23 : Nat) : Int) - 150)) ∧
          ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) *
            (((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) * 2 ^ (((g / 2 ^ 23 : Nat) : Int) - 150)) *
            (((2 ^ 23 + g % 2 ^ 23 : Nat) : Rat) * 2 ^ (((g / 2 ^ 23 : Nat) : Int) - 150)) ≤ 68 / 100 := by
      intro C K hY hK L U
      rw [hY]
      exact scaled hK L U
    by_cases hp : e % 2 = 1
    · exact key (2 ^ 24 - 2 ^ 22 + 735744) 71 (by lia) (by lia)
        (bound_of_cells cells2 (Nat.zero_le _) (by lia) hF).1
        (bound_of_cells cells2 (Nat.zero_le _) (by lia) hF).2
    · by_cases hB : F / 2 ≤ 735744
      · exact key (2 ^ 23 + 735744) 70 (by lia) (by lia)
          (bound_of_cells cells0 (Nat.zero_le _) (by lia) hF).1
          (bound_of_cells cells0 (Nat.zero_le _) (by lia) hF).2
      · exact key (2 ^ 24 + 735744) 72 (by lia) (by lia)
          (bound_of_cells cells1 (by lia) (by lia) hF).1
          (bound_of_cells cells1 (by lia) (by lia) hF).2


/-! ## The operands stay in the normal range -/

theorem p126 : (2 : Rat) ^ (-126 : Int) = 1 / 85070591730234615865843651857942052864 := by
  decide +kernel
theorem p127 : (2 : Rat) ^ (127 : Int) = 170141183460469231731687303715884105728 := by
  decide +kernel
theorem p65 : (2 : Rat) ^ (-65 : Int) = 1 / 36893488147419103232 := by decide +kernel
theorem p63 : (2 : Rat) ^ (63 : Int) = 9223372036854775808 := by decide +kernel
theorem p128 : (2 : Rat) ^ (128 : Int) = 340282366920938463463374607431768211456 := by
  decide +kernel

theorem sq_lower {a L : Rat} (ha : 0 < a) (h : L * L ≤ a * a) : L ≤ a := by
  false_or_by_contra
  rename_i h'
  have h' := Rat.not_le.mp h'
  have e1 := Rat.mul_lt_mul_of_pos_right h' ha
  have e2 := Rat.mul_lt_mul_of_pos_left h' (show 0 < L by grind)
  grind

theorem sq_upper {a U : Rat} (hU : 0 < U) (h : a * a ≤ U * U) : a ≤ U := by
  false_or_by_contra
  rename_i h'
  have h' := Rat.not_le.mp h'
  have e1 := Rat.mul_lt_mul_of_pos_right h' hU
  have e2 := Rat.mul_lt_mul_of_pos_left h' (show 0 < a by grind)
  grind

/-- The first product `v · (-y)` is in the normal range. -/
theorem range1 {v y : Rat} (hv : 0 < v) (hy : 0 < y) (hv1 : (2 : Rat) ^ (-126 : Int) ≤ v)
    (hv2 : v ≤ 2 ^ (128 : Int)) (hs1 : 58 / 100 ≤ v * y * y) (hs2 : v * y * y ≤ 68 / 100) :
    v * -y ≠ 0 ∧ (2 : Rat) ^ (-126 : Int) ≤ (v * -y).abs ∧ (v * -y).abs ≤ 2 ^ (127 : Int) := by
  have ha : 0 < v * y := Rat.mul_pos hv hy
  have e1 : (v * -y).abs = v * y := by
    rw [show v * -y = -(v * y) by grind, abs_of_neg' (by grind)]; grind
  rw [e1]
  rw [p126] at hv1 ⊢
  rw [p128] at hv2
  rw [p127]
  have hsq : v * y * (v * y) = v * y * y * v := by grind
  have l1 := Rat.mul_le_mul_of_nonneg_right hs1 (Rat.le_of_lt hv)
  have l2 := Rat.mul_le_mul_of_nonneg_right hs2 (Rat.le_of_lt hv)
  refine ⟨by grind, sq_lower ha (by grind), sq_upper (by grind) (by grind)⟩

/-- After the first rounding, the second product is in `[1/2, 1]`. -/
theorem range2 {v y r1 : Rat} (hv : 0 < v) (hy : 0 < y)
    (hs1 : 58 / 100 ≤ v * y * y) (hs2 : v * y * y ≤ 68 / 100)
    (h1 : (r1 - v * -y).abs ≤ (v * -y).abs * u) :
    1 / 2 ≤ r1 * -y ∧ r1 * -y ≤ 1 := by
  have ha : 0 < v * y := Rat.mul_pos hv hy
  have e1 : (v * -y).abs = v * y := by
    rw [show v * -y = -(v * y) by grind, abs_of_neg' (by grind)]; grind
  rw [e1] at h1
  have h1' := abs_le' h1
  have hP1 : v * y * (1 - u) * y ≤ -r1 * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have hP2 : -r1 * y ≤ v * y * (1 + u) * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  grind

theorem normal_of_bounds {q lo hi : Rat} (h1 : lo ≤ q.abs) (h2 : q.abs ≤ hi)
    (hlo : (2 : Rat) ^ (-126 : Int) ≤ lo) (hhi : hi ≤ 2 ^ (127 : Int)) (hlo0 : 0 < lo) :
    q ≠ 0 ∧ (2 : Rat) ^ (-126 : Int) ≤ q.abs ∧ q.abs ≤ 2 ^ (127 : Int) :=
  ⟨fun h => by subst h; simp [Rat.abs] at h1; grind, Rat.le_trans hlo h1, Rat.le_trans h2 hhi⟩

/-- The rounded product lands in `[0.49, 1.01]`, so `t - A` is in `[-2, -1/2]`. -/
theorem range3 {q t : Rat} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) (h2 : (t - q).abs ≤ q.abs * u) :
    t - A < 0 ∧ 1 / 2 ≤ (t - A).abs ∧ (t - A).abs ≤ 2 := by
  rw [abs_of_pos' (show 0 < q by grind)] at h2
  have := abs_le' h2
  have e : (t - A).abs = A - t := by rw [abs_of_neg' (show t - A < 0 by grind)]; grind
  rw [e]
  refine ⟨by grind, by grind, by grind⟩

theorem normal_half_two {q : Rat} (h1 : 1 / 2 ≤ q.abs) (h2 : q.abs ≤ 2) :
    q ≠ 0 ∧ (2 : Rat) ^ (-126 : Int) ≤ q.abs ∧ q.abs ≤ 2 ^ (127 : Int) := by
  refine normal_of_bounds (lo := 1 / 2) (hi := 2) h1 h2 ?_ ?_ (by grind)
  · rw [p126]; grind
  · rw [p127]; grind

/-- The rounded difference `d` is in `[-3, -1/4]`, so `d · (-y)` is in `[y/4, 3y]`. -/
theorem range4 {t d y : Rat} (hy1 : (2 : Rat) ^ (-65 : Int) ≤ y) (hy2 : y ≤ 2 ^ (63 : Int))
    (hq1 : 1 / 2 ≤ (t - A).abs) (hq2 : (t - A).abs ≤ 2) (ht : t - A < 0)
    (h3 : (d - (t - A)).abs ≤ (t - A).abs * u) :
    d * -y ≠ 0 ∧ (2 : Rat) ^ (-126 : Int) ≤ (d * -y).abs ∧ (d * -y).abs ≤ 2 ^ (127 : Int) := by
  rw [abs_of_neg' ht] at hq1 hq2 h3
  have := abs_le' h3
  rw [p65] at hy1
  rw [p63] at hy2
  have hy : 0 < y := by grind
  have l1 := Rat.mul_le_mul_of_nonneg_right (show (1 / 4 : Rat) ≤ -d by grind) (Rat.le_of_lt hy)
  have l2 := Rat.mul_le_mul_of_nonneg_right (show -d ≤ (3 : Rat) by grind) (Rat.le_of_lt hy)
  have e : (d * -y).abs = -d * y := by
    rw [show d * -y = -d * y by grind, abs_of_pos' (by grind)]
  refine normal_of_bounds (q := d * -y) (lo := 1 / 4 * y) (hi := 3 * y) (by rw [e]; exact l1)
    (by rw [e]; exact l2) ?_ ?_ (by grind)
  · rw [p126]; grind
  · rw [p127]; grind

/-- The routine on a positive normal input, after the `maxss`. -/
def core (x : BitVec 32) : BitVec 32 :=
  F32.mul (F32.sub (F32.mul (F32.mul x (0xdf0b3a00#32 - (x >>> 1))) (0xdf0b3a00#32 - (x >>> 1)))
    0x3ff20c00#32) (0xdf0b3a00#32 - (x >>> 1))

theorem toRat?_A : F32.toRat? 0x3ff20c00#32 = some A := by decide +kernel

theorem core_ok {b : BitVec 32} {e F : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 254) (hF : F < 2 ^ 23)
    (hb : b.toNat = e * 2 ^ 23 + F) :
    ∃ o, F32.toRat? (core b) = some o ∧ 0 < o ∧
      (1 - ε) ^ 2 ≤ o ^ 2 * (((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150)) ∧
      o ^ 2 * (((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150)) ≤ (1 + ε) ^ 2 := by
  have hx := toRat?_normal (b := b) (s := false) (e := e) (F := F) he1 he2 hF
    (by rw [ite_eq_right Bool.false_ne_true, Nat.zero_add]; exact hb)
  rw [ite_eq_right Bool.false_ne_true, Rat.one_mul] at hx
  have hp := RatPow.two_zpow_pos ((e : Int) - 150)
  have hX1 : ((2 ^ 23 : Nat) : Rat) ≤ ((2 ^ 23 + F : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
  have hX2 : ((2 ^ 23 + F : Nat) : Rat) ≤ ((2 ^ 24 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by lia)
  have hv0 : 0 < ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) :=
    Rat.mul_pos (Rat.natCast_pos.mpr (by lia)) hp
  have hv1 : (2 : Rat) ^ (-126 : Int) ≤ ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) := by
    have := mul_le_mul' (by grind) (Rat.le_of_lt (RatPow.two_zpow_pos (-149))) hX1
      (RatPow.two_zpow_le (show (-149 : Int) ≤ (e : Int) - 150 by lia))
    rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add] at this
    exact this
  have hv2 : ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) ≤ (2 : Rat) ^ (128 : Int) := by
    have := mul_le_mul' (by grind) (Rat.le_of_lt hp) hX2
      (RatPow.two_zpow_le (show (e : Int) - 150 ≤ 104 by lia))
    rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add] at this
    exact this
  obtain ⟨y, hz, hy0, hyl, hyu, hs1, hs2⟩ := guess he1 he2 hF hb
  generalize ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) = v at *
  obtain ⟨n1, n2, n3⟩ := range1 hv0 hy0 hv1 hv2 hs1 hs2
  obtain ⟨r1, hr1, h1⟩ := mul_rel hx hz n1 n2 n3
  obtain ⟨q1, q2⟩ := range2 hv0 hy0 hs1 hs2 h1
  have q3 : (r1 * -y).abs = r1 * -y := abs_of_pos' (by grind)
  obtain ⟨m1, m2, m3⟩ := normal_half_two (q := r1 * -y) (by rw [q3]; exact q1) (by rw [q3]; grind)
  obtain ⟨t, ht, h2⟩ := mul_rel hr1 hz m1 m2 m3
  obtain ⟨k1, k2, k3⟩ := range3 q1 q2 h2
  obtain ⟨l1, l2, l3⟩ := normal_half_two k2 k3
  obtain ⟨d, hd, h3⟩ := sub_rel ht toRat?_A l1 l2 l3
  obtain ⟨j1, j2, j3⟩ := range4 hyl hyu k2 k3 k1 h3
  obtain ⟨o, ho, h4⟩ := mul_rel hd hz j1 j2 j3
  exact ⟨o, ho, chain hv0 hy0 hs1 hs2 h1 h2 h3 h4⟩


/-! ## `maxss` and NaNs -/

theorem rat_c : (decode (f := fmt) c₀).rat = 2 ^ (-126 : Int) := by decide +kernel
theorem isFinite_c : Bits.isFinite (f := fmt) c₀ = true := by decide +kernel
theorem isNaN_c : Bits.isNaN (f := fmt) c₀ = false := by decide +kernel

theorem max_eq (a : BitVec 32) :
    F32.max a c₀ = if Spec.cmp fmt a c₀ = .gt then a else c₀ := by
  show (if Spec.cmp fmt a c₀ == .gt then a else c₀) = _
  by_cases h : Spec.cmp fmt a c₀ = .gt <;> simp [h]

theorem and_mask (b : BitVec 32) : (b &&& 0x7fffffff#32).toNat = b.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 31

theorem isNaN_of_isNaNBits {b : BitVec 32} (h : AsmExtern.F32.isNaNBits b = true) :
    Bits.isNaN (f := fmt) b = true := by
  unfold AsmExtern.F32.isNaNBits at h
  rw [decide_eq_true_eq, BitVec.lt_def, and_mask] at h
  simp only [BitVec.toNat_ofNat] at h
  refine (Bits.isNaN_iff (f := fmt) b).mpr ⟨?_, ?_⟩
  · show b.toNat / 8388608 % 256 = 255
    lia
  · show b.toNat % 8388608 ≠ 0
    lia

theorem not_isNaNBits_of_toRat? {r : BitVec 32} {o : Rat} (h : F32.toRat? r = some o) :
    AsmExtern.F32.isNaNBits r = false := by
  unfold F32.toRat? Bits.toRat? at h
  rw [decode_eq] at h
  have : ¬ r.toNat / 8388608 % 256 = 255 := by
    intro he; simp only [he, ↓reduceIte] at h; split at h <;> simp [Value.toRat?] at h
  unfold AsmExtern.F32.isNaNBits
  rw [decide_eq_false_iff_not, BitVec.lt_def, and_mask]
  simp only [BitVec.toNat_ofNat]
  lia

/-- A finite encoding with value above `2⁻¹²⁶` is a positive normal. -/
theorem posNormal_of_gt {b : BitVec 32} (hf : Bits.isFinite (f := fmt) b = true)
    (h : (2 : Rat) ^ (-126 : Int) < (decode (f := fmt) b).rat) :
    ∃ e F, 1 ≤ e ∧ e ≤ 254 ∧ F < 2 ^ 23 ∧ b.toNat = e * 2 ^ 23 + F := by
  have hlt : b.toNat < 2 ^ 32 := b.isLt
  unfold Bits.isFinite at hf
  rw [decode_eq] at hf h
  by_cases he : b.toNat / 8388608 % 256 = 255
  · simp only [he, ↓reduceIte] at hf; split at hf <;> simp [Value.isFinite] at hf
  simp only [he, ↓reduceIte, Value.rat, Value.toRat?, Option.getD, Value.sig, Value.qexp,
    Value.signRat] at h
  have hp := RatPow.two_zpow_pos (((max (b.toNat / 8388608 % 256) 1 : Nat) : Int) -
    (F32.fmt.bias : Nat) - (F32.fmt.fracBits : Nat))
  have hs : (b.toNat / 2147483648 % 2 == 1) = false := by
    false_or_by_contra
    rename_i hs
    simp only [Bool.not_eq_false] at hs
    rw [hs, ite_eq_left rfl] at h
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := if b.toNat / 8388608 % 256 = 0 then
      b.toNat % 8388608 else 2 ^ F32.fmt.fracBits + b.toNat % 8388608)) (Rat.le_of_lt hp)
    have := RatPow.two_zpow_pos (-126)
    grind
  rw [hs, ite_eq_right Bool.false_ne_true, Rat.one_mul] at h
  have h0 : b.toNat / 8388608 % 256 ≠ 0 := by
    intro h0
    simp only [h0, ↓reduceIte] at h
    rw [show (((max 0 1 : Nat) : Int) - (F32.fmt.bias : Nat) - (F32.fmt.fracBits : Nat)) = -149
      from rfl] at h
    have h1 : ((b.toNat % 8388608 : Nat) : Rat) ≤ ((2 ^ 23 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by lia)
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (RatPow.two_zpow_pos (-149)))
    rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add,
      show ((23 : Nat) : Int) + -149 = -126 from rfl] at this
    grind
  simp only [Bool.beq_eq_decide_eq, decide_eq_false_iff_not] at hs
  exact ⟨b.toNat / 8388608 % 256, b.toNat % 8388608, by lia, by lia, by lia, by lia⟩

/-- After `maxss` with `2⁻¹²⁶`, the operand is `2⁻¹²⁶`, `+∞` or a positive normal. -/
theorem max_cases (b : BitVec 32) :
    F32.max b c₀ = 0x7f800000#32 ∨ ∃ e F, 1 ≤ e ∧ e ≤ 254 ∧ F < 2 ^ 23 ∧
      (F32.max b c₀).toNat = e * 2 ^ 23 + F := by
  rw [max_eq]
  split
  · rename_i h
    obtain ⟨hn, -, h⟩ := (Spec.cmp_gt_iff _ _).mp h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨hf, -, h⟩
    · exact absurd h (by decide +kernel)
    · left
      rw [decode_eq] at h
      have hlt : b.toNat < 2 ^ 32 := b.isLt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      by_cases he : b.toNat / 8388608 % 256 = 255
      · simp only [he, ↓reduceIte] at h
        split at h
        · simp only [Value.inf.injEq, Bool.beq_eq_decide_eq, decide_eq_false_iff_not] at h
          lia
        · simp at h
      · simp [he] at h
    · rw [rat_c] at h
      exact Or.inr (posNormal_of_gt hf h)
  · exact Or.inr ⟨1, 0, by lia, by lia, by lia, rfl⟩


theorem max_posNormal {b : BitVec 32} {e F : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 254) (hF : F < 2 ^ 23)
    (hb : b.toNat = e * 2 ^ 23 + F) : F32.max b c₀ = b := by
  rw [max_eq]
  split
  · rfl
  rename_i hn
  by_cases hbc : b = c₀
  · exact hbc.symm
  exfalso
  apply hn
  have hx := toRat?_normal (b := b) (s := false) (e := e) (F := F) he1 he2 hF
    (by rw [ite_eq_right Bool.false_ne_true, Nat.zero_add]; exact hb)
  obtain ⟨hf, hr⟩ := isFinite_of_toRat? hx
  refine (Spec.cmp_gt_iff _ _).mpr ⟨Bits.isNaN_eq_false_of_isFinite hf, isNaN_c,
    Or.inr (Or.inr ⟨hf, isFinite_c, ?_⟩)⟩
  rw [rat_c, hr, ite_eq_right Bool.false_ne_true, Rat.one_mul]
  have hne : e ≠ 1 ∨ F ≠ 0 := by
    false_or_by_contra
    rename_i h
    apply hbc
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    lia
  have e1 : ((2 ^ 23 + F : Nat) : Rat) * 2 ^ ((e : Int) - 150) =
      (((2 ^ 23 + F) * 2 ^ (e - 1) : Nat) : Rat) * 2 ^ (-149 : Int) := by
    rw [show (e : Int) - 150 = ((e - 1 : Nat) : Int) + -149 by lia, RatPow.two_zpow_add,
      RatPow.two_zpow_natCast]
    push_cast
    grind
  have e2 : (2 : Rat) ^ (-126 : Int) = ((2 ^ 23 : Nat) : Rat) * 2 ^ (-149 : Int) := by
    decide +kernel
  rw [e1, e2]
  refine Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr ?_) (RatPow.two_zpow_pos _)
  rcases hne with h | h
  · have : 2 ≤ 2 ^ (e - 1) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide)
      (show 1 ≤ e - 1 by lia))
    have := Nat.mul_le_mul (Nat.le_refl (2 ^ 23 + F)) this
    lia
  · have : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
    have := Nat.mul_le_mul (Nat.le_refl (2 ^ 23 + F)) this
    lia

/-- `maxss` with `2⁻¹²⁶` does not see the payload of a NaN. -/
theorem max_canon (b : BitVec 32) : F32.max (AsmExtern.F32.canon b) c₀ = F32.max b c₀ := by
  unfold AsmExtern.F32.canon
  split
  · rename_i h
    rw [show F32.max 0x7fc00000#32 c₀ = c₀ by decide +kernel, max_eq, ite_eq_right]
    intro hc
    have := (Spec.cmp_gt_iff _ _).mp hc
    rw [isNaN_of_isNaNBits h] at this
    simp at this
  · rfl

theorem core_inf : AsmExtern.F32.canon (core 0x7f800000#32) = core 0x7f800000#32 := by
  decide +kernel

/-- The result is never a NaN. -/
theorem canon_core_max (b : BitVec 32) :
    AsmExtern.F32.canon (core (F32.max b c₀)) = core (F32.max b c₀) := by
  rcases max_cases b with h | ⟨e, F, he1, he2, hF, hb⟩
  · rw [h]; exact core_inf
  · obtain ⟨o, ho, -⟩ := core_ok he1 he2 hF hb
    unfold AsmExtern.F32.canon
    rw [not_isNaNBits_of_toRat? ho]
    rfl


end RSqrtProof


/-- The routine on the bits of its argument: clamp with `maxss` to `[2⁻¹²⁶, ∞]`, guess, one Newton
step. -/
def rsqrtBits (b : BitVec 32) : BitVec 32 := RSqrtProof.core (X86Float.F32.max b 0x00800000#32)

def rsqrt_prototype : Float32 → Float32 :=
  fun x => Float32.ofBits (UInt32.ofBitVec (rsqrtBits x.toBits.toBitVec))

def rsqrt_prog : Program := ⸨prog|
rsqrt:
  movl $0x00800000, %eax
  movd %eax, %xmm1
  maxss %xmm1, %xmm0
  movd %xmm0, %eax
  shrl $1, %eax
  movl $0xdf0b3a00, %ecx
  subl %eax, %ecx
  movd %ecx, %xmm1
  mulss %xmm1, %xmm0
  mulss %xmm1, %xmm0
  movl $0x3ff20c00, %eax
  movd %eax, %xmm2
  subss %xmm2, %xmm0
  mulss %xmm1, %xmm0
  ret
⸩

section Spec
open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

theorem replaceLow_setWidth {w n m : Nat} (old : BitVec w) (new : BitVec n) (h1 : m ≤ n)
    (h2 : n ≤ w) : (old.replaceLow new).setWidth m = new.setWidth m := by
  simp only [BitVec.replaceLow]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  simp [show i < n by lia, show i < w by lia]

theorem rsqrt_spec : AsmExtern.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := by
  refine ImplementsFloat.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, xmmOf, HoldsIn,
      HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map]
    simp (disch := decide) only [AvxReg.base, get512_set512_self, get512_set512_ne,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, replaceLow_setWidth, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq]
    generalize t.zmms.get512 RegMm.mm0 = X
    rintro _ rfl
    show _ = (Float32.ofBits (UInt32.ofBitVec
      (rsqrtBits (Float32.ofBits ⟨X.setWidth 32⟩).toBits.toBitVec))).toBits.toBitVec
    rw [AsmExtern.F32.toBits_ofBits, AsmExtern.F32.toBits_ofBits]
    simp only [rsqrtBits, RSqrtProof.max_canon, RSqrtProof.canon_core_max]
    rfl

end Spec

@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

/-- On positive normal inputs, the output is positive and finite, with relative error at most
`0.00176`. -/
theorem rsqrt_accurate : ∀ x : Float32, x.IsPositiveNormal →
    (rsqrt x).IsFinite ∧ 0 < (rsqrt x).toReal ∧
      |(rsqrt x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176 := by
  -- The rational form of the statement, `Challenge.Accurate`.
  refine (Challenge.accurate_iff (f := rsqrt)).1 ?_
  intro x hx
  have hlt : x.toBits.toNat < 2 ^ 32 := x.toBits.toBitVec.isLt
  simp only [Float32.isPositiveNormal, Float32.signField, Float32.expField, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hx
  have hbn : x.toBits.toBitVec.toNat =
      (x.toBits.toNat / 2 ^ 23 % 2 ^ 8) * 2 ^ 23 + x.toBits.toNat % 2 ^ 23 := by
    show x.toBits.toNat = _
    lia
  have he1 : 1 ≤ x.toBits.toNat / 2 ^ 23 % 2 ^ 8 := by lia
  have he2 : x.toBits.toNat / 2 ^ 23 % 2 ^ 8 ≤ 254 := by lia
  have hF : x.toBits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos 23)
  obtain ⟨o, ho, hpos, hlo, hhi⟩ := RSqrtProof.core_ok he1 he2 hF hbn
  refine ⟨_, o, ?_, ?_, hpos, hlo, hhi⟩
  · rw [RSqrtProof.toRat?_bridge, RSqrtProof.toRat?_normal (s := false) he1 he2 hF
      (by rw [ite_eq_right Bool.false_ne_true, Nat.zero_add]; exact hbn), ite_eq_right Bool.false_ne_true,
      Rat.one_mul]
  · show (Float32.ofBits (UInt32.ofBitVec (rsqrtBits x.toBits.toBitVec))).toRat? = some o
    rw [RSqrtProof.toRat?_bridge, AsmExtern.F32.toBits_ofBits, UInt32.toBitVec_ofBitVec, rsqrtBits,
      RSqrtProof.canon_core_max, RSqrtProof.max_posNormal he1 he2 hF hbn]
    exact ho

/-- At most 16 instructions; no division, square root or call, and no memory access besides a
`ret`. -/
theorem rsqrt_frugal : rsqrt_prog.instructions.length ≤ 16 ∧
    ∀ i ∈ rsqrt_prog.instructions,
      i.isRet ∨ ¬ (i.isDivision ∨ i.isSquareRoot ∨ i.isCall ∨ i.accessesMemory) := by
  decide
