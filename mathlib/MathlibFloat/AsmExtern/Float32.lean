/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.AsmExtern.Ops

/-!
# `Float32` and `X86Float.F32` over the reals

For finite operands, Lean's `Float32` addition, subtraction, multiplication, division and square
root are the rounding `Real.toNearestFloat32` of the exact real result (`x + y` when
`x.toReal + y.toReal ≠ 0`, `x / y` when `y.toReal ≠ 0`, `x.sqrt` when `0 < x.toReal`); the
result is finite exactly when the rounded value does not overflow (`isFinite_add_iff` etc.); the
exact zero results have the IEEE 754 signs (`toBits_add_of_eq_zero` etc.). `Int32.toFloat32` and
`Int64.toFloat32` round the integer, and `Float32.toInt32`/`toInt64` truncate toward zero in
range. The same statements hold for hardwarefloat's `X86Float.F32`, the semantics of `addss`,
`subss`, `mulss`, `divss`, `sqrtss`, `cvtsi2ss` and `cvttss2si` (namespace
`MathlibFloat.AsmExtern.F32`); the bridge `AsmExtern.FloatBridge` relates the two.
-/

@[expose] public section

open X86Float IEEEFloat Float.Model AsmExtern.FloatBridge

namespace MathlibFloat.AsmExtern

theorem hM32 : 2 ≤ Format.binary32.mantissaBitsWithoutImplicit := by decide

theorem two_pow_binary32 :
    2 ^ (Format.binary32.exponentBits + Format.binary32.mantissaBitsWithoutImplicit) = 2 ^ 31 :=
  rfl

theorem eq_toBits_toNearestFloat32 {c : BitVec 32} {r : ℝ}
    (h : c.toNat = Real.toNearest Format.binary32 r) :
    c = (Real.toNearestFloat32 r).toBits.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [h]; exact (Real.toBits_toNearestFloat32 r).symm)

theorem ofBits_eq_toNearestFloat32 {c : BitVec 32} {r : ℝ}
    (h : c.toNat = Real.toNearest Format.binary32 r) :
    Float32.ofBits (.ofBitVec c) = Real.toNearestFloat32 r := by
  rw [eq_toBits_toNearestFloat32 h, UInt32.ofBitVec_toBitVec, _root_.Float32.ofBits_toBits]

theorem toNat_toBits_ofBits {c : BitVec 32} (h : ¬ Format.binary32.IsNaN c.toNat) :
    (Float32.ofBits (.ofBitVec c)).toBits.toNat = c.toNat := by
  rw [_root_.Float32.toBits_ofBits _ h]
  rfl

theorem isFinite_bits {x : Float32} (hx : x.IsFinite) :
    Bits.isFinite (f := x86 .binary32) x.toBits.toBitVec = true :=
  (isFinite_toNat_iff _).1 hx

theorem ofBits_bits (x : Float32) : Float32.ofBits (.ofBitVec x.toBits.toBitVec) = x := by
  rw [UInt32.ofBitVec_toBitVec, _root_.Float32.ofBits_toBits]

theorem sign_bits (a : BitVec 32) : Bits.sign (f := x86 .binary32) a = a.msb :=
  (Ref.decode_sign (f := X86Float.F32.fmt) a).symm.trans (sign_decode_binary32 a)

theorem toBits_eq_iff (x : Float32) (n : UInt32) : x.toBits = n ↔ x.toBits.toNat = n.toNat :=
  UInt32.toNat_inj.symm

/-- The bits of a zero result. -/
theorem toBits_of_toNat {x : Float32} {c : BitVec 32} (hx : x = Float32.ofBits (.ofBitVec c))
    {n : ℕ} (hc : c.toNat = n) (hn : n = 0 ∨ n = 2 ^ 31) : x.toBits.toNat = n := by
  rw [hx, toNat_toBits_ofBits, hc]
  rw [hc]
  rcases hn with rfl | rfl <;> decide

/-- The real value of a zero result. -/
theorem toReal_of_toNat {x : Float32} (h : x.toBits.toNat = 0 ∨ x.toBits.toNat = 2 ^ 31) :
    x.toReal = 0 := by
  have h0 : Format.binary32.toReal 0 = 0 := by
    rw [Format.toReal_of_lt_infEnc (by decide), Format.absValue_zero]
  rw [_root_.Float32.toReal]
  rcases h with h | h
  · rw [h, h0]
  · rw [h, ← two_pow_binary32, ← add_zero (2 ^ _), Format.toReal_two_pow_add (by decide), h0,
      neg_zero]

theorem toBits_eq_of_toNat {x : Float32} {c : BitVec 32} (hx : x = Float32.ofBits (.ofBitVec c))
    {n : UInt32} (hc : c.toNat = n.toNat) (hn : n = 0 ∨ n = 0x80000000) : x.toBits = n :=
  UInt32.toNat_inj.1 (toBits_of_toNat hx hc (by rcases hn with rfl | rfl <;> decide))

theorem toReal_of_toBits {x : Float32} {n : UInt32} (h : x.toBits = n)
    (hn : n = 0 ∨ n = 0x80000000) :
    x.toReal = 0 :=
  toReal_of_toNat (by rcases hn with rfl | rfl <;> rw [h] <;> decide)

theorem isFinite_of_toBits {x : Float32} {n : UInt32} (h : x.toBits = n)
    (hn : n = 0 ∨ n = 0x80000000) : x.IsFinite := by
  rw [_root_.Float32.IsFinite, h]
  rcases hn with rfl | rfl <;> decide

theorem isNaN_eq_false {x : Float32} (hx : x.IsFinite) : x.isNaN = false := by
  have h : x.isNaN = (decode (f := x86 .binary32) x.toBits.toBitVec).isNaN := by
    have := isNaN_ofBits x.toBits.toBitVec
    rwa [ofBits_bits] at this
  have := isFinite_bits hx
  simp only [Bits.isFinite] at this
  rw [h]
  cases hv : decode (f := x86 .binary32) x.toBits.toBitVec <;>
    simp_all [Value.isFinite, Value.isNaN]

/-! ### `X86Float.F32` -/

namespace F32

variable {a b : BitVec 32}

/-- `addss` of finite operands is the rounding of the exact sum, when that is not zero. -/
theorem add_eq (ha : Format.binary32.IsFinite a.toNat) (hb : Format.binary32.IsFinite b.toNat)
    (h : Format.binary32.toReal a.toNat + Format.binary32.toReal b.toNat ≠ 0) :
    X86Float.F32.add a b = (Real.toNearestFloat32
      (Format.binary32.toReal a.toNat + Format.binary32.toReal b.toNat)).toBits.toBitVec :=
  eq_toBits_toNearestFloat32
    (toNat_add hM32 ((isFinite_toNat_iff _).1 ha) ((isFinite_toNat_iff _).1 hb) h)

/-- `subss` of finite operands is the rounding of the exact difference, when that is not zero. -/
theorem sub_eq (ha : Format.binary32.IsFinite a.toNat) (hb : Format.binary32.IsFinite b.toNat)
    (h : Format.binary32.toReal a.toNat - Format.binary32.toReal b.toNat ≠ 0) :
    X86Float.F32.sub a b = (Real.toNearestFloat32
      (Format.binary32.toReal a.toNat - Format.binary32.toReal b.toNat)).toBits.toBitVec :=
  eq_toBits_toNearestFloat32
    (toNat_sub hM32 ((isFinite_toNat_iff _).1 ha) ((isFinite_toNat_iff _).1 hb) h)

/-- `mulss` of finite operands is the rounding of the exact product, when that is not zero. -/
theorem mul_eq (ha : Format.binary32.IsFinite a.toNat) (hb : Format.binary32.IsFinite b.toNat)
    (h : Format.binary32.toReal a.toNat * Format.binary32.toReal b.toNat ≠ 0) :
    X86Float.F32.mul a b = (Real.toNearestFloat32
      (Format.binary32.toReal a.toNat * Format.binary32.toReal b.toNat)).toBits.toBitVec :=
  eq_toBits_toNearestFloat32
    (toNat_mul hM32 ((isFinite_toNat_iff _).1 ha) ((isFinite_toNat_iff _).1 hb) h)

/-- `divss` of finite operands, the divisor nonzero, is the rounding of the exact quotient, when
that is not zero. -/
theorem div_eq (ha : Format.binary32.IsFinite a.toNat) (hb : Format.binary32.IsFinite b.toNat)
    (hb0 : Format.binary32.toReal b.toNat ≠ 0) (h : Format.binary32.toReal a.toNat ≠ 0) :
    X86Float.F32.div a b = (Real.toNearestFloat32
      (Format.binary32.toReal a.toNat / Format.binary32.toReal b.toNat)).toBits.toBitVec :=
  eq_toBits_toNearestFloat32
    (toNat_div hM32 ((isFinite_toNat_iff _).1 ha) ((isFinite_toNat_iff _).1 hb) hb0 h)

/-- `sqrtss` of a positive finite operand is the rounding of its real square root. -/
theorem sqrt_eq (ha : Format.binary32.IsFinite a.toNat) (h : 0 < Format.binary32.toReal a.toNat) :
    X86Float.F32.sqrt a =
      (Real.toNearestFloat32 (Real.sqrt (Format.binary32.toReal a.toNat))).toBits.toBitVec :=
  eq_toBits_toNearestFloat32 (toNat_sqrt hM32 ((isFinite_toNat_iff _).1 ha) h)

/-- `cvtsi2ss` from a 32-bit register is the rounding of the integer. -/
theorem ofInt32_eq (n : BitVec 32) :
    X86Float.F32.ofInt32 n = (Real.toNearestFloat32 (n.toInt : ℝ)).toBits.toBitVec :=
  eq_toBits_toNearestFloat32 (toNat_ofInt hM32 n.toInt)

/-- `cvtsi2ss` from a 64-bit register is the rounding of the integer. -/
theorem ofInt64_eq (n : BitVec 64) :
    X86Float.F32.ofInt64 n = (Real.toNearestFloat32 (n.toInt : ℝ)).toBits.toBitVec :=
  eq_toBits_toNearestFloat32 (toNat_ofInt hM32 n.toInt)

end F32

/-! ### `Float32` -/

namespace Float32

variable {x y : Float32}

theorem add_eq_ofBits (x y : Float32) :
    x + y = Float32.ofBits (.ofBitVec (X86Float.F32.add x.toBits.toBitVec y.toBits.toBitVec)) := by
  rw [AsmExtern.FloatBridge.F32.ofBits_add, ofBits_bits, ofBits_bits]

theorem sub_eq_ofBits (x y : Float32) :
    x - y = Float32.ofBits (.ofBitVec (X86Float.F32.sub x.toBits.toBitVec y.toBits.toBitVec)) := by
  rw [AsmExtern.FloatBridge.F32.ofBits_sub, ofBits_bits, ofBits_bits]

theorem mul_eq_ofBits (x y : Float32) :
    x * y = Float32.ofBits (.ofBitVec (X86Float.F32.mul x.toBits.toBitVec y.toBits.toBitVec)) := by
  rw [AsmExtern.FloatBridge.F32.ofBits_mul, ofBits_bits, ofBits_bits]

theorem div_eq_ofBits (x y : Float32) :
    x / y = Float32.ofBits (.ofBitVec (X86Float.F32.div x.toBits.toBitVec y.toBits.toBitVec)) := by
  rw [AsmExtern.FloatBridge.F32.ofBits_div, ofBits_bits, ofBits_bits]

theorem sqrt_eq_ofBits (x : Float32) :
    x.sqrt = Float32.ofBits (.ofBitVec (X86Float.F32.sqrt x.toBits.toBitVec)) := by
  rw [AsmExtern.FloatBridge.F32.ofBits_sqrt, ofBits_bits]

/-- For finite `x` and `y` whose sum is not zero, `x + y` is the sum rounded to nearest, ties to
even; in particular it is `±∞` exactly when the sum overflows. -/
theorem add_eq_toNearestFloat32 (hx : x.IsFinite) (hy : y.IsFinite) (h : x.toReal + y.toReal ≠ 0) :
    x + y = (x.toReal + y.toReal).toNearestFloat32 := by
  rw [add_eq_ofBits]
  exact ofBits_eq_toNearestFloat32 (toNat_add hM32 (isFinite_bits hx) (isFinite_bits hy) h)

/-- An exact zero sum is `-0` if both operands are `-0`, and `+0` otherwise. -/
theorem toBits_add_of_eq_zero (hx : x.IsFinite) (hy : y.IsFinite) (h : x.toReal + y.toReal = 0) :
    (x + y).toBits = if x.toBits = 0x80000000 ∧ y.toBits = 0x80000000 then 0x80000000 else 0 := by
  have hc : (X86Float.F32.add x.toBits.toBitVec y.toBits.toBitVec).toNat =
      if x.toBits.toNat = 2 ^ 31 ∧ y.toBits.toNat = 2 ^ 31 then 2 ^ 31 else 0 :=
    toNat_add_of_eq_zero (isFinite_bits hx) (isFinite_bits hy) h
  refine toBits_eq_of_toNat (add_eq_ofBits x y) ?_ (by split_ifs <;> simp)
  rw [hc]
  by_cases hp : x.toBits.toNat = 2 ^ 31 ∧ y.toBits.toNat = 2 ^ 31
  · rw [ite_eq_left hp, ite_eq_left (by simpa [toBits_eq_iff] using hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_right (by simpa [toBits_eq_iff] using hp)]; rfl

theorem toReal_add (hx : x.IsFinite) (hy : y.IsFinite) :
    (x + y).toReal = (x.toReal + y.toReal).toNearestFloat32.toReal := by
  by_cases h : x.toReal + y.toReal = 0
  · rw [h, Real.toNearestFloat32_zero, _root_.Float32.toReal_zero]
    exact toReal_of_toBits (toBits_add_of_eq_zero hx hy h) (by split_ifs <;> simp)
  · rw [add_eq_toNearestFloat32 hx hy h]

/-- `x + y` is finite exactly when the exact sum does not overflow. -/
theorem isFinite_add_iff (hx : x.IsFinite) (hy : y.IsFinite) :
    (x + y).IsFinite ↔
      |x.toReal + y.toReal| < 2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24) := by
  by_cases h : x.toReal + y.toReal = 0
  · rw [h, abs_zero]
    exact iff_of_true (isFinite_of_toBits (toBits_add_of_eq_zero hx hy h)
      (by split_ifs <;> simp))
      (sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by lia)))
  · rw [add_eq_toNearestFloat32 hx hy h, Real.toNearestFloat32_isFinite_iff_emax]

/-- For finite `x` and `y` whose difference is not zero, `x - y` is the difference rounded to
nearest, ties to even. -/
theorem sub_eq_toNearestFloat32 (hx : x.IsFinite) (hy : y.IsFinite) (h : x.toReal - y.toReal ≠ 0) :
    x - y = (x.toReal - y.toReal).toNearestFloat32 := by
  rw [sub_eq_ofBits]
  exact ofBits_eq_toNearestFloat32 (toNat_sub hM32 (isFinite_bits hx) (isFinite_bits hy) h)

/-- An exact zero difference is `-0` if `x` is `-0` and `y` is `+0`, and `+0` otherwise. -/
theorem toBits_sub_of_eq_zero (hx : x.IsFinite) (hy : y.IsFinite) (h : x.toReal - y.toReal = 0) :
    (x - y).toBits = if x.toBits = 0x80000000 ∧ y.toBits = 0 then 0x80000000 else 0 := by
  have hc : (X86Float.F32.sub x.toBits.toBitVec y.toBits.toBitVec).toNat =
      if x.toBits.toNat = 2 ^ 31 ∧ y.toBits.toNat = 0 then 2 ^ 31 else 0 :=
    toNat_sub_of_eq_zero (isFinite_bits hx) (isFinite_bits hy) h
  refine toBits_eq_of_toNat (sub_eq_ofBits x y) ?_ (by split_ifs <;> simp)
  rw [hc]
  by_cases hp : x.toBits.toNat = 2 ^ 31 ∧ y.toBits.toNat = 0
  · rw [ite_eq_left hp, ite_eq_left (by simpa [toBits_eq_iff] using hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_right (by simpa [toBits_eq_iff] using hp)]; rfl

theorem toReal_sub (hx : x.IsFinite) (hy : y.IsFinite) :
    (x - y).toReal = (x.toReal - y.toReal).toNearestFloat32.toReal := by
  by_cases h : x.toReal - y.toReal = 0
  · rw [h, Real.toNearestFloat32_zero, _root_.Float32.toReal_zero]
    exact toReal_of_toBits (toBits_sub_of_eq_zero hx hy h) (by split_ifs <;> simp)
  · rw [sub_eq_toNearestFloat32 hx hy h]

theorem isFinite_sub_iff (hx : x.IsFinite) (hy : y.IsFinite) :
    (x - y).IsFinite ↔
      |x.toReal - y.toReal| < 2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24) := by
  by_cases h : x.toReal - y.toReal = 0
  · rw [h, abs_zero]
    exact iff_of_true (isFinite_of_toBits (toBits_sub_of_eq_zero hx hy h)
      (by split_ifs <;> simp))
      (sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by lia)))
  · rw [sub_eq_toNearestFloat32 hx hy h, Real.toNearestFloat32_isFinite_iff_emax]

/-- For finite `x` and `y` whose product is not zero, `x * y` is the product rounded to nearest,
ties to even. -/
theorem mul_eq_toNearestFloat32 (hx : x.IsFinite) (hy : y.IsFinite) (h : x.toReal * y.toReal ≠ 0) :
    x * y = (x.toReal * y.toReal).toNearestFloat32 := by
  rw [mul_eq_ofBits]
  exact ofBits_eq_toNearestFloat32 (toNat_mul hM32 (isFinite_bits hx) (isFinite_bits hy) h)

/-- An exact zero product is the zero whose sign is the exclusive or of the operands' signs. -/
theorem toBits_mul_of_eq_zero (hx : x.IsFinite) (hy : y.IsFinite) (h : x.toReal * y.toReal = 0) :
    (x * y).toBits =
      if x.toBits.toBitVec.msb != y.toBits.toBitVec.msb then 0x80000000 else 0 := by
  have hc : (X86Float.F32.mul x.toBits.toBitVec y.toBits.toBitVec).toNat =
      if x.toBits.toBitVec.msb != y.toBits.toBitVec.msb then 2 ^ 31 else 0 := by
    rw [← sign_bits, ← sign_bits]
    exact toNat_mul_of_eq_zero (isFinite_bits hx) (isFinite_bits hy) h
  refine toBits_eq_of_toNat (mul_eq_ofBits x y) ?_ (by split_ifs <;> simp)
  rw [hc]
  split_ifs <;> rfl

theorem toReal_mul (hx : x.IsFinite) (hy : y.IsFinite) :
    (x * y).toReal = (x.toReal * y.toReal).toNearestFloat32.toReal := by
  by_cases h : x.toReal * y.toReal = 0
  · rw [h, Real.toNearestFloat32_zero, _root_.Float32.toReal_zero]
    exact toReal_of_toBits (toBits_mul_of_eq_zero hx hy h) (by split_ifs <;> simp)
  · rw [mul_eq_toNearestFloat32 hx hy h]

theorem isFinite_mul_iff (hx : x.IsFinite) (hy : y.IsFinite) :
    (x * y).IsFinite ↔
      |x.toReal * y.toReal| < 2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24) := by
  by_cases h : x.toReal * y.toReal = 0
  · rw [h, abs_zero]
    exact iff_of_true (isFinite_of_toBits (toBits_mul_of_eq_zero hx hy h)
      (by split_ifs <;> simp))
      (sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by lia)))
  · rw [mul_eq_toNearestFloat32 hx hy h, Real.toNearestFloat32_isFinite_iff_emax]

/-- For finite `x` and `y` with `y` and `x` not zero, `x / y` is the quotient rounded to nearest,
ties to even. -/
theorem div_eq_toNearestFloat32 (hx : x.IsFinite) (hy : y.IsFinite) (hy0 : y.toReal ≠ 0)
    (h : x.toReal ≠ 0) : x / y = (x.toReal / y.toReal).toNearestFloat32 := by
  rw [div_eq_ofBits]
  exact ofBits_eq_toNearestFloat32 (toNat_div hM32 (isFinite_bits hx) (isFinite_bits hy) hy0 h)

/-- Zero divided by a nonzero number is the zero whose sign is the exclusive or of the operands'
signs. -/
theorem toBits_div_of_eq_zero (hx : x.IsFinite) (hy : y.IsFinite) (hy0 : y.toReal ≠ 0)
    (h : x.toReal = 0) :
    (x / y).toBits =
      if x.toBits.toBitVec.msb != y.toBits.toBitVec.msb then 0x80000000 else 0 := by
  have hc : (X86Float.F32.div x.toBits.toBitVec y.toBits.toBitVec).toNat =
      if x.toBits.toBitVec.msb != y.toBits.toBitVec.msb then 2 ^ 31 else 0 := by
    rw [← sign_bits, ← sign_bits]
    exact toNat_div_of_eq_zero (isFinite_bits hx) (isFinite_bits hy) hy0 h
  refine toBits_eq_of_toNat (div_eq_ofBits x y) ?_ (by split_ifs <;> simp)
  rw [hc]
  split_ifs <;> rfl

theorem toReal_div (hx : x.IsFinite) (hy : y.IsFinite) (hy0 : y.toReal ≠ 0) :
    (x / y).toReal = (x.toReal / y.toReal).toNearestFloat32.toReal := by
  by_cases h : x.toReal = 0
  · rw [h, zero_div, Real.toNearestFloat32_zero, _root_.Float32.toReal_zero]
    exact toReal_of_toBits (toBits_div_of_eq_zero hx hy hy0 h) (by split_ifs <;> simp)
  · rw [div_eq_toNearestFloat32 hx hy hy0 h]

theorem isFinite_div_iff (hx : x.IsFinite) (hy : y.IsFinite) (hy0 : y.toReal ≠ 0) :
    (x / y).IsFinite ↔
      |x.toReal / y.toReal| < 2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24) := by
  by_cases h : x.toReal = 0
  · rw [h, zero_div, abs_zero]
    exact iff_of_true (isFinite_of_toBits (toBits_div_of_eq_zero hx hy hy0 h)
      (by split_ifs <;> simp))
      (sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by lia)))
  · rw [div_eq_toNearestFloat32 hx hy hy0 h, Real.toNearestFloat32_isFinite_iff_emax]

/-- A finite nonzero number divided by zero is the infinity whose sign is the exclusive or of the
operands' signs. -/
theorem toBits_div_zero (hx : x.IsFinite) (hy : y.IsFinite) (hy0 : y.toReal = 0)
    (h : x.toReal ≠ 0) :
    (x / y).toBits =
      if x.toBits.toBitVec.msb != y.toBits.toBitVec.msb then 0xff800000 else 0x7f800000 := by
  have hc : (X86Float.F32.div x.toBits.toBitVec y.toBits.toBitVec).toNat =
      (if x.toBits.toBitVec.msb != y.toBits.toBitVec.msb then 2 ^ 31 else 0) +
        Format.binary32.infEnc := by
    rw [← sign_bits, ← sign_bits]
    exact toNat_div_zero (isFinite_bits hx) (isFinite_bits hy) hy0 h
  apply UInt32.toNat_inj.1
  rw [div_eq_ofBits, toNat_toBits_ofBits, hc]
  · split_ifs <;> rfl
  · rw [hc]; split_ifs <;> decide

/-- Zero divided by zero is a NaN. -/
theorem isNaN_div_zero (hx : x.IsFinite) (hy : y.IsFinite) (hx0 : x.toReal = 0)
    (hy0 : y.toReal = 0) : (x / y).isNaN = true := by
  rw [div_eq_ofBits, isNaN_ofBits]
  exact MathlibFloat.AsmExtern.isNaN_div_zero hM32 (isFinite_bits hx) (isFinite_bits hy) hx0 hy0

/-- For finite positive `x`, `x.sqrt` is the real square root rounded to nearest, ties to even. -/
theorem sqrt_eq_toNearestFloat32 (hx : x.IsFinite) (h : 0 < x.toReal) :
    x.sqrt = (Real.sqrt x.toReal).toNearestFloat32 := by
  rw [sqrt_eq_ofBits]
  exact ofBits_eq_toNearestFloat32 (toNat_sqrt hM32 (isFinite_bits hx) h)

/-- The square root of a zero is that zero. -/
theorem sqrt_of_toReal_eq_zero (hx : x.IsFinite) (h : x.toReal = 0) : x.sqrt = x := by
  rw [sqrt_eq_ofBits]
  have h' := MathlibFloat.AsmExtern.sqrt_of_toReal_eq_zero (isFinite_bits hx) h
  change Float32.ofBits (.ofBitVec (Spec.sqrt (x86 .binary32) .nearestEven x.toBits.toBitVec).1) = x
  rw [h', ofBits_bits]

/-- The square root of a finite negative number is a NaN. -/
theorem isNaN_sqrt_of_neg (hx : x.IsFinite) (h : x.toReal < 0) : x.sqrt.isNaN = true := by
  rw [sqrt_eq_ofBits, isNaN_ofBits]
  exact MathlibFloat.AsmExtern.isNaN_sqrt_of_neg hM32 (isFinite_bits hx) h

theorem toReal_sqrt (hx : x.IsFinite) (h : 0 ≤ x.toReal) :
    x.sqrt.toReal = (Real.sqrt x.toReal).toNearestFloat32.toReal := by
  rcases h.lt_or_eq with h | h
  · rw [sqrt_eq_toNearestFloat32 hx h]
  · rw [sqrt_of_toReal_eq_zero hx h.symm, ← h, Real.sqrt_zero, Real.toNearestFloat32_zero,
      _root_.Float32.toReal_zero]

/-- In range, `Float32.toInt32` truncates the real value toward zero. -/
theorem toInt_toInt32 (hx : x.IsFinite) (h₁ : -2 ^ 31 - 1 < x.toReal) (h₂ : x.toReal < 2 ^ 31) :
    x.toInt32.toInt = if x.toReal < 0 then ⌈x.toReal⌉ else ⌊x.toReal⌋ := by
  have h := toInt?_eq_some (isFinite_bits hx) (lo := -2 ^ 31) (hi := 2 ^ 31 - 1) (by norm_num)
    (by norm_num) (by change _ < x.toReal; push_cast; linarith)
    (by change x.toReal < _; push_cast; linarith)
  have := (AsmExtern.FloatBridge.F32.toInt32_ofBits x.toBits.toBitVec _ h).1
  rwa [ofBits_bits] at this

/-- In range, `Float32.toInt64` truncates the real value toward zero. -/
theorem toInt_toInt64 (hx : x.IsFinite) (h₁ : -2 ^ 63 - 1 < x.toReal) (h₂ : x.toReal < 2 ^ 63) :
    x.toInt64.toInt = if x.toReal < 0 then ⌈x.toReal⌉ else ⌊x.toReal⌋ := by
  have h := toInt?_eq_some (isFinite_bits hx) (lo := -2 ^ 63) (hi := 2 ^ 63 - 1) (by norm_num)
    (by norm_num) (by change _ < x.toReal; push_cast; linarith)
    (by change x.toReal < _; push_cast; linarith)
  have := (AsmExtern.FloatBridge.F32.toInt64_ofBits x.toBits.toBitVec _ h).1
  rwa [ofBits_bits] at this

/-- Out of range, `Float32.toInt32` saturates. -/
theorem toInt32_of_le (hx : x.IsFinite) (h : 2 ^ 31 ≤ x.toReal) : x.toInt32 = Int32.maxValue := by
  have hn := toInt?_eq_none (isFinite_bits hx) (lo := -2 ^ 31) (hi := 2 ^ 31 - 1) (by norm_num)
    (by norm_num) (Or.inr (by change _ ≤ x.toReal; push_cast; linarith))
  have := (AsmExtern.FloatBridge.F32.toInt32_ofBits_of_none x.toBits.toBitVec hn).2
  rw [ofBits_bits, isNaN_eq_false hx, ← sign_bits,
    sign_eq_false_of_pos (isFinite_bits hx) (by change 0 < x.toReal; linarith)] at this
  simpa using this

theorem toInt32_of_le_neg (hx : x.IsFinite) (h : x.toReal ≤ -2 ^ 31 - 1) :
    x.toInt32 = Int32.minValue := by
  have hn := toInt?_eq_none (isFinite_bits hx) (lo := -2 ^ 31) (hi := 2 ^ 31 - 1) (by norm_num)
    (by norm_num) (Or.inl (by change x.toReal ≤ _; push_cast; linarith))
  have := (AsmExtern.FloatBridge.F32.toInt32_ofBits_of_none x.toBits.toBitVec hn).2
  rw [ofBits_bits, isNaN_eq_false hx, ← sign_bits,
    sign_eq_true_of_neg (isFinite_bits hx) (by change x.toReal < 0; linarith)] at this
  simpa using this

theorem toInt64_of_le (hx : x.IsFinite) (h : 2 ^ 63 ≤ x.toReal) : x.toInt64 = Int64.maxValue := by
  have hn := toInt?_eq_none (isFinite_bits hx) (lo := -2 ^ 63) (hi := 2 ^ 63 - 1) (by norm_num)
    (by norm_num) (Or.inr (by change _ ≤ x.toReal; push_cast; linarith))
  have := (AsmExtern.FloatBridge.F32.toInt64_ofBits_of_none x.toBits.toBitVec hn).2
  rw [ofBits_bits, isNaN_eq_false hx, ← sign_bits,
    sign_eq_false_of_pos (isFinite_bits hx) (by change 0 < x.toReal; linarith)] at this
  simpa using this

theorem toInt64_of_le_neg (hx : x.IsFinite) (h : x.toReal ≤ -2 ^ 63 - 1) :
    x.toInt64 = Int64.minValue := by
  have hn := toInt?_eq_none (isFinite_bits hx) (lo := -2 ^ 63) (hi := 2 ^ 63 - 1) (by norm_num)
    (by norm_num) (Or.inl (by change x.toReal ≤ _; push_cast; linarith))
  have := (AsmExtern.FloatBridge.F32.toInt64_ofBits_of_none x.toBits.toBitVec hn).2
  rw [ofBits_bits, isNaN_eq_false hx, ← sign_bits,
    sign_eq_true_of_neg (isFinite_bits hx) (by change x.toReal < 0; linarith)] at this
  simpa using this

end Float32

/-- `Int32.toFloat32` rounds the integer to nearest, ties to even. -/
theorem Int32.toFloat32_eq (n : Int32) : n.toFloat32 = (n.toInt : ℝ).toNearestFloat32 := by
  apply _root_.Float32.toBits_injective
  apply UInt32.toBitVec_inj.1
  have h := AsmExtern.FloatBridge.F32.toBits_int32ToFloat32 n.toBitVec
  rw [Int32.ofBitVec_toBitVec] at h
  rw [h, F32.ofInt32_eq]
  rfl

/-- `Int64.toFloat32` rounds the integer to nearest, ties to even. -/
theorem Int64.toFloat32_eq (n : Int64) : n.toFloat32 = (n.toInt : ℝ).toNearestFloat32 := by
  apply _root_.Float32.toBits_injective
  apply UInt32.toBitVec_inj.1
  have h := AsmExtern.FloatBridge.F32.toBits_int64ToFloat32 n.toBitVec
  rw [Int64.ofBitVec_toBitVec] at h
  rw [h, F32.ofInt64_eq]
  rfl


end MathlibFloat.AsmExtern
