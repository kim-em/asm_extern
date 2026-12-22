/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
import Kraken.X64.Parser
public import AsmExtern

/-! # Sign-bit operations with the SSE bitwise rows

`fabs`, `fneg` and `copysign` on `Float`, written as clang -O2 compiles `fabs`, `-x` and
`copysign` (an `andps`, `xorps`, or `andps`, `andnps` and `orps`, with the masks in the
constants), with two changes. The mask is loaded with `movsd` and the bitwise row takes it from a
register, because the memory forms, which check 16-byte alignment, are not admitted. And the
result is tested with `ucomisd` against itself and replaced by the canonical NaN if it is a NaN,
because a `Float` result must be the bits of Lean's value (manual, "Float results and the
canonical NaN"). `copysign` also clears the sign of a NaN `y` first: every NaN argument denotes
Lean's one NaN, whose sign bit is clear, so a routine cannot depend on the sign of a NaN.

The proofs use `F64.pf_cmpRflags` (the parity flag of `ucomisd` is `isNaNBits`),
`F64.ofBits_and_abs` and `F64.ofBits_xor_neg`. `tests/floats/rawnan.c` calls the routines from C
with raw NaN patterns. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

public section

namespace AsmExternTests.SignBits

namespace Fabs

def prog : Program := ⸨prog|
fabs:
  movsd .LCabs(%rip), %xmm1
  andps %xmm1, %xmm0
  ucomisd %xmm0, %xmm0
  jnp .Ldone
  movabsq $0x7ff8000000000000, %rax
  movq %rax, %xmm0
.Ldone:
  ret
.LCabs:
⸩ ++ ([.byteArray ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]⟩] : Program)

def fabs.prototype (x : Float) : Float := x.abs

theorem fabs_admits : Profile.admits prog "fabs" [] = true := by decide +kernel

theorem fabs.spec : Implements prog "fabs" fabs.prototype := by
  asm_exec
  all_goals
    asm_clean at hb₁
    have hk : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0
        [255, 255, 255, 255, 255, 255, 255, 127]))) = 0x7fffffffffffffff#64 := by decide
    simp (disch := decide) only [hk, BitVec.setWidth_and, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, F64.pf_cmpRflags, Bool.or_self, Bool.not_eq_true', Bool.not_eq_false]
      at hb₁ ⊢
    subst hx
    simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, fabs.prototype]
    generalize BitVec.setWidth 64 (t.zmms.get512 RegMm.mm0) = b at hb₁ ⊢
  · exact F64.eq_toBits_of_canon (F64.canon_of_isNaNBits_eq_false hb₁) (F64.ofBits_and_abs b)
  · exact F64.eq_toBits_of_eq_canon (by rw [F64.canon_of_isNaNBits hb₁]; decide)
      (F64.ofBits_and_abs b)

end Fabs

namespace Fneg

def prog : Program := ⸨prog|
fneg:
  movsd .LCsign(%rip), %xmm1
  xorps %xmm1, %xmm0
  ucomisd %xmm0, %xmm0
  jnp .Ldone
  movabsq $0x7ff8000000000000, %rax
  movq %rax, %xmm0
.Ldone:
  ret
.LCsign:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩] : Program)

def fneg.prototype (x : Float) : Float := -x

theorem fneg_admits : Profile.admits prog "fneg" [] = true := by decide +kernel

theorem fneg.spec : Implements prog "fneg" fneg.prototype := by
  asm_exec
  all_goals
    asm_clean at hb₁
    have hk : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0
        [0, 0, 0, 0, 0, 0, 0, 128]))) = 0x8000000000000000#64 := by decide
    simp (disch := decide) only [hk, BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, F64.pf_cmpRflags, Bool.or_self, Bool.not_eq_true', Bool.not_eq_false]
      at hb₁ ⊢
    subst hx
    simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, fneg.prototype]
    generalize BitVec.setWidth 64 (t.zmms.get512 RegMm.mm0) = b at hb₁ ⊢
  · exact F64.eq_toBits_of_canon (F64.canon_of_isNaNBits_eq_false hb₁) (F64.ofBits_xor_neg b)
  · exact F64.eq_toBits_of_eq_canon (by rw [F64.canon_of_isNaNBits hb₁]; decide)
      (F64.ofBits_xor_neg b)

end Fneg

namespace Copysign

def prog : Program := ⸨prog|
copysign:
  ucomisd %xmm1, %xmm1
  jnp .Lsign
  xorps %xmm1, %xmm1
.Lsign:
  movsd .LCsign(%rip), %xmm2
  andps %xmm2, %xmm1
  andnps %xmm0, %xmm2
  orps %xmm1, %xmm2
  ucomisd %xmm2, %xmm2
  jnp .Ldone
  movabsq $0x7ff8000000000000, %rax
  movq %rax, %xmm2
.Ldone:
  movaps %xmm2, %xmm0
  ret
.LCsign:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩] : Program)

def copysign.prototype (x y : Float) : Float := if y.toBits.toBitVec.msb then -x.abs else x.abs

theorem copysign_admits : Profile.admits prog "copysign" [] = true := by decide +kernel

/-- The bits the routine computes before its NaN test: `|a|`, with the sign bit of `b`. -/
theorem sign_bits (a b : BitVec 64) :
    ~~~0x8000000000000000#64 &&& a ||| b &&& 0x8000000000000000#64 =
      if b.msb then (a &&& 0x7fffffffffffffff#64) ^^^ 0x8000000000000000#64
      else a &&& 0x7fffffffffffffff#64 := by
  have hm : (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 := by decide
  have hk : (0x7fffffffffffffff#64 : BitVec 64) = ~~~BitVec.twoPow 64 63 := by decide
  rw [hm, hk, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
  split
  · ext i hi
    by_cases h : i = 63 <;> simp [h, BitVec.getElem_twoPow]
  · rw [BitVec.or_zero, BitVec.and_comm]

/-- The value of those bits. -/
theorem ofBits_sign_bits (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (~~~0x8000000000000000#64 &&& a ||| b &&& 0x8000000000000000#64)) =
      if b.msb then -(Float.ofBits (.ofBitVec a)).abs else (Float.ofBits (.ofBitVec a)).abs := by
  rw [sign_bits]
  split <;> simp only [F64.ofBits_xor_neg, F64.ofBits_and_abs]

/-- With the sign of `y` cleared. -/
theorem ofBits_abs_bits (a : BitVec 64) :
    Float.ofBits (.ofBitVec (~~~0x8000000000000000#64 &&& a)) = (Float.ofBits (.ofBitVec a)).abs := by
  rw [show ~~~0x8000000000000000#64 = 0x7fffffffffffffff#64 by decide, BitVec.and_comm,
    F64.ofBits_and_abs]

theorem copysign.spec : Implements prog "copysign" copysign.prototype := by
  asm_exec
  all_goals
    asm_clean at *
    have hk : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0
        [0, 0, 0, 0, 0, 0, 0, 128]))) = 0x8000000000000000#64 := by decide
    simp (disch := decide) only [hk, BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_not,
      BitVec.xor_self, BitVec.zero_and, BitVec.or_zero,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, F64.pf_cmpRflags, Bool.or_self,
      Bool.not_eq_true', Bool.not_eq_false] at *
    subst hx hy
    simp only [copysign.prototype, F64.toBits_ofBits_ofBitVec] at *
    generalize BitVec.setWidth 64 (t.zmms.get512 RegMm.mm0) = a at *
    generalize BitVec.setWidth 64 (t.zmms.get512 RegMm.mm1) = b at *
  · rw [F64.canon_of_isNaNBits_eq_false hb₁]
    exact F64.eq_toBits_of_canon (F64.canon_of_isNaNBits_eq_false hb₂) (ofBits_sign_bits a b)
  · rw [F64.canon_of_isNaNBits_eq_false hb₁]
    exact F64.eq_toBits_of_eq_canon (by rw [F64.canon_of_isNaNBits hb₂]; decide)
      (ofBits_sign_bits a b)
  · rw [F64.canon_of_isNaNBits hb₁, show (0x7ff8000000000000#64).msb = false by decide]
    exact F64.eq_toBits_of_canon (F64.canon_of_isNaNBits_eq_false hb₃) (ofBits_abs_bits a)
  · rw [F64.canon_of_isNaNBits hb₁, show (0x7ff8000000000000#64).msb = false by decide]
    exact F64.eq_toBits_of_eq_canon (by rw [F64.canon_of_isNaNBits hb₃]; decide)
      (ofBits_abs_bits a)

end Copysign

end AsmExternTests.SignBits

namespace AsmExternTests.SignBits

@[asm_extern Fabs.fabs.spec] def fabs := Fabs.fabs.prototype

@[asm_extern Fneg.fneg.spec] def fneg := Fneg.fneg.prototype

@[asm_extern Copysign.copysign.spec] def copysign := Copysign.copysign.prototype

end AsmExternTests.SignBits
