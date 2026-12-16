/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
public import AsmExtern

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

/-! # Constant pools in compiler output

`PickGcc.s` and `PickClang.s` are the unedited output of `gcc -O2 -S Pick.c` (GCC 11.5.0) and
`clang -O2 -fPIC -S Pick.c` (clang 15.0.7). Both keep the two `double` constants of `pick` in a
`.rodata.cst*` section: GCC after the routine, as two `.long` pairs at `.LC0` and `.LC1`, and
clang before it, as two `.quad`s at `.LCPI0_0`. `include_asm` places them after the last
instruction, as the program's constants. GCC's code loads each at `L(%rip)`; clang's indexes the
table after a `leaq`. (Without `-fPIC`, clang indexes it at an absolute address, which the
profile refuses.) -/

public section

namespace AsmExternTests.ConstPool

/-- `1.5` if the low bit of `b` is set, and `0.25` otherwise. -/
def pick.prototype (b : UInt64) : Float :=
  if b &&& 1 != 0 then Float.ofBits 0x3ff8000000000000 else Float.ofBits 0x3fd0000000000000

def gcc.prog : Program := include_asm "PickGcc.s"

example : gcc.prog = ⸨prog|
pick:
.LFB0:
  andl $1, %edi
  movsd .LC0(%rip), %xmm0
  jne .L1
  movsd .LC1(%rip), %xmm0
.L1:
  ret
.LFE0:
⸩ ++ ([.label ".LC0", .byteArray ⟨#[0, 0, 0, 0, 0, 0, 0xf8, 0x3f]⟩,
  .label ".LC1", .byteArray ⟨#[0, 0, 0, 0, 0, 0, 0xd0, 0x3f]⟩] : Program) := rfl

def clang.prog : Program := include_asm "PickClang.s"

example : clang.prog = ⸨prog|
pick:
  xorl %eax, %eax
  testb $1, %dil
  sete %al
  leaq .LCPI0_0(%rip), %rcx
  movsd (%rcx,%rax,8), %xmm0
  retq
.Lfunc_end0:
⸩ ++ ([.label ".LCPI0_0",
  .byteArray ⟨#[0, 0, 0, 0, 0, 0, 0xf8, 0x3f, 0, 0, 0, 0, 0, 0, 0xd0, 0x3f]⟩] : Program) := rfl

/-- The test of `b`'s low bit at 32 bits (`andl $1, %edi`), as the prototype's. -/
theorem low_bit (b : UInt64) :
    (BitVec.setWidth 32 b.toBitVec &&& 1#32 = 0#32) ↔ (b &&& 1 != 0) = false := by
  simp only [bne_eq_false_iff_eq, BitVec.toNat_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    BitVec.toNat_and, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, UInt64.reduceToNat]
  lia

/-- GCC's routine: the loads at `.LC0` and `.LC1`, eight bytes apart. -/
theorem gcc.spec : Implements gcc.prog "pick" pick.prototype := by
  asm_exec
  simp only [pick.prototype]
  cases h : (b &&& 1 != 0)
  · simp only [(low_bit b).2 h, not_true_eq_false, ite_false, Bool.false_eq_true]
    simp only [get512_set512_self, F64.toBits_ofBits,
      setWidth_replaceLow_le _ _ (by decide : 64 ≤ 128) (by decide : 128 ≤ 512)]
    decide
  · simp only [mt (low_bit b).1 (by simp [h]), not_false_eq_true, ite_true]
    simp only [get512_set512_self, F64.toBits_ofBits,
      setWidth_replaceLow_le _ _ (by decide : 64 ≤ 128) (by decide : 128 ≤ 512)]
    decide

/-- The same test at 8 bits (`testb $1, %dil`). -/
theorem low_bit8 (b : UInt64) :
    (BitVec.setWidth 8 b.toBitVec &&& 1#8 == 0#8) = !(b &&& 1 != 0) := by
  have h := low_bit b
  simp only [BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_setWidth, Nat.and_one_is_mod,
    BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] at h ⊢
  cases hb : (b &&& 1 != 0) <;> simp only [hb] at h <;> simp <;> lia

/-- Clang's routine: an indexed load from the table, whose bounds goal the proof closes. -/
theorem clang.spec : Implements clang.prog "pick" pick.prototype := by
  asm_exec
  case bound =>
    simp only [BitVec.xor_self, BitVec.setWidth_zero]
    cases (BitVec.setWidth 8 t.regs.rdi.toBitVec &&& 1#8 == 0#8) <;> decide
  simp only [pick.prototype, BitVec.xor_self, BitVec.setWidth_zero, low_bit8]
  cases b &&& 1 != 0 <;> decide

/-- Linked and run by `Main`, as is `pickClang`. -/
@[asm_extern gcc.spec] def pickGcc := pick.prototype

@[asm_extern clang.spec] def pickClang := pick.prototype

end AsmExternTests.ConstPool
