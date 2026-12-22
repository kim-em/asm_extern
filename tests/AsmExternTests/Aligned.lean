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

/-! # Aligned 16-byte constant loads

`movaps`, `movapd`, `movdqa` and `pcmpeqb` from memory fault unless the address is a multiple
of 16. A program with such a load has `constAlign = 16`, so its statement is about the layouts
whose constants start at a multiple of 16 (`ConstsAligned`); the profile admits the load at a
constant `L(%rip)` whose offset in the constants is a multiple of 16, and `asm_exec` proves that
it does not fault. The emitter pads the code with zero bytes up to the next multiple of 16, and
the object check requires exactly those bytes.

`xorK` reads a 16-byte constant with `movaps` and its code is 16 bytes, so the padding is empty;
`addK` reads one with `movapd` (its code is 19 bytes, so the padding is 13 bytes). `subK` reads
one with `movdqa`, and `eqK` compares one with `pcmpeqb`. All four run in the test executable,
which is image-checked. The rejected forms are at the end. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

public section

namespace AsmExternTests.Aligned

namespace XorK

def prog : Program := ⸨prog|
xor_k:
  movaps .LCk(%rip), %xmm1
  movq %xmm1, %rax
  xorq %rdi, %rax
  ret
.LCk:
⸩ ++ ([.byteArray ⟨#[0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01,
        1, 2, 3, 4, 5, 6, 7, 8]⟩, .label ".LCnext", .byteArray ⟨#[0xff, 0xff, 0xff, 0xff]⟩] :
      Program)

def xorK.prototype (x : UInt64) : UInt64 := x ^^^ 0x0123456789abcdef

theorem admits : Profile.admits prog "xor_k" [] = true := by decide +kernel

theorem constAlign_prog : constAlign prog = 16 := by decide

theorem xorK.spec : Implements prog "xor_k" xorK.prototype := by
  asm_exec
  rw [xorK.prototype, UInt64.toBitVec_xor, BitVec.xor_comm]
  rfl

end XorK

@[asm_extern XorK.xorK.spec] def xorK := XorK.xorK.prototype

namespace AddK

def prog : Program := ⸨prog|
add_k:
  movapd .LCk(%rip), %xmm2
  movq %xmm2, %rax
  addq %rdi, %rax
  nop
  nop
  ret
.LCk:
⸩ ++ ([.byteArray ⟨#[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

def addK.prototype (x : UInt64) : UInt64 := x + 7

theorem admits : Profile.admits prog "add_k" [] = true := by decide +kernel

theorem addK.spec : Implements prog "add_k" addK.prototype := by
  asm_exec
  rw [addK.prototype, UInt64.toBitVec_add]
  rfl

end AddK

@[asm_extern AddK.addK.spec] def addK := AddK.addK.prototype

namespace SubK

def prog : Program := ⸨prog|
sub_k:
  movdqa .LCk(%rip), %xmm3
  movq %xmm3, %rax
  subq %rdi, %rax
  ret
.LCk:
⸩ ++ ([.byteArray ⟨#[100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

def subK.prototype (x : UInt64) : UInt64 := 100 - x

theorem admits : Profile.admits prog "sub_k" [] = true := by decide +kernel

theorem subK.spec : Implements prog "sub_k" subK.prototype := by
  asm_exec
  rw [subK.prototype, UInt64.toBitVec_sub]
  rfl

end SubK

@[asm_extern SubK.subK.spec] def subK := SubK.subK.prototype

namespace EqK

/-- The bytes of the constant: `1, 2, …, 8`, then eight bytes that are not zero. -/
def bytes : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9, 9, 9]

def prog : Program := ⸨prog|
eq_k:
  movq %rdi, %xmm0
  pcmpeqb .LCk(%rip), %xmm0
  pmovmskb %xmm0, %eax
  ret
.LCk:
⸩ ++ ([.byteArray ⟨bytes.toArray⟩] : Program)

/-- The mask of the bytes of `x` that equal those of the constant: bit `j` for byte `j`, with the
upper eight bytes of `x`, zero, never equal. -/
def eqK.prototype (x : UInt64) : UInt64 :=
  .ofBitVec (((x.toBitVec.setWidth 128).cmpeqBytes
    (BitVec.ofInt 128 (Int.ofBytes bytes))).byteMask.setWidth 64)

theorem admits : Profile.admits prog "eq_k" [] = true := by decide +kernel

/-- `pmovmskb` writes the 16-bit mask zero-extended to 32 bits, and the 32-bit write clears the
upper half. -/
theorem setWidth_mask (m : BitVec 16) : (m.setWidth 32).setWidth 64 = m.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := m.isLt
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show m.toNat < 2 ^ 32 by lia),
    Nat.mod_eq_of_lt (show m.toNat < 2 ^ 64 by lia)]

theorem eqK.spec : Implements prog "eq_k" eqK.prototype := by
  asm_exec
  simp only [eqK.prototype, bytes, List.drop_zero, List.take_succ_cons, List.take_zero]
  exact setWidth_mask _

end EqK

@[asm_extern EqK.eqK.spec] def eqK := EqK.eqK.prototype

/-- An aligned load at a later constant, at offset 16: admitted. -/
def second : Program := ⸨prog|
f:
  movaps .LCk(%rip), %xmm0
  ret
.LCpre:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, .label ".LCk",
      .byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

example : Profile.admits second "f" [] = true := by decide +kernel

/-! ## Rejected forms -/

/-- A constant at an offset that is not a multiple of 16. -/
def misaligned : Program := ⸨prog|
f:
  movaps .LCk(%rip), %xmm0
  ret
.LCpre:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, .label ".LCk",
      .byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

example : Profile.admits misaligned "f" [] = false := by decide +kernel

/--
info: Except.error "directive 1: the 16-byte aligned load at label `.LCk` is at offset 8 of the constants, which is not a multiple of 16"
-/
#guard_msgs in
#eval show Except String Unit from Emit.admitProgram misaligned "f" []

/-- A 16-byte load that runs past the end of the constants. -/
def short : Program := ⸨prog|
f:
  movaps .LCk(%rip), %xmm0
  ret
.LCk:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

example : Profile.admits short "f" [] = false := by decide +kernel

/--
info: Except.error "directive 1: the 16-byte load at label `.LCk` does not lie inside the constants"
-/
#guard_msgs in
#eval show Except String Unit from Emit.admitProgram short "f" []

/-- An aligned load through an indexed address, whose alignment the profile cannot know. -/
def indexed : Program := ⸨prog|
f:
  leaq .LCk(%rip), %rax
  movapd (%rax,%rdi,8), %xmm0
  ret
.LCk:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

example : Profile.admits indexed "f" [] = false := by decide +kernel

/--
info: Except.error "directive 2: `movapd` from memory needs a 16-byte aligned operand, so its source must be a constant `L(%rip)`"
-/
#guard_msgs in
#eval show Except String Unit from Emit.admitProgram indexed "f" []

/-- A load from the stack, whose alignment the profile does not track. -/
def stackLoad : Program := ⸨prog|
f:
  movaps -16(%rsp), %xmm0
  ret
⸩

example : Profile.admits stackLoad "f" [] 16 = false := by decide +kernel

/--
info: Except.error "directive 1: `movaps` from memory needs a 16-byte aligned operand, so its source must be a constant `L(%rip)`"
-/
#guard_msgs in
#eval show Except String Unit from Emit.admitProgram stackLoad "f" [] 16

/-- A store, which the profile never admits for `movaps`. -/
def store : Program := ⸨prog|
f:
  movaps %xmm0, -16(%rsp)
  ret
⸩

example : Profile.admits store "f" [] 16 = false := by decide +kernel

/--
info: Except.error "directive 1: stores are not allowed"
-/
#guard_msgs in
#eval show Except String Unit from Emit.admitProgram store "f" [] 16

/-! ## The emitted padding

The emitter places a `.fill` of zero bytes before the constants, whose count `as` evaluates to
0 for `xorK`, whose code is 16 bytes. A program without an aligned load has no padding. -/

/--
info: # asm_extern emitter 1: `xorK` in module `M`. Generated; do not edit.
	.section	.text.asm_extern_M_xorK,"ax",@progbits
	.p2align	4
	.globl	asm_extern_M_xorK
	.hidden	asm_extern_M_xorK
	.type	asm_extern_M_xorK,@function
asm_extern_M_xorK:
.Lasm_extern_M_xorK_0:
	movaps	.Lasm_extern_M_xorK_1(%rip), %xmm1
	movq	%xmm1, %rax
	xorq	%rdi, %rax
	ret
.Lasm_extern_M_xorK_code:
	.fill	(-(.Lasm_extern_M_xorK_code-asm_extern_M_xorK))&15, 1, 0
.Lasm_extern_M_xorK_1:
	.byte	239,205,171,137,103,69,35,1,1,2,3,4,5,6,7,8
.Lasm_extern_M_xorK_2:
	.byte	255,255,255,255
.Lasm_extern_M_xorK_end:
	.size	asm_extern_M_xorK, .Lasm_extern_M_xorK_end-asm_extern_M_xorK
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a",@note
	.p2align	3
	.long	4
	.long	16
	.long	5
	.asciz	"GNU"
	.long	0xc0000002
	.long	4
	.long	2
	.p2align	3
-/
#guard_msgs in
#eval IO.print ((Emit.emit "asm_extern_M_xorK" "xorK" "M" XorK.prog "xor_k" []).toOption.getD "")

end AsmExternTests.Aligned
