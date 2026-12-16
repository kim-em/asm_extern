/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import AsmExtern

/-! # SSE rows and memory operands, through the attribute

As in `Subset.lean`: each program runs `movq %rdi, %rax; ret` from its entry, so it has a clean
proof of `Implements` for the identity on `UInt64`, and reaches the subset check. The offending directive comes
after the first `ret`, or is a constant, where no execution reaches it. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.FloatSubset

def id.prototype (x : UInt64) : UInt64 := x

/-- Proves `Implements p "f" id.prototype` for a program whose entry `f` runs
`movq %rdi, %rax; ret`. -/
macro "idf_proof" : tactic => `(tactic| (
  refine Implements.introConsts (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [SysVFn.Spec, entryArgs, argRegs, Holds,
      id.prototype]))

/-! ## Accepted -/

/-- SSE rows and a constant after the code, unreached. -/
def identF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss .LC(%rip), %xmm1
  addss %xmm1, %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0x80, 0x3f]⟩] : Program)

theorem identF.spec : Implements identF.prog "f" id.prototype := by idf_proof

@[asm_extern identF.spec] def identF := id.prototype

/-- The packed SSE2 rows, unreached: `movdqu` from a register, a constant and an indexed address,
`movdqa` and `pcmpeqb` between registers, and `pmovmskb` into a 32-bit register. -/
def packedOkF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movdqu %xmm1, %xmm0
  movdqu .LC(%rip), %xmm2
  movdqu 24(%rdi,%rcx), %xmm9
  movdqa %xmm2, %xmm3
  pcmpeqb %xmm0, %xmm3
  pmovmskb %xmm3, %edx
  ret
.LC:⸩ ++ ([.byteArray ⟨(List.range 16).toArray.map (·.toUInt8)⟩] : Program)

theorem packedOkF.spec : Implements packedOkF.prog "f" id.prototype := by idf_proof

@[asm_extern packedOkF.spec] def packedOkF := id.prototype

/-- The SSE bitwise rows between xmm registers, unreached. -/
def bitwiseF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  andps %xmm1, %xmm0
  andpd %xmm9, %xmm0
  andnps %xmm1, %xmm10
  andnpd %xmm1, %xmm0
  orps %xmm15, %xmm8
  orpd %xmm1, %xmm0
  xorps %xmm0, %xmm0
  xorpd %xmm1, %xmm0
  ret⸩

theorem bitwiseF.spec : Implements bitwiseF.prog "f" id.prototype := by idf_proof

@[asm_extern bitwiseF.spec] def bitwiseF := id.prototype

/-! ## Rejected -/

def storeProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss %xmm0, .LC(%rip)
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0]⟩] : Program)

theorem storeF.spec : Implements storeProg "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: stores are not allowed
-/
#guard_msgs in
@[asm_extern storeF.spec] def storeF := id.prototype

def storeGprF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movd %xmm0, (%rdi)
  ret⸩

theorem storeGprF.spec : Implements storeGprF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: stores are not allowed
-/
#guard_msgs in
@[asm_extern storeGprF.spec] def storeGprF := id.prototype

/-- A load based at `rsp`, outside the reservation (budget 0) and the stack arguments (none). -/
def loadF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss (%rsp), %xmm0
  ret⸩

theorem loadF.spec : Implements loadF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the 4-byte stack load at 0(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 0, outside the reservation [0, 0) and the stack arguments [8, 8)
-/
#guard_msgs in
@[asm_extern loadF.spec] def loadF := id.prototype

/-- An absolute address (no base register). -/
def absF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss 16(,%rcx,4), %xmm0
  ret⸩

theorem absF.spec : Implements absF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: a load needs a base register (absolute addresses are not allowed)
-/
#guard_msgs in
@[asm_extern absF.spec] def absF := id.prototype

/-- An indexed address with a label displacement. -/
def labelDispF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss .LC(%rax,%rcx,4), %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0]⟩] : Program)

theorem labelDispF.spec : Implements labelDispF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the displacement of an indexed load must be an integer (no labels)
-/
#guard_msgs in
@[asm_extern labelDispF.spec] def labelDispF := id.prototype

/-- `lea` of a label of the code. -/
def leaCodeF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
g:
  leaq g(%rip), %rcx
  ret⸩

theorem leaCodeF.spec : Implements leaCodeF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 4: `%rip`-relative addresses are not allowed
-/
#guard_msgs in
@[asm_extern leaCodeF.spec] def leaCodeF := id.prototype

/-- An integer store through a computed address. -/
def storeIdxF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movl %eax, (%r10,%rcx,4)
  ret⸩

theorem storeIdxF.spec : Implements storeIdxF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: memory destinations are not allowed
-/
#guard_msgs in
@[asm_extern storeIdxF.spec] def storeIdxF := id.prototype

/-- An integer arithmetic row with a memory destination (read-modify-write). -/
def aluRmwF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addq %rax, (%r10,%rcx,8)
  ret⸩

theorem aluRmwF.spec : Implements aluRmwF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: memory destinations are not allowed
-/
#guard_msgs in
@[asm_extern aluRmwF.spec] def aluRmwF := id.prototype

/-- A constant operand naming a code label. -/
def codeLabelF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
g:
  movss g(%rip), %xmm0
  ret⸩

theorem codeLabelF.spec : Implements codeLabelF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 4: `g(%rip)` must name a label after the last instruction (a constant)
-/
#guard_msgs in
@[asm_extern codeLabelF.spec] def codeLabelF := id.prototype

/-- A 4-byte load at the last 2 data bytes. -/
def spanF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss .LC2(%rip), %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0]⟩, .label ".LC2", .byteArray ⟨#[0, 0]⟩] : Program)

theorem spanF.spec : Implements spanF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the 4-byte load at label `.LC2` does not lie inside the constants
-/
#guard_msgs in
@[asm_extern spanF.spec] def spanF := id.prototype

/-- Data before the last instruction. -/
def earlyDataF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0]⟩] : Program) ++ ⸨prog|
  ret⸩

theorem earlyDataF.spec : Implements earlyDataF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: data must follow the last instruction (the routine's constants)
-/
#guard_msgs in
@[asm_extern earlyDataF.spec] def earlyDataF := id.prototype

/-- A jump to a constant's label. -/
def jumpDataF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jmp .LC
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0xc3]⟩] : Program)

theorem jumpDataF.spec : Implements jumpDataF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: label `.LC` follows the last instruction, so jumping to it falls off the end of the routine
-/
#guard_msgs in
@[asm_extern jumpDataF.spec] def jumpDataF := id.prototype

def packedF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addps %xmm1, %xmm0
  ret⸩

theorem packedF.spec : Implements packedF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `addps` is outside the profile (only the SSE/SSE2 scalar and bitwise rows, `movdqu`, `movdqa`, `pcmpeqb` and `pmovmskb` are admitted)
-/
#guard_msgs in
@[asm_extern packedF.spec] def packedF := id.prototype

/-- The memory form of a bitwise row (it checks 16-byte alignment). -/
def bitwiseMemF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  andps .LC(%rip), %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

theorem bitwiseMemF.spec : Implements bitwiseMemF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `andps` from memory is not admitted yet
-/
#guard_msgs in
@[asm_extern bitwiseMemF.spec] def bitwiseMemF := id.prototype

/-- The SSE2 integer bitwise rows are not admitted. -/
def pxorF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  pxor %xmm1, %xmm0
  ret⸩

theorem pxorF.spec : Implements pxorF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `pxor` is outside the profile (only the SSE/SSE2 scalar and bitwise rows, `movdqu`, `movdqa`, `pcmpeqb` and `pmovmskb` are admitted)
-/
#guard_msgs in
@[asm_extern pxorF.spec] def pxorF := id.prototype

def vexF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  vmovdqu %xmm1, %xmm0
  ret⸩

theorem vexF.spec : Implements vexF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `vmovdqu` is outside the profile (only the SSE/SSE2 scalar and bitwise rows, `movdqu`, `movdqa`, `pcmpeqb` and `pmovmskb` are admitted)
-/
#guard_msgs in
@[asm_extern vexF.spec] def vexF := id.prototype

def highXmmF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss %xmm16, %xmm0
  ret⸩

theorem highXmmF.spec : Implements highXmmF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `%xmm16`–`%xmm31` need an EVEX encoding (not in x86-64-v1)
-/
#guard_msgs in
@[asm_extern highXmmF.spec] def highXmmF := id.prototype

/-- `movdqa` from an address that is not a constant, whose alignment the profile does not know. -/
def movdqaMemF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movdqa (%rdi), %xmm0
  ret⸩

theorem movdqaMemF.spec : Implements movdqaMemF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `movdqa` from memory needs a 16-byte aligned operand, so its source must be a constant `L(%rip)`
-/
#guard_msgs in
@[asm_extern movdqaMemF.spec] def movdqaMemF := id.prototype

/-- `pcmpeqb` from an address that is not a constant, whose alignment the profile does not know. -/
def pcmpeqbMemF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  pcmpeqb (%rdi), %xmm0
  ret⸩

theorem pcmpeqbMemF.spec : Implements pcmpeqbMemF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `pcmpeqb` from memory needs a 16-byte aligned operand, so its source must be a constant `L(%rip)`
-/
#guard_msgs in
@[asm_extern pcmpeqbMemF.spec] def pcmpeqbMemF := id.prototype

/-- A `movdqu` store. -/
def movdquStoreF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movdqu %xmm0, (%rdi)
  ret⸩

theorem movdquStoreF.spec : Implements movdquStoreF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: stores are not allowed
-/
#guard_msgs in
@[asm_extern movdquStoreF.spec] def movdquStoreF := id.prototype

/-- A 16-byte constant load past the end of the constants. -/
def movdquSpanF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movdqu .LC(%rip), %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

theorem movdquSpanF.spec : Implements movdquSpanF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the 16-byte load at label `.LC` does not lie inside the constants
-/
#guard_msgs in
@[asm_extern movdquSpanF.spec] def movdquSpanF := id.prototype

/-- `pmovmskb` into a 64-bit register. -/
def pmovmskb64F.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  pmovmskb %xmm0, %rdx
  ret⸩

theorem pmovmskb64F.spec : Implements pmovmskb64F.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `pmovmskb` is admitted with a 32-bit destination only (`as` encodes the 64-bit form as the 32-bit one)
-/
#guard_msgs in
@[asm_extern pmovmskb64F.spec] def pmovmskb64F := id.prototype

/-- `pmovmskb` into `esp`. -/
def pmovmskbRspF.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  pmovmskb %xmm0, %esp
  ret⸩

theorem pmovmskbRspF.spec : Implements pmovmskbRspF.prog "f" id.prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `rsp` may not be written
-/
#guard_msgs in
@[asm_extern pmovmskbRspF.spec] def pmovmskbRspF := id.prototype

end AsmExternTests.FloatSubset
