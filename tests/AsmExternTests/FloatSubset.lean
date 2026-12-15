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

def id_prototype (x : UInt64) : UInt64 := x

/-- Proves `Implements p "f" id_prototype` for a program whose entry `f` runs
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
      id_prototype]))

/-! ## Accepted -/

/-- SSE rows and a constant after the code, unreached. -/
def okProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss .LC(%rip), %xmm1
  addss %xmm1, %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0x80, 0x3f]⟩] : Program)

theorem ok_spec : Implements okProg "f" id_prototype := by idf_proof

@[asm_extern ok_spec] def identF := id_prototype

/-! ## Rejected -/

def storeProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss %xmm0, .LC(%rip)
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0]⟩] : Program)

theorem store_spec : Implements storeProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: stores are not allowed
-/
#guard_msgs in
@[asm_extern store_spec] def storeF := id_prototype

def storeGprProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movd %xmm0, (%rdi)
  ret⸩

theorem storeGpr_spec : Implements storeGprProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: stores are not allowed
-/
#guard_msgs in
@[asm_extern storeGpr_spec] def storeGprF := id_prototype

/-- A load based at `rsp`, outside the reservation (budget 0) and the stack arguments (none). -/
def loadProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss (%rsp), %xmm0
  ret⸩

theorem load_spec : Implements loadProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the 4-byte stack load at 0(%rsp) lies outside the reservation [rsp - 0, rsp) and the stack arguments [rsp + 8, rsp + 8)
-/
#guard_msgs in
@[asm_extern load_spec] def loadF := id_prototype

/-- An absolute address (no base register). -/
def absProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss 16(,%rcx,4), %xmm0
  ret⸩

theorem abs_spec : Implements absProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: a load needs a base register (absolute addresses are not allowed)
-/
#guard_msgs in
@[asm_extern abs_spec] def absF := id_prototype

/-- An indexed address with a label displacement. -/
def labelDispProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss .LC(%rax,%rcx,4), %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0]⟩] : Program)

theorem labelDisp_spec : Implements labelDispProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the displacement of an indexed load must be an integer (no labels)
-/
#guard_msgs in
@[asm_extern labelDisp_spec] def labelDispF := id_prototype

/-- `lea` of a label of the code. -/
def leaCodeProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
g:
  leaq g(%rip), %rcx
  ret⸩

theorem leaCode_spec : Implements leaCodeProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 4: `%rip`-relative addresses are not allowed
-/
#guard_msgs in
@[asm_extern leaCode_spec] def leaCodeF := id_prototype

/-- An integer store through a computed address. -/
def storeIdxProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movl %eax, (%r10,%rcx,4)
  ret⸩

theorem storeIdx_spec : Implements storeIdxProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: memory operands are not allowed
-/
#guard_msgs in
@[asm_extern storeIdx_spec] def storeIdxF := id_prototype

/-- An integer arithmetic row with a memory source (only `mov` loads). -/
def aluLoadProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addq (%r10,%rcx,8), %rax
  ret⸩

theorem aluLoad_spec : Implements aluLoadProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: memory operands are not allowed
-/
#guard_msgs in
@[asm_extern aluLoad_spec] def aluLoadF := id_prototype

/-- A constant operand naming a code label. -/
def codeLabelProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
g:
  movss g(%rip), %xmm0
  ret⸩

theorem codeLabel_spec : Implements codeLabelProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 4: `g(%rip)` must name a label after the last instruction (a constant)
-/
#guard_msgs in
@[asm_extern codeLabel_spec] def codeLabelF := id_prototype

/-- A 4-byte load at the last 2 data bytes. -/
def spanProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss .LC2(%rip), %xmm0
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0, 0]⟩, .label ".LC2", .byteArray ⟨#[0, 0]⟩] : Program)

theorem span_spec : Implements spanProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: the 4-byte load at label `.LC2` does not lie inside the constants
-/
#guard_msgs in
@[asm_extern span_spec] def spanF := id_prototype

/-- Data before the last instruction. -/
def earlyDataProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0]⟩] : Program) ++ ⸨prog|
  ret⸩

theorem earlyData_spec : Implements earlyDataProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: data must follow the last instruction (the routine's constants)
-/
#guard_msgs in
@[asm_extern earlyData_spec] def earlyDataF := id_prototype

/-- A jump to a constant's label. -/
def jumpDataProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jmp .LC
  ret
.LC:⸩ ++ ([.byteArray ⟨#[0xc3]⟩] : Program)

theorem jumpData_spec : Implements jumpDataProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: label `.LC` follows the last instruction, so jumping to it falls off the end of the routine
-/
#guard_msgs in
@[asm_extern jumpData_spec] def jumpDataF := id_prototype

def packedProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addps %xmm1, %xmm0
  ret⸩

theorem packed_spec : Implements packedProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `addps` is outside the profile (only the SSE/SSE2 scalar rows are admitted)
-/
#guard_msgs in
@[asm_extern packed_spec] def packedF := id_prototype

def vexProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  vmovdqu %xmm1, %xmm0
  ret⸩

theorem vex_spec : Implements vexProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `vmovdqu` is outside the profile (only the SSE/SSE2 scalar rows are admitted)
-/
#guard_msgs in
@[asm_extern vex_spec] def vexF := id_prototype

def highXmmProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movss %xmm16, %xmm0
  ret⸩

theorem highXmm_spec : Implements highXmmProg "f" id_prototype := by idf_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `%xmm16`–`%xmm31` need an EVEX encoding (not in x86-64-v1)
-/
#guard_msgs in
@[asm_extern highXmm_spec] def highXmmF := id_prototype

end AsmExternTests.FloatSubset
