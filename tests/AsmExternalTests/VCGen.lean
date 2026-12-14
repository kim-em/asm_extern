/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal

/-! # `asm_vcgen`: branches, the goals it leaves, the routines it rejects, and objects with type
arguments -/

open Kraken.X64 AsmExternal

namespace AsmExternalTests.VCGen

def id_prototype (x : UInt64) : UInt64 := x

/-! ## Branches -/

def nonzero_prototype (x : UInt64) : UInt64 := if x = 0 then 1 else x

/-- A conditional jump: `asm_vcgen` splits it, and closes both paths. -/
def nonzeroProg : Program := ⸨prog|
nonzero:
  movq %rdi, %rax
  testq %rdi, %rdi
  jne .Ldone
  movq $1, %rax
.Ldone:
  ret⸩

#guard_msgs (drop info, check all) in
theorem nonzero_spec : Implements nonzeroProg "nonzero" nonzero_prototype := by asm_vcgen

/-! ## The goal it leaves -/

/-- A prototype that `simp` does not see is equal to the routine's result. -/
def double_prototype (x : UInt64) : UInt64 := 2 * x

def doubleProg : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

-- The functional goal is an equation in `BitVec`, in terms of the prototype's argument `x`.
#guard_msgs (drop info, check all) in
theorem double_spec : Implements doubleProg "double" double_prototype := by
  asm_vcgen
  guard_target = x.toBitVec + x.toBitVec = (double_prototype x).toBitVec
  simp [double_prototype]
  bv_omega

-- A routine that does not use its stack reservation implements its function with any budget.
#guard_msgs (drop info, check all) in
theorem double_spec64 : Implements (stack := 64) doubleProg "double" double_prototype := by
  asm_vcgen
  simp [double_prototype]
  bv_omega

/-! ## Rejected -/

def storeProg : Program := ⸨prog|
f:
  movq %rdi, -8(%rsp)
  movq %rdi, %rax
  ret⸩

/--
error: asm_vcgen: symbolic execution left a side condition it could not prove, most likely from a memory access. asm_vcgen handles routines whose only memory accesses are the `ret` and, in the float profile, loads from the routine's constants and its object arguments. The side condition:
  List UInt8
-/
#guard_msgs (drop info, check all) in
example : Implements storeProg "f" id_prototype := by asm_vcgen

def clobberProg : Program := ⸨prog|
f:
  movq %rdi, %rbx
  movq %rdi, %rax
  ret⸩

/--
error: asm_vcgen: could not show that the callee-saved registers (rbx, rbp, r12-r15) are preserved

goals remain
-/
#guard_msgs (drop info, check all) in
example : Implements clobberProg "f" id_prototype := by asm_vcgen

def loopProg : Program := ⸨prog|
f:
  movq %rdi, %rax
.Lloop:
  subq $1, %rax
  jne .Lloop
  ret⸩

/--
error: asm_vcgen: the routine has a loop (a path reaches instruction 2 twice). asm_vcgen handles routines without loops
-/
#guard_msgs (drop info, check all) in
example : Implements loopProg "f" id_prototype := by asm_vcgen

/--
error: asm_vcgen: the entry label is not a label of the program, or the stack budget is above `maxStack`

Tactic `decide` proved that the proposition
  "g" ∈ Kraken.Program.labels clobberProg
is false
-/
#guard_msgs (drop info, check all) in
example : Implements clobberProg "g" id_prototype := by asm_vcgen

/--
error: asm_vcgen: the goal must be `Implements prog entry f` or `ImplementsFloat prog entry f`, but it is
  1 + 1 = 2
-/
#guard_msgs in
example : 1 + 1 = 2 := by asm_vcgen

/-- A routine with an object argument and a stack budget. -/
def sizeProg : Program := ⸨prog|
size:
  movq 8(%rdi), %rax
  ret⸩

def size_prototype (a : @& ByteArray) : UInt64 := a.size.toUInt64

/--
error: asm_vcgen: a routine with object arguments must have no stack budget and no stack arguments
-/
#guard_msgs in
example : ImplementsFloat (stack := 16) sizeProg "size" size_prototype := by asm_vcgen

/-! ## Objects with a type argument, before or after -/

def sizeT_prototype (_β : Type) (a : @& ByteArray) : UInt64 := a.size.toUInt64
def sizeT'_prototype (a : @& ByteArray) (_β : Type) : UInt64 := a.size.toUInt64

#guard_msgs (drop info, check all) in
theorem sizeT_spec : ImplementsFloat sizeProg "size" sizeT_prototype := by asm_vcgen

#guard_msgs (drop info, check all) in
theorem sizeT'_spec : ImplementsFloat sizeProg "size" sizeT'_prototype := by asm_vcgen

end AsmExternalTests.VCGen
