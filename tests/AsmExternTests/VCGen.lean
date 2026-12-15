/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # `asm_vcgen`: branches, the goals it leaves, the routines it rejects, and objects with type
arguments -/

open Kraken.X64 AsmExtern

namespace AsmExternTests.VCGen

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
error: asm_vcgen: the routine has a loop (a path reaches instruction 3 twice). asm_vcgen runs a loop given as a block spec with an invariant (`Block.loop`)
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

/-! ## Two-word comparisons and products

The carry of `sbb` is the comparison with the borrow in (`AsmExtern.VCGen.sbb_borrow_eq`), and a
two-word comparison is one over numbers by `AsmExtern.VCGen.lt_add_borrow_iff`. The high word of
`mulq` is the product divided by `2 ^ 64`. The prototype of the comparison is not reduced by the
kernel while `asm_vcgen` shapes the goal (its `2 ^ 64` would take a long time). -/

def lt128_prototype (a0 a1 b0 b1 : UInt64) : Bool :=
  decide (a1.toNat * 2 ^ 64 + a0.toNat < b1.toNat * 2 ^ 64 + b0.toNat)

def lt128Prog : Program := ⸨prog|
lt128:
  cmpq %rdx, %rdi
  sbbq %rcx, %rsi
  setb %al
  ret⸩

theorem lt128_spec : Implements lt128Prog "lt128" lt128_prototype := by
  asm_vcgen
  subst hc
  simp only [lt128_prototype, ← UInt64.toNat_toBitVec, AsmExtern.VCGen.lt_add_borrow_iff]

def mulhi_prototype (a b : UInt64) : UInt64 := (a.toNat * b.toNat / 2 ^ 64).toUInt64

def mulhiProg : Program := ⸨prog|
mulhi:
  movq %rdi, %rax
  mulq %rsi
  movq %rdx, %rax
  ret⸩

/-- `mul` writes `rdx:rax` at 64 bits (Kraken's test of its width is decided as it runs). -/
theorem mulhi_spec : Implements mulhiProg "mulhi" mulhi_prototype := by
  asm_vcgen

/-! ## `kclean` -/

example (x : UInt64) : BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toBitVec.toNat >>> 0)).toNat >>> 0) =
    x.toBitVec := by
  kclean

example : ((Width.W64 == Width.W8) = true) = False := by kclean

example (a b : BitVec 64) :
    (((a - b).toNat : Int) != (a.toNat : Int) - (b.toNat : Int)) = decide (a < b) := by
  kclean

example (a b : BitVec 64) :
    BitVec.ofInt 64 (((a.toNat : Int) * (b.toNat : Int)) >>> 64) =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  kclean

/-- After `kclean`, a number is `x.toNat`, so a hypothesis about `x.toNat` applies. -/
example (x : UInt64) (h : x.toNat < 10) : x.toBitVec.toNat < 10 := by
  kclean
  exact h

/-- A product with a 64-bit literal: `kclean` leaves it a product (no `BitVec.toNat_mul`), and the
kernel checks the result at the default limits. -/
def mulk_prototype (x : UInt64) : UInt64 := x * 0x9E3779B97F4A7C15

def mulkProg : Program := ⸨prog|
mulk:
  movabsq $0x9E3779B97F4A7C15, %rax
  imulq %rdi, %rax
  ret⸩

theorem mulk_spec : Implements mulkProg "mulk" mulk_prototype := by
  asm_vcgen

example (x : BitVec 64) (h : x * 0x9E3779B97F4A7C15#64 = 7#64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) * 0x9E3779B97F4A7C15#64 =
      7#64 := by
  kclean
  exact h

/-- `kclose` closes what `kclean` leaves, and succeeds when `kclean` closes the goal itself. -/
example (x : UInt64) (h : x.toNat < 10) : x.toBitVec.toNat < 11 := by kclose

example : ((Width.W32 == Width.W32) = true) := by kclose

/-- `movaps` between registers: `kstep` unfolds its operands and the write. -/
def through_prototype (x : UInt64) : UInt64 := x

def throughProg : Program := ⸨prog|
through:
  movq %rdi, %xmm0
  movaps %xmm0, %xmm1
  movq %xmm1, %rax
  ret⸩

theorem through_spec : ImplementsFloat throughProg "through" through_prototype := by
  asm_vcgen

end AsmExternTests.VCGen
