/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # `asm_exec`: branches, the goals it leaves, the routines it rejects, and objects with a stack
budget, stack arguments or type arguments -/

open Kraken.X64 AsmExtern

namespace AsmExternTests.Exec

def id.prototype (x : UInt64) : UInt64 := x

/-! ## Branches -/

def nonzero.prototype (x : UInt64) : UInt64 := if x = 0 then 1 else x

/-- A conditional jump: `asm_exec` splits it, and closes both paths. -/
def nonzero.prog : Program := ⸨prog|
nonzero:
  movq %rdi, %rax
  testq %rdi, %rdi
  jne .Ldone
  movq $1, %rax
.Ldone:
  ret⸩

#guard_msgs (drop info, check all) in
theorem nonzero.spec : Implements nonzero.prog "nonzero" nonzero.prototype := by asm_exec

/-! ## The goal it leaves -/

/-- A prototype that `simp` does not see is equal to the routine's result. -/
def double.prototype (x : UInt64) : UInt64 := 2 * x

def double.prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

-- The functional goal is an equation in `BitVec`, in terms of the prototype's argument `x`.
#guard_msgs (drop info, check all) in
theorem double.spec : Implements double.prog "double" double.prototype := by
  asm_exec
  guard_target = x.toBitVec + x.toBitVec = (double.prototype x).toBitVec
  simp [double.prototype]
  bv_omega

-- A routine that does not use its stack reservation implements its function with any budget.
#guard_msgs (drop info, check all) in
theorem double_spec64 : Implements (stack := 64) double.prog "double" double.prototype := by
  asm_exec
  simp [double.prototype]
  bv_omega

/-! ## A prototype given as a lambda -/

def idProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩

/-- The prototype is a lambda, not a constant, so there is nothing to unfold (#102). -/
example : Implements idProg "f" (fun (x : UInt64) => x) := by asm_exec

/-- The same, with a functional goal that needs the fixed `simp` lemmas. -/
example : Implements nonzero.prog "nonzero" (fun (x : UInt64) => if x = 0 then 1 else x) := by
  asm_exec

/-! ## Rejected -/

def storeProg : Program := ⸨prog|
f:
  movq %rdi, -8(%rsp)
  movq %rdi, %rax
  ret⸩

/--
error: asm_exec: the program is not admitted by the profile with stack budget 0 and 0 stack argument words

Tactic `decide` proved that the proposition
  Profile.admitsRows storeProg "f" [Profile.Cap.bmi2, Profile.Cap.adx] = true
is false
-/
#guard_msgs (drop info, check all) in
example : Implements storeProg "f" id.prototype := by asm_exec

def clobberProg : Program := ⸨prog|
f:
  movq %rdi, %rbx
  movq %rdi, %rax
  ret⸩

/--
error: asm_exec: could not show that the callee-saved registers (rbx, rbp, r12-r15) are preserved

goals remain
-/
#guard_msgs (drop info, check all) in
example : Implements clobberProg "f" id.prototype := by asm_exec

def loopProg : Program := ⸨prog|
f:
  movq %rdi, %rax
.Lloop:
  subq $1, %rax
  jne .Lloop
  ret⸩

/--
error: asm_exec: the routine has a loop (a path reaches instruction 3 twice). asm_exec runs a loop given as a block spec with an invariant (`Block.loop`)
-/
#guard_msgs (drop info, check all) in
example : Implements loopProg "f" id.prototype := by asm_exec

/--
error: asm_exec: the entry label is not a label of the program, the stack budget is above `maxStack`, the number of stack arguments is above `maxStackArgs`, or the program has constants

Tactic `decide` proved that the proposition
  "g" ∈ Kraken.Program.labels clobberProg
is false
-/
#guard_msgs (drop info, check all) in
example : Implements clobberProg "g" id.prototype := by asm_exec

/--
error: asm_exec: the goal must be `Implements prog entry f`, but it is
  1 + 1 = 2
-/
#guard_msgs in
example : 1 + 1 = 2 := by asm_exec

/-! ## Objects with a stack budget or stack arguments

The object facts are about a part `m_pre` of the caller's frame, so a load from an object after a
store to the stack still reads them. -/

def sizeProg : Program := ⸨prog|
size:
  movq 8(%rdi), %rax
  ret⸩

def size.prototype (a : @& ByteArray) : UInt64 := a.size.toUInt64

#guard_msgs (drop info, check all) in
example : Implements (stack := 16) sizeProg "size" size.prototype := by asm_exec

/-- A store to the stack, then a load from the object and one from the stack. -/
def spill.prog : Program := ⸨prog|
spill:
  movq %rsi, -8(%rsp)
  movq 8(%rdi), %rax
  movq -8(%rsp), %rdx
  addq %rdx, %rax
  ret⸩

def spill.prototype (a : @& ByteArray) (x : UInt64) : UInt64 := a.size.toUInt64 + x

#guard_msgs (drop info, check all) in
theorem spill.spec : Implements (stack := 8) spill.prog "spill" spill.prototype := by
  asm_exec

/-- An object in `rdi` and the seventh argument on the stack. -/
def seventh.prog : Program := ⸨prog|
seventh:
  movq 8(%rdi), %rax
  movq 8(%rsp), %rcx
  addq %rcx, %rax
  ret⸩

def seventh.prototype (a : @& ByteArray) (_b _c _d _e _f : UInt64) (g : UInt64) : UInt64 :=
  a.size.toUInt64 + g

#guard_msgs (drop info, check all) in
theorem seventh.spec : Implements (stackArgs := 1) seventh.prog "seventh" seventh.prototype := by
  asm_exec

/-- An object, a stack budget and a 16-byte aligned load from the constants
(`Implements.introObjArgsAligned`). -/
def alignedSpill.prog : Program := ⸨prog|
aligned_spill:
  movq %rsi, -8(%rsp)
  movaps .LCk(%rip), %xmm1
  movq %xmm1, %rax
  movq 8(%rdi), %rcx
  addq %rcx, %rax
  movq -8(%rsp), %rdx
  addq %rdx, %rax
  ret
.LCk:
⸩ ++ ([.byteArray ⟨#[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩] : Program)

def alignedSpill.prototype (a : @& ByteArray) (x : UInt64) : UInt64 :=
  x + (a.size.toUInt64 + 7)

#guard_msgs (drop info, check all) in
theorem alignedSpill.spec :
    Implements (stack := 8) alignedSpill.prog "aligned_spill" alignedSpill.prototype := by
  asm_exec
  rw [alignedSpill.prototype, UInt64.toBitVec_add, UInt64.toBitVec_add]
  rfl

/-! ## Objects with a type argument, before or after -/

def sizeT.prototype (_β : Type) (a : @& ByteArray) : UInt64 := a.size.toUInt64
def sizeT'_prototype (a : @& ByteArray) (_β : Type) : UInt64 := a.size.toUInt64

#guard_msgs (drop info, check all) in
theorem sizeT.spec : Implements sizeProg "size" sizeT.prototype := by asm_exec

#guard_msgs (drop info, check all) in
theorem sizeT'_spec : Implements sizeProg "size" sizeT'_prototype := by asm_exec

/-! ## Two-word comparisons and products

The carry of `sbb` is the comparison with the borrow in (`AsmExtern.Exec.sbb_borrow_eq`), and a
two-word comparison is one over numbers by `AsmExtern.Exec.lt_add_borrow_iff`. The high word of
`mulq` is the product divided by `2 ^ 64`. The prototype of the comparison is not reduced by the
kernel while `asm_exec` shapes the goal (its `2 ^ 64` would take a long time). -/

def lt128.prototype (a0 a1 b0 b1 : UInt64) : Bool :=
  decide (a1.toNat * 2 ^ 64 + a0.toNat < b1.toNat * 2 ^ 64 + b0.toNat)

def lt128.prog : Program := ⸨prog|
lt128:
  cmpq %rdx, %rdi
  sbbq %rcx, %rsi
  setb %al
  ret⸩

theorem lt128.spec : Implements lt128.prog "lt128" lt128.prototype := by
  asm_exec
  subst hc
  simp only [lt128.prototype, ← UInt64.toNat_toBitVec, AsmExtern.Exec.lt_add_borrow_iff]

def mulhi.prototype (a b : UInt64) : UInt64 := (a.toNat * b.toNat / 2 ^ 64).toUInt64

def mulhi.prog : Program := ⸨prog|
mulhi:
  movq %rdi, %rax
  mulq %rsi
  movq %rdx, %rax
  ret⸩

/-- `mul` writes `rdx:rax` at 64 bits (Kraken's test of its width is decided as it runs). -/
theorem mulhi.spec : Implements mulhi.prog "mulhi" mulhi.prototype := by
  asm_exec

/-! ## `asm_clean` -/

example (x : UInt64) : BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toBitVec.toNat >>> 0)).toNat >>> 0) =
    x.toBitVec := by
  asm_clean

example : ((Width.W64 == Width.W8) = true) = False := by asm_clean

example (a b : BitVec 64) :
    (((a - b).toNat : Int) != (a.toNat : Int) - (b.toNat : Int)) = decide (a < b) := by
  asm_clean

example (a b : BitVec 64) :
    BitVec.ofInt 64 (((a.toNat : Int) * (b.toNat : Int)) >>> 64) =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  asm_clean

/-- After `asm_clean`, a number is `x.toNat`, so a hypothesis about `x.toNat` applies. -/
example (x : UInt64) (h : x.toNat < 10) : x.toBitVec.toNat < 10 := by
  asm_clean
  exact h

/-- A product with a 64-bit literal: `asm_clean` leaves it a product (no `BitVec.toNat_mul`), and the
kernel checks the result at the default limits. -/
def mulk.prototype (x : UInt64) : UInt64 := x * 0x9E3779B97F4A7C15

def mulk.prog : Program := ⸨prog|
mulk:
  movabsq $0x9E3779B97F4A7C15, %rax
  imulq %rdi, %rax
  ret⸩

theorem mulk.spec : Implements mulk.prog "mulk" mulk.prototype := by
  asm_exec

example (x : BitVec 64) (h : x * 0x9E3779B97F4A7C15#64 = 7#64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) * 0x9E3779B97F4A7C15#64 =
      7#64 := by
  asm_clean
  exact h

/-- `asm_close` closes what `asm_clean` leaves, and succeeds when `asm_clean` closes the goal itself. -/
example (x : UInt64) (h : x.toNat < 10) : x.toBitVec.toNat < 11 := by asm_close

example : ((Width.W32 == Width.W32) = true) := by asm_close

/-- `movaps` between registers: `kstep` unfolds its operands and the write. -/
def through.prototype (x : UInt64) : UInt64 := x

def through.prog : Program := ⸨prog|
through:
  movq %rdi, %xmm0
  movaps %xmm0, %xmm1
  movq %xmm1, %rax
  ret⸩

theorem through.spec : Implements through.prog "through" through.prototype := by
  asm_exec

end AsmExternTests.Exec
