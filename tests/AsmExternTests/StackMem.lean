/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Stack memory: red-zone spills and stack arguments

`mix` spills three of its arguments to the red zone and reloads them, at widths 8 and 4.
`wsum` takes eight `UInt64` arguments, the last two on the stack. Both are proved by
`asm_exec`. `xspill` spills through `movsd`/`movss` and reloads into integer registers. All
three are written with `asm_extern def`. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.StackMem

-- An integer signature, with stack memory.
asm_extern def mix (a b c : UInt64) : UInt64 := a * b + (a - b) + (c.toUInt32.toUInt64)
  implemented_by ⸨prog|
mix:
  movq %rdi, -8(%rsp)
  movq %rsi, -16(%rsp)
  movl %edx, -20(%rsp)
  movq %rdi, %rax
  imulq %rsi, %rax
  movq -16(%rsp), %rdi
  movq -8(%rsp), %rsi
  subq %rdi, %rsi
  movl -20(%rsp), %ecx
  addq %rsi, %rax
  addq %rcx, %rax
  ret
⸩ at "mix" (stack := 24)
  proof by
    asm_exec
    simp [mix.prototype]
    ac_rfl

-- Eight integer arguments: two stack argument words.
asm_extern def wsum (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) : UInt64 :=
    a0 + 2 * a1 + 3 * a2 + 4 * a3 + 5 * a4 + 6 * a5 + 7 * a6 + 8 * a7
  implemented_by ⸨prog|
wsum:
  movq %rdi, %rax
  imulq $2, %rsi, %rsi
  addq %rsi, %rax
  imulq $3, %rdx, %rdx
  addq %rdx, %rax
  imulq $4, %rcx, %rcx
  addq %rcx, %rax
  imulq $5, %r8, %r8
  addq %r8, %rax
  imulq $6, %r9, %r9
  addq %r9, %rax
  movq 8(%rsp), %r10
  imulq $7, %r10, %r10
  addq %r10, %rax
  movq 16(%rsp), %r11
  imulq $8, %r11, %r11
  addq %r11, %rax
  ret
⸩ at "wsum"
  proof by asm_exec

asm_extern def xspill (a b c : UInt64) : UInt64 := a + b + c.toUInt32.toUInt64
  implemented_by ⸨prog|
xspill:
  movq %rdi, %xmm0
  movsd %xmm0, -8(%rsp)
  movq %rsi, -16(%rsp)
  movl %edx, %eax
  movq %rax, %xmm2
  movss %xmm2, -20(%rsp)
  movsd -16(%rsp), %xmm1
  movss -20(%rsp), %xmm3
  movq -8(%rsp), %rax
  movq %xmm1, %rcx
  movq %xmm3, %rdx
  addq %rcx, %rax
  addq %rdx, %rax
  ret
⸩ at "xspill" (stack := 20)
  proof by
    asm_exec
    simp [xspill.prototype]
    ac_rfl

-- The statements that `asm_extern def` wrote.
example : Implements (stack := 24) mix.prog "mix" mix.prototype := mix.spec
example : Implements (stackArgs := 2) wsum.prog "wsum" wsum.prototype := wsum.spec

end AsmExternTests.StackMem

/-! ## Rejections -/

namespace AsmExternTests.StackMem

/-- The same routine, stated with one stack argument word more than its signature passes. -/
theorem wsum_spec3 : Implements (stackArgs := 3) wsum.prog "wsum" wsum.prototype := by
  asm_exec

/--
error: asm_extern: `AsmExternTests.StackMem.wsum3` passes 2 argument words on the stack (the integer arguments after the sixth and the `Float32` and `Float` ones after the eighth), but `AsmExternTests.StackMem.wsum_spec3` states `(stackArgs := 3)`
-/
#guard_msgs in
@[asm_extern wsum_spec3] def wsum3 := wsum.prototype

/-- A store to the return address. -/
def retStore : Program := ⸨prog| f: movq %rdi, (%rsp); movq %rdi, %rax; ret⸩

/--
error: asm_exec: the program is not admitted by the profile with stack budget 8 and 0 stack argument words

Tactic `decide` proved that the proposition
  Profile.admitsRows retStore "f" [Profile.Cap.bmi2, Profile.Cap.adx] 8 = true
is false
-/
#guard_msgs (drop info, check all) in
example : Implements (stack := 8) retStore "f" (fun (a : UInt64) => a) := by asm_exec

/-- A store below the reservation. -/
def deepStore : Program := ⸨prog| f: movq %rdi, -16(%rsp); movq %rdi, %rax; ret⸩

/--
error: asm_exec: the program is not admitted by the profile with stack budget 8 and 0 stack argument words

Tactic `decide` proved that the proposition
  Profile.admitsRows deepStore "f" [Profile.Cap.bmi2, Profile.Cap.adx] 8 = true
is false
-/
#guard_msgs (drop info, check all) in
example : Implements (stack := 8) deepStore "f" (fun (a : UInt64) => a) := by asm_exec

/-- A store to a stack argument word. -/
def argStore : Program := ⸨prog| f: movq %rdi, 8(%rsp); movq %rdi, %rax; ret⸩

/--
error: asm_exec: the program is not admitted by the profile with stack budget 8 and 1 stack argument words

Tactic `decide` proved that the proposition
  Profile.admitsRows argStore "f" [Profile.Cap.bmi2, Profile.Cap.adx] 8 1 = true
is false
-/
#guard_msgs (drop info, check all) in
example : Implements (stack := 8) (stackArgs := 1) argStore "f"
    (fun (a _ _ _ _ _ _ : UInt64) => a) := by asm_exec

/-- A frame that is still in place at the `ret`. -/
def subRsp : Program := ⸨prog| f: subq $8, %rsp; movq %rdi, %rax; ret⸩

/--
error: asm_exec: the program is not admitted by the profile with stack budget 8 and 0 stack argument words

Tactic `decide` proved that the proposition
  Profile.admitsRows subRsp "f" [Profile.Cap.bmi2, Profile.Cap.adx] 8 = true
is false
-/
#guard_msgs (drop info, check all) in
example : Implements (stack := 8) subRsp "f" (fun (a : UInt64) => a) := by asm_exec

/-- The emitter's reasons for the same programs, which `@[asm_extern]` reports. -/
def reason (p : Program) (stack args : Nat) : String :=
  match Emit.admitProgram p "f" [] stack args with
  | .error m => m
  | .ok _ => "admitted"

/-- info: "directive 1: the 8-byte stack store at 0(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 0, outside the reservation [-8, 0) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason retStore 8 0

/-- info: "directive 1: the 8-byte stack store at -16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset -16, outside the reservation [-8, 0) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason deepStore 8 0

/-- info: "directive 1: the 8-byte stack store at 8(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 8, outside the reservation [-8, 0) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason argStore 8 1

/-- info: "directive 3: `ret` with `rsp` 8 bytes below the entry `rsp` (the frame must be torn down before `ret`)" -/
#guard_msgs in
#eval reason subRsp 8 0

end AsmExternTests.StackMem
