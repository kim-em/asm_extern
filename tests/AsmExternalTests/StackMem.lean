/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal

/-! # Stack memory: red-zone spills and stack arguments

`mix` spills three of its arguments to the red zone and reloads them, at widths 8 and 4.
`wsum` takes eight `UInt64` arguments, the last two on the stack. Both are proved by
`asm_vcgen`. `xspill` spills through `movsd`/`movss` and reloads into integer registers. All
three are written with `asm_extern def`: `wsum`'s signature puts it in the float profile, and
`mix` and `xspill` ask for it with `(profile := float)`. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.StackMem

-- An integer signature, in the float profile for its stack memory.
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
⸩ at "mix" (stack := 24) (profile := float)
  proof by
    asm_vcgen
    simp [mix.prototype]
    ac_rfl

-- Eight integer arguments: the float profile, with two stack argument words.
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
  proof by asm_vcgen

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
⸩ at "xspill" (stack := 20) (profile := float)
  proof by
    asm_vcgen
    simp [xspill.prototype]
    ac_rfl

-- The statements that `asm_extern def` wrote.
example : ImplementsFloat (stack := 24) mix.prog "mix" mix.prototype := mix.spec
example : ImplementsFloat (stackArgs := 2) wsum.prog "wsum" wsum.prototype := wsum.spec

end AsmExternalTests.StackMem

/-! ## Rejections -/

namespace AsmExternalTests.StackMem

/-- The same routine, stated with one stack argument word more than its signature passes. -/
theorem wsum_spec3 : ImplementsFloat (stackArgs := 3) wsum.prog "wsum" wsum.prototype := by
  asm_vcgen

/--
error: asm_extern: `AsmExternalTests.StackMem.wsum3` passes 2 argument words on the stack (the integer arguments after the sixth and the `Float32` and `Float` ones after the eighth), but `AsmExternalTests.StackMem.wsum_spec3` states `(stackArgs := 3)`
-/
#guard_msgs in
@[asm_extern wsum_spec3] def wsum3 := wsum.prototype

/-- A store to the return address. -/
def retStore : Program := ⸨prog| f: movq %rdi, (%rsp); movq %rdi, %rax; ret⸩

/--
error: asm_vcgen: the program is not admitted by the float profile with stack budget 8 and 0 stack argument words

Tactic `decide` proved that the proposition
  FloatProfile.admits retStore "f" 8 = true
is false
-/
#guard_msgs (drop info, check all) in
example : ImplementsFloat (stack := 8) retStore "f" (fun (a : UInt64) => a) := by asm_vcgen

/-- A store below the reservation. -/
def deepStore : Program := ⸨prog| f: movq %rdi, -16(%rsp); movq %rdi, %rax; ret⸩

/--
error: asm_vcgen: the program is not admitted by the float profile with stack budget 8 and 0 stack argument words

Tactic `decide` proved that the proposition
  FloatProfile.admits deepStore "f" 8 = true
is false
-/
#guard_msgs (drop info, check all) in
example : ImplementsFloat (stack := 8) deepStore "f" (fun (a : UInt64) => a) := by asm_vcgen

/-- A store to a stack argument word. -/
def argStore : Program := ⸨prog| f: movq %rdi, 8(%rsp); movq %rdi, %rax; ret⸩

/--
error: asm_vcgen: the program is not admitted by the float profile with stack budget 8 and 1 stack argument words

Tactic `decide` proved that the proposition
  FloatProfile.admits argStore "f" 8 1 = true
is false
-/
#guard_msgs (drop info, check all) in
example : ImplementsFloat (stack := 8) (stackArgs := 1) argStore "f"
    (fun (a _ _ _ _ _ _ : UInt64) => a) := by asm_vcgen

/-- A write to `rsp`. -/
def subRsp : Program := ⸨prog| f: subq $8, %rsp; movq %rdi, %rax; ret⸩

/--
error: asm_vcgen: the program is not admitted by the float profile with stack budget 8 and 0 stack argument words

Tactic `decide` proved that the proposition
  FloatProfile.admits subRsp "f" 8 = true
is false
-/
#guard_msgs (drop info, check all) in
example : ImplementsFloat (stack := 8) subRsp "f" (fun (a : UInt64) => a) := by asm_vcgen

/-- The emitter's reasons for the same programs, which `@[asm_extern]` reports. -/
def reason (p : Program) (stack args : Nat) : String :=
  match Emit.admitProgram p "f" stack args with
  | .error m => m
  | .ok _ => "admitted"

/-- info: "directive 1: the 8-byte stack store at 0(%rsp) lies outside the reservation [rsp - 8, rsp) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason retStore 8 0

/-- info: "directive 1: the 8-byte stack store at -16(%rsp) lies outside the reservation [rsp - 8, rsp) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason deepStore 8 0

/-- info: "directive 1: the 8-byte stack store at 8(%rsp) lies outside the reservation [rsp - 8, rsp) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason argStore 8 1

/-- info: "directive 1: `rsp` may not be written" -/
#guard_msgs in
#eval reason subRsp 8 0

end AsmExternalTests.StackMem
