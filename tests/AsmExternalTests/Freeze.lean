/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExternal
import AsmExternalTests.FreezeHelper
meta import AsmExternalTests.FreezeHelper

/-! # Unit tests of the freeze

`#asm_extern_freeze p` evaluates `p`, reifies the value and has the kernel check
`p._asm_frozen : p = <literal>`. These are the cases of `docs/soundness.md`, §5.6. -/

open Kraken.X64 AsmExternal

public section

namespace AsmExternalTests.Freeze

/-! ## Accepted -/

def written : Program := ⸨prog|
f:
  leaq (%rdi,%rdi), %rax
  addq $-5, %rax
  jne f
  jmp .Lx
.Lx:
  ret⸩

/-- info: froze `AsmExternalTests.Freeze.written`: 7 directives -/
#guard_msgs in
#asm_extern_freeze written

-- The literal: every integer is `Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat 64 n))`.
/--
info: AsmExternalTests.Freeze.written._asm_frozen :
  written =
    ⸨prog|
      f:
      lea ❰{ toUInt64 := { toBitVec := 0#64 } }❱(%rdi, %rdi), %rax
      addq $❰{ toUInt64 := { toBitVec := 18446744073709551611#64 } }❱, %rax
      jnz f
      jmp .Lx
      .Lx:
      ret⸩
-/
#guard_msgs in
#check written._asm_frozen

/-- info: 'AsmExternalTests.Freeze.written._asm_frozen' does not depend on any axioms -/
#guard_msgs in
#print axioms written._asm_frozen

/-- The same program, computed by structural recursion. -/
def instrs : List Instr → Program
  | [] => []
  | i :: is => .instr i :: instrs is

def structural : Program :=
  [.label "f"] ++ instrs [.regular .W64 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rdi), some ⟨.rdi, .W8⟩, .int64 0⟩),
    .regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 (-5))))] ++
  [.instr (.regular .W64 .W64 (.jcc .nz "f")),
   .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".Lx") .after_current_instruction)))),
   .label ".Lx", .instr (.regular .W64 .W64 .ret)]

/-- info: froze `AsmExternalTests.Freeze.structural`: 7 directives -/
#guard_msgs in
#asm_extern_freeze structural

-- The two literals are identical.
#guard_msgs in
example : True := by
  run_tac do
    let some a := (← Lean.getEnv).find? ``written._asm_frozen | failure
    let some b := (← Lean.getEnv).find? ``structural._asm_frozen | failure
    let_expr Eq _ _ la := a.type | failure
    let_expr Eq _ _ lb := b.type | failure
    unless la == lb do throwError "different literals"
  trivial

/-- Well-founded recursion on a `Nat` measure. -/
def halve : Nat → Program
  | 0 => [.instr (.regular .W64 .W64 .ret)]
  | n + 1 => .instr (.regular .W64 .W64 (.nop 1)) :: halve ((n + 1) / 2)
termination_by n => n

def wfNat : Program := .label "f" :: halve 20

/-- info: froze `AsmExternalTests.Freeze.wfNat`: 7 directives -/
#guard_msgs in
#asm_extern_freeze wfNat

/-- A program of 1002 directives, computed by structural recursion. -/
def padding : Nat → Program
  | 0 => [.instr (.regular .W64 .W64 .ret)]
  | n + 1 => .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 (-(Int64.ofNat n)))))) :: padding n

def long : Program := .label "f" :: padding 1000

/-- info: froze `AsmExternalTests.Freeze.long`: 1002 directives -/
#guard_msgs in
#asm_extern_freeze long

-- The kernel checks run within `asm_extern.kernelHeartbeats`.
def long' : Program := .label "f" :: padding 1000

/--
error: asm_extern: the kernel could not check `long' = <literal>` within the budget (`asm_extern.kernelHeartbeats = 1`)
-/
#guard_msgs in
set_option asm_extern.kernelHeartbeats 1 in
#asm_extern_freeze long'

/-! ## Rejected -/

/-- Well-founded recursion on a lexicographic measure. -/
def lex : Nat → Nat → Program
  | 0, 0 => [.instr (.regular .W64 .W64 .ret)]
  | 0, m + 1 => .instr (.regular .W64 .W64 (.nop 1)) :: lex 0 m
  | n + 1, m => .instr (.regular .W64 .W64 .cld) :: lex n (m + 1)
termination_by n m => (n, m)

def wfLex : Program := .label "f" :: lex 2 1

/--
error: asm_extern: the kernel rejected `wfLex = <literal>`: compiled evaluation of the program disagrees with its definition (it uses well-founded recursion, which the kernel may not be able to unfold: use structural recursion or a `Nat` measure)
-/
#guard_msgs in
#asm_extern_freeze wfLex

opaque opaqueProg : Program := written

/--
error: asm_extern: could not check that `opaqueProg` equals its evaluated value: the kernel cannot unfold `AsmExternalTests.Freeze.opaqueProg` (it is opaque). Define the program with `def`.
-/
#guard_msgs in
#asm_extern_freeze opaqueProg

partial def loop (n : Nat) : Program := if n = 0 then written else loop (n - 1)

def partialProg : Program := loop 3

/--
error: asm_extern: could not check that `partialProg` equals its evaluated value: the kernel cannot unfold `AsmExternalTests.Freeze.loop` (it is `partial`). Define the program with `def`.
-/
#guard_msgs in
#asm_extern_freeze partialProg

def evil : Program := [.label "f", .instr (.regular .W64 .W64 .ret), .instr (.regular .W64 .W64 .ret)]

@[implemented_by evil] def overridden : Program := [.label "f", .instr (.regular .W64 .W64 .ret)]

-- Reported by the early check.
/--
error: asm_extern: the program `AsmExternalTests.Freeze.overridden` depends on `AsmExternalTests.Freeze.overridden`, whose compiled code may differ from its definition (`@[implemented_by AsmExternalTests.Freeze.evil]`)
-/
#guard_msgs in
#asm_extern_freeze overridden

-- With the early check disabled, the kernel rejects the evaluated value.
/--
error: asm_extern: the kernel rejected `overridden = <literal>`: compiled evaluation of the program disagrees with its definition
-/
#guard_msgs in
set_option asm_extern.testing.skipOverrideCheck true in
#asm_extern_freeze overridden

/-- An `@[extern]` helper whose C implementation computes something else than its definition. -/
@[extern "lean_nat_add"] def mulExtern (a b : Nat) : Nat := a * b

def externProg : Program :=
  .label "f" :: List.replicate (mulExtern 1 1) (.instr (.regular .W64 .W64 (.nop 1)))

/--
error: asm_extern: the program `AsmExternalTests.Freeze.externProg` depends on `AsmExternalTests.Freeze.mulExtern`, whose compiled code may differ from its definition (`@[extern]`)
-/
#guard_msgs in
#asm_extern_freeze externProg

-- With the early check disabled, the interpreter cannot run the extern helper at all (it has no
-- native code for it), so the freeze fails before the kernel is asked.
/--
error: asm_extern: could not evaluate the program `externProg`:
  Could not find native implementation of external declaration
-/
#guard_msgs (substring := true) in
set_option asm_extern.testing.skipOverrideCheck true in
#asm_extern_freeze externProg

def hidden : Program := AsmExternalTests.FreezeHelper.hiddenBody

/--
error: asm_extern: could not check that `hidden` equals its evaluated value: the kernel cannot unfold `AsmExternalTests.FreezeHelper.hiddenBody` (its body is not exposed to this module). Mark it `@[expose]`, or `import all` its module `AsmExternalTests.FreezeHelper`.
-/
#guard_msgs in
#asm_extern_freeze hidden

def exposed : Program := AsmExternalTests.FreezeHelper.exposedBody

/-- info: froze `AsmExternalTests.Freeze.exposed`: 2 directives -/
#guard_msgs in
#asm_extern_freeze exposed

noncomputable def noncomp : Program := Classical.choice ⟨[]⟩

/--
error: asm_extern: the program `AsmExternalTests.Freeze.noncomp` is noncomputable; it must be evaluable (`AsmExternalTests.Freeze.noncomp` is noncomputable)
-/
#guard_msgs in
#asm_extern_freeze noncomp

def tooBig : Program := List.replicate 16385 (.instr (.regular .W64 .W64 (.nop 1)))

/-- error: asm_extern: the program has 16385 directives; at most 16384 are supported -/
#guard_msgs in
#asm_extern_freeze tooBig

end AsmExternalTests.Freeze
