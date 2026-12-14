/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExternal
public import AsmExternalTests.Double
public import AsmExternalTests.Inc
public import AsmExternalTests.IsZero
public import AsmExternalTests.Max

/-! # The first-return theorem, applied to the examples

Each example program is admitted by the integer profile (checked by the kernel, in the example's
own module), so its `Implements` proof yields the first-return theorem for it. -/

open Kraken (WellFormedLayout)
open Kraken.X64 AsmExternal AsmExternal.IntProfile

namespace AsmExternalTests.Access

example [L : WellFormedLayout Double.double.prog] (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr Double.double.prog ra) (t : MachineData)
    (ht : SysV.Call 0 R ra t) :
    FirstReturn Double.double.prog.toExecutable ra t ht.1 (AtInstr Double.double.prog (· = retI))
      (AtInstr Double.double.prog fun i => instr i = true ∧ i ≠ retI)
      (fun st => SysV.Ret 0 R ra t st.data ∧
        SysVFn.Spec Double.double.prototype (argRegs t) st.data.regs.rax) ⟨t, L.start⟩ :=
  firstReturn Double.double_admits Double.double.spec R ra hra t ht

example [L : WellFormedLayout Max.umax.prog] (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr Max.umax.prog ra) (t : MachineData)
    (ht : SysV.Call 0 R ra t) :
    FirstReturn Max.umax.prog.toExecutable ra t ht.1 (AtInstr Max.umax.prog (· = retI))
      (AtInstr Max.umax.prog fun i => instr i = true ∧ i ≠ retI)
      (fun st => SysV.Ret 0 R ra t st.data ∧
        SysVFn.Spec Max.umax.prototype (argRegs t) st.data.regs.rax) ⟨t, L.start⟩ :=
  firstReturn Max.umax_admits Max.umax.spec R ra hra t ht

/-- Branches, an early `ret`, a full-width immediate, a 32-bit `%cl` shift (Q16) and a trailing
label are admitted. -/
def branchy : Program := ⸨prog|
f:
  movabsq $0x123456789abcdef0, %rax
  testq %rdi, %rdi
  je .Lzero
  divq %rdi
  jmp .Ldone
.Lzero:
  ret
.Ldone:
  shldq $3, %rdx, %rax
  shll %cl, %eax
  ret
.Lfunc_end0:⸩

theorem branchy_admits : admits branchy "f" = true := by decide +kernel

/-- A jump to the trailing label is rejected: it would run past the last `ret`. -/
def fallsOff : Program := ⸨prog|
f:
  testq %rdi, %rdi
  jne .Lend
  ret
.Lend:⸩

theorem fallsOff_rejected : admits fallsOff "f" = false := by decide +kernel

/-- `btc` is rejected (its ZF: undefined in the AMD APM, kept by Kraken). -/
def btcProg : Program := ⸨prog|
f:
  btcq $5, %rax
  ret⸩

theorem btc_rejected : admits btcProg "f" = false := by decide +kernel

/-- A memory operand is rejected. -/
def loads : Program := ⸨prog|
f:
  movq (%rdi), %rax
  ret⸩

theorem loads_rejected : admits loads "f" = false := by decide +kernel

/-! The main theorems use only the standard axioms. -/
/-- info: 'AsmExternal.IntProfile.firstReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstReturn

/-- info: 'AsmExternal.IntProfile.firstReturn_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstReturn_of_eventually

/-- info: 'AsmExternal.IntProfile.instr_stepOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instr_stepOK

/-- info: 'AsmExternal.IntProfile.ret_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ret_of_call

/-- info: 'AsmExternal.IntProfile.step_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_outside

end AsmExternalTests.Access
