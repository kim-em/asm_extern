/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern
public import AsmExternTests.BitScan
public import AsmExternTests.Double
public import AsmExternTests.Inc
public import AsmExternTests.IsZero
public import AsmExternTests.Max

/-! # The first-return theorem, applied to the examples

Each example program is admitted by the profile (checked by the kernel, in the example's own
module), so its `Implements` proof yields the first-return theorem for it. -/

open Kraken (WellFormedLayout)
open Kraken.X64 AsmExtern AsmExtern.Profile

namespace AsmExternTests.Access

example [L : WellFormedLayout Double.double.prog] (hal : ConstsAligned Double.double.prog)
    (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr Double.double.prog ra) (t : MachineData)
    (ht : SysV.Call 0 (Consts Double.double.prog ⋆ (StackArgs [] t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre (UInt64 → UInt64) (entryArgs t)))) ra t) :=
  firstReturn (admitsRows_of_admits Double.double_admits) Double.double.spec hal R ra hra [] rfl t
    ht

example [L : WellFormedLayout Max.umax.prog] (hal : ConstsAligned Max.umax.prog)
    (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr Max.umax.prog ra) (t : MachineData)
    (ht : SysV.Call 0 (Consts Max.umax.prog ⋆ (StackArgs [] t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre (UInt64 → UInt64 → UInt64) (entryArgs t)))) ra t) :=
  firstReturn (admitsRows_of_admits Max.umax_admits) Max.umax.spec hal R ra hra [] rfl t ht

/-- With the empty frame, every read before the first `ret` is in the reservation, the return
slot, the stack arguments or the constants. -/
example [L : WellFormedLayout Double.double.prog] (hal : ConstsAligned Double.double.prog)
    (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr Double.double.prog ra) (t : MachineData)
    (ht : SysV.Call 0 (Consts Double.double.prog ⋆ (StackArgs [] t.regs.rsp.toBitVec ⋆
      WithPre (Eq ∅) (SysVFn.Pre (UInt64 → UInt64) (entryArgs t)))) ra t) :=
  firstReturn_footprint (admitsRows_of_admits Double.double_admits) Double.double.spec hal ∅ ra hra
    [] rfl t ht

example [L : WellFormedLayout BitScan.ctz32.prog] (hal : ConstsAligned BitScan.ctz32.prog)
    (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr BitScan.ctz32.prog ra) (t : MachineData)
    (ht : SysV.Call 0 (Consts BitScan.ctz32.prog ⋆ (StackArgs [] t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre (UInt32 → UInt32) (entryArgs t)))) ra t) :=
  firstReturn (admitsRows_of_admits BitScan.ctz32_admits) BitScan.ctz32.spec hal R ra hra [] rfl
    t ht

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

theorem branchy_admits : admits branchy "f" [] = true := by decide +kernel

/-- A jump to the trailing label is rejected: it would run past the last `ret`. -/
def fallsOff : Program := ⸨prog|
f:
  testq %rdi, %rdi
  jne .Lend
  ret
.Lend:⸩

theorem fallsOff_rejected : admits fallsOff "f" [] = false := by decide +kernel

/-- `btc` is rejected (its ZF: undefined in the AMD APM, kept by Kraken). -/
def btcId.prog : Program := ⸨prog|
f:
  btcq $5, %rax
  ret⸩

theorem btc_rejected : admits btcId.prog "f" [] = false := by decide +kernel

/-- `bsf` from memory is rejected (the integer rows take register operands only). -/
def bsfMem : Program := ⸨prog|
f:
  bsfq (%rdi), %rax
  ret⸩

theorem bsfMem_rejected : admits bsfMem "f" [] = false := by decide +kernel

/-- A store outside the reservation is rejected. -/
def stores : Program := ⸨prog|
f:
  movq %rax, (%rdi)
  ret⸩

theorem stores_rejected : admits stores "f" [] = false := by decide +kernel

/-! The fallback exit: one direct `jmp` to a symbol outside the program, at the entry frame. -/

/-- `jne` to a stub whose only instruction is `jmp` to the fallback symbol is admitted with that
symbol as the exit, and not without. -/
def fbStub : Program := ⸨prog|
f:
  cmpq $1, %rdi
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem fbStub_admits : admitsFallback fbStub "f" "asm_extern__fallback_f" [] = true := by
  decide +kernel
theorem fbStub_closed : admits fbStub "f" [] = false := by decide +kernel
theorem fbStub_other : admitsFallback fbStub "f" "asm_extern__fallback_g" [] = false := by
  decide +kernel

/-- `jne` straight to the fallback symbol is rejected (mutant: `jumpsTo` also accepts a `jcc`,
whose `0f 85 rel32` the object check no longer admits). -/
def fbJne : Program := ⸨prog|
f:
  cmpq $1, %rdi
  jne asm_extern__fallback_f
  movq %rdi, %rax
  ret⸩

theorem fbJne_rejected : admitsFallback fbJne "f" "asm_extern__fallback_f" [] = false := by
  decide +kernel

/-- Two jumps to the fallback symbol are rejected (the object would need two relocations). -/
def fbTwice : Program := ⸨prog|
f:
  cmpq $1, %rdi
  jne .Lfb
  jmp asm_extern__fallback_f
.Lfb:
  jmp asm_extern__fallback_f
  ret⸩

theorem fbTwice_rejected : admitsFallback fbTwice "f" "asm_extern__fallback_f" [] = false := by
  decide +kernel

/-- A jump to the fallback symbol with `rsp` below its entry value is rejected. -/
def fbPushed : Program := ⸨prog|
f:
  pushq %rbx
  cmpq $1, %rdi
  jne .Lfb
  popq %rbx
  ret
.Lfb:
  jmp asm_extern__fallback_f
  ret⸩

theorem fbPushed_rejected : admitsFallback fbPushed "f" "asm_extern__fallback_f" [] 8 = false := by
  decide +kernel

/-- A fallback symbol that is also a label of the program is rejected. -/
def fbLabel : Program := ⸨prog|
f:
  cmpq $1, %rdi
  jne .Lfb
  ret
.Lfb:
  jmp asm_extern__fallback_f
asm_extern__fallback_f:
  ret⸩

theorem fbLabel_rejected : admitsFallback fbLabel "f" "asm_extern__fallback_f" [] = false := by
  decide +kernel

/-! The main theorems use only the standard axioms. -/
/-- info: 'AsmExtern.Profile.firstReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstReturn

/-- info: 'AsmExtern.Profile.firstReturn_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstReturn_of_eventually

/-- info: 'AsmExtern.Profile.firstReturn_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstReturn_footprint

/-- info: 'AsmExtern.Profile.instr_stepOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instr_stepOK

/-- info: 'AsmExtern.Profile.ret_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ret_of_call

/-- info: 'AsmExtern.Profile.step_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_outside

end AsmExternTests.Access
