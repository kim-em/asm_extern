/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # A negative displacement in a register, then a fact about another register

`leaq -24(%r11), %rax` leaves `rax = r11 + BitVec.ofInt 64 (Int64.toInt (-24))`, whose right
summand is the literal `2 ^ 64 - 24`. Checking that the block keeps `rbx` (or `rsp`, or the saved
registers of `KeepsOut`) can make the kernel compare the register records of the two states field
by field, starting with `rax`, and reduce that sum: `Nat.add` unfolds the literal in unary, and the
check failed with "deep recursion detected" after minutes (asm_extern#165). `asm_exec` writes
the sum as `BitVec.ofInt 64 (Int64.toInt (-24)) + r11` (`commuteStateLitAdds`), where the kernel
gets stuck on `r11` at once. A positive displacement is a small literal and was never affected. -/

open Kraken.X64 AsmExtern

public section

namespace AsmExternTests.NegDisp

def lea.prog : Program := ⸨prog|
f:
  leaq -24(%r11), %rax
.Lend:
  ret⸩

theorem lea_rbx [Kraken.WellFormedLayout lea.prog] :
    Block lea.prog "f" [".Lend"] (fun _ => True) (fun _ s s' => s'.regs.rbx = s.regs.rbx) := by
  asm_exec

theorem lea_keepsOut [Kraken.WellFormedLayout lea.prog] :
    BlockC (fun _ => False) (fun _ => False) lea.prog "f" [".Lend"] (fun _ => True)
      (fun _ s s' => KeepsOut (fun _ => False) s s') := by
  asm_exec

/-- The value: `r11 - 24`. -/
theorem lea_rax [Kraken.WellFormedLayout lea.prog] (p : BitVec 64) :
    Block lea.prog "f" [".Lend"] (fun s => s.regs.r11.toBitVec = p + 24)
      (fun _ s s' => s'.regs.rax.toBitVec = p ∧ KeepsOut (fun _ => False) s s') := by
  asm_exec
  exact Outside.refl _ _

/-- The same into the base register. -/
def leaSelf.prog : Program := ⸨prog|
f:
  leaq -24(%r11), %r11
.Lend:
  ret⸩

theorem leaSelf_saved [Kraken.WellFormedLayout leaSelf.prog] :
    BlockC (fun _ => False) (fun _ => False) leaSelf.prog "f" [".Lend"] (fun _ => True)
      (fun _ s s' => Kraken.X64.SysV.SavedRegs s s') := by
  asm_exec

/-! The blocks use only the standard axioms. -/

/-- info: 'AsmExternTests.NegDisp.lea_keepsOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lea_keepsOut

end AsmExternTests.NegDisp
