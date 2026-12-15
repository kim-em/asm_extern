/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

public section

open Kraken.X64 AsmExtern

namespace MyLib

/-- Exclusive or: the prototype, which says what `myXor` computes. -/
def myXor.prototype (a b : UInt64) : UInt64 := a ^^^ b

/-- The assembly. -/
def myXor.prog : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

/-- The procedure at `xor_entry` implements the prototype. -/
theorem myXor.spec : Implements myXor.prog "xor_entry" myXor.prototype := by asm_exec

/-- Exclusive or, running the assembly above. -/
@[asm_extern myXor.spec] def myXor := myXor.prototype

end MyLib
