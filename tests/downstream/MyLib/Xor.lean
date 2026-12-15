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
def xor_prototype (a b : UInt64) : UInt64 := a ^^^ b

/-- The assembly. -/
def xorProg : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

/-- The procedure at `xor_entry` implements the prototype. -/
theorem xor_spec : Implements xorProg "xor_entry" xor_prototype := by asm_vcgen

/-- Exclusive or, running the assembly above. -/
@[asm_extern xor_spec] def myXor := xor_prototype

end MyLib
