/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal

open Kraken.X64 Kraken.X64.Stack AsmExternal

/-! # An `@[asm_extern]` function defined in a downstream package -/

public section

namespace Downstream

def xor_prototype (a b : UInt64) : UInt64 := a ^^^ b

def xorProg : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem xor_spec : Implements xorProg "xor_entry" xor_prototype := by asm_vcgen

@[asm_extern xor_spec] def myXor := xor_prototype

/-! A private attributed declaration: its certificate and manifest have private names, and exist
only in the module's `.olean.private` part, where the reader finds them. -/

private def and_prototype (a b : UInt64) : UInt64 := a &&& b

private def andProg : Program := ⸨prog|
and_entry:
  movq %rdi, %rax
  andq %rsi, %rax
  ret⸩

private theorem and_spec : Implements andProg "and_entry" and_prototype := by asm_vcgen

@[asm_extern and_spec] private def myAndPriv := and_prototype

/-- A public function that calls the private routine. -/
def myAnd (a b : UInt64) : UInt64 := myAndPriv a b

end Downstream
