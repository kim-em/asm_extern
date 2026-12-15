/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

open Kraken.X64 Kraken.X64.Stack AsmExtern

/-! # An `@[asm_extern]` function defined in a downstream package -/

public section

namespace SameName

def myXor.prototype (a b : UInt64) : UInt64 := a ^^^ b

def myXor.prog : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem myXor.spec : Implements myXor.prog "xor_entry" myXor.prototype := by asm_exec

@[asm_extern myXor.spec] def myXor := myXor.prototype

/-! A private attributed declaration: its certificate and manifest have private names, and exist
only in the module's `.olean.private` part, where the reader finds them. -/

private def myAndPriv.prototype (a b : UInt64) : UInt64 := a &&& b

private def myAndPriv.prog : Program := ⸨prog|
and_entry:
  movq %rdi, %rax
  andq %rsi, %rax
  ret⸩

private theorem myAndPriv.spec : Implements myAndPriv.prog "and_entry" myAndPriv.prototype := by asm_exec

@[asm_extern myAndPriv.spec] private def myAndPriv := myAndPriv.prototype

/-- A public function that calls the private routine. -/
def myAnd (a b : UInt64) : UInt64 := myAndPriv a b

end SameName
