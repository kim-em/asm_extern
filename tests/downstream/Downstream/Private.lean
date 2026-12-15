/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

open Kraken.X64 Kraken.X64.Stack AsmExtern

/-! # Private `@[asm_extern]` routines in a downstream package -/

public section

namespace Downstream

/-! A private attributed declaration, written out as the four declarations that
`asm_extern def` would add: its certificate and manifest have private names, and exist only in
the module's `.olean.private` part, where the reader finds them. -/

private def myAndPriv.prototype (a b : UInt64) : UInt64 := a &&& b

private def myAndPriv.prog : Program := ⸨prog|
and_entry:
  movq %rdi, %rax
  andq %rsi, %rax
  ret⸩

private theorem myAndPriv.spec : Implements myAndPriv.prog "and_entry" myAndPriv.prototype := by asm_exec

@[asm_extern myAndPriv.spec] private def myAndPriv := myAndPriv.prototype

/-- A second private routine, with `asm_extern def`: the declarations it adds
(`myOrPriv.prototype`, `myOrPriv.prog` and `myOrPriv.spec`) are private too. -/
private asm_extern def myOrPriv (a b : UInt64) : UInt64 := a ||| b
  implemented_by ⸨prog|
or_entry:
  movq %rdi, %rax
  orq %rsi, %rax
  ret⸩ at "or_entry"
  proof by asm_exec

/-- A public function that calls the private routine. -/
def myAnd (a b : UInt64) : UInt64 := myAndPriv a b

/-- A public function that calls the second private routine. -/
def myOr (a b : UInt64) : UInt64 := myOrPriv a b

end Downstream
