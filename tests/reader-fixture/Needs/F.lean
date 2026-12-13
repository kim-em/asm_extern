/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Fixtures.Ident
import Kraken.Tactics
import Kraken.X64.Sep

/-! # Fixture 9a: an `include_asm` routine in a library whose `needs` lists its `.s` files -/

open Kraken.X64 Kraken.X64.Stack AsmExternal Fixtures

public section

namespace Needs

def prog : Program := include_asm "f.s"

theorem f_spec : Implements prog "f" ident_prototype := by ident_proof

@[asm_extern f_spec] def f := ident_prototype

end Needs
