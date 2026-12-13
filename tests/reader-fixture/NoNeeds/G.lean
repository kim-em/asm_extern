/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Fixtures.Ident
import Kraken.Tactics
import Kraken.X64.Sep

/-! # Fixture 9b: an `include_asm` routine in a library without `needs` -/

open Kraken.X64 Kraken.X64.Stack AsmExternal Fixtures

public section

namespace NoNeeds

def prog : Program := include_asm "g.s"

theorem f_spec : Implements prog "f" ident_prototype := by ident_proof

@[asm_extern f_spec] def f := ident_prototype

end NoNeeds
