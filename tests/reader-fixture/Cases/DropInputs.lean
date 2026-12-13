/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Fixtures.Ident
import Kraken.Tactics
import Kraken.X64.Sep

/-! # Inputs: the manifest omits the `include_asm` file that the spec reads

The reader recomputes the inputs from the spec's statement and rejects the manifest. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal Fixtures

namespace Cases.DropInputs

theorem f_spec : Implements (include_asm "d.s") "f" ident_prototype := by ident_proof

set_option asm_extern.testing.manifestFault "inputs" in
@[asm_extern f_spec] def f := ident_prototype

end Cases.DropInputs
