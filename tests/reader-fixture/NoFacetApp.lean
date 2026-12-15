/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Cases.NoFacet

/-! Calls `Cases.NoFacet.f`, whose library omits the `asm_extern.o` facet: its link must fail with
the diagnosis of the missing facet. -/

def main : IO Unit :=
  IO.println s!"{Cases.NoFacet.f 41}"
