/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! The `asm_external` manual, a Verso document. `lake exe manual` writes the HTML to `_out/`. -/

package asm_external_manual where
  -- Applies to the manual's own modules only, as `asm_external`'s setting applies to its own.
  leanOptions := #[⟨`warningAsError, true⟩]

require verso from git "https://github.com/leanprover/verso" @ "v4.37.0-rc2"

require asm_external from ".."

lean_lib Manual

@[default_target] lean_exe manual where
  root := `Main
