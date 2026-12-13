/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! A root package that is itself named `asm_external`, with executables named like the
checkers. The facets identify their own package by its directory, not by name, so they still use
the checkers of the required `asm_external`: these executables are never built or run. -/

package asm_external where
  packagesDir := "../../.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

require asm_external from ".." / ".."

module_data asm_extern.o : FilePath

@[default_target] lean_lib SameName where
  globs := #[.submodules `SameName]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_exe asm_extern_read where
  root := `Shadow

lean_exe asm_extern_objcheck where
  root := `ShadowCheck
