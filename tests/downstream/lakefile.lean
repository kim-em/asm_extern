/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! A downstream package using `asm_external` exactly as a user would: one `module_data`
declaration and the `asm_extern.o` native facet on its library. -/

package asm_external_downstream where
  -- Share the parent package's dependency checkouts, so that Kraken is built only once.
  packagesDir := "../../.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

require asm_external from ".." / ".."

module_data asm_extern.o : FilePath

lean_lib Downstream where
  globs := #[.submodules `Downstream]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe downstream where
  root := `Main

/-! Executables with the names of `asm_external`'s checkers. The facets resolve their checkers in
the `asm_external` package, and so do the scripts `asm_extern_imagecheck` and `asm_extern_replay`, so these
are never built or run: if they were, the build would fail. -/

lean_exe asm_extern_read where
  root := `Shadow

lean_exe asm_extern_objcheck where
  root := `ShadowCheck

lean_exe asm_extern_imagecheck_exe where
  exeName := "asm_extern_imagecheck"
  root := `ShadowImage

lean_exe asm_extern_replay_exe where
  exeName := "asm_extern_replay"
  root := `ShadowReplay
