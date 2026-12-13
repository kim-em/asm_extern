/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! Build fixtures for the image check (`docs/soundness.md` §9.3–9.5, §13): a library with a
routine, built into an executable and into a shared library (the provider of the binding
fixtures), a library of callers, and fixture 4e. `run.sh` drives them. -/

package asm_external_image_fixture where
  -- Share the parent package's dependency checkouts, so that Kraken is built only once.
  packagesDir := "../../.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

require asm_external from ".." / ".."

module_data asm_extern.o : FilePath

/-- The routine, and an exported entry point for the C consumers of the shared library. -/
lean_lib Routines where
  globs := #[.submodules `Routines]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Lean callers of the routine, in another library. Under `lake build -K weak=1` the library has
an untraced C option: the incompatible→clean fixture builds a caller object under it. -/
lean_lib Caller where
  globs := #[.submodules `Caller]
  weakLeancArgs := if (get_config? weak).isSome then #["-fcf-protection=full"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Fixture 4e: a routine whose prototype has a compiler override, with the attribute's override
check disabled. -/
lean_lib Override where
  globs := #[.submodules `Override]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Fixture 4e: compares the routine with its compiled prototype; must report a mismatch. -/
lean_exe difftest where
  root := `Difftest

/-- Calls the routine through `Caller` and checks the results. -/
lean_exe app where
  root := `App
