/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! Build fixtures for the image check: a library with a
routine, built into an executable and into a shared library (the provider of the binding
fixtures), a library of callers, and fixture 4e. `run.sh` drives them. -/

package asm_extern_image_fixture where
  -- Share the parent package's dependency checkouts, so that Kraken is built only once.
  packagesDir := "../../.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

require asm_extern from ".." / ".."

/-- A dependency with a library named `Caller` too (see `SameLibApp.lean`). -/
require samelib from "samelib"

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
check disabled; fixture 4f: a routine whose prototype a later `@[csimp]` lemma replaces by the
routine. -/
lean_lib Override where
  globs := #[.submodules `Override]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Fixture 4e: the difftest over `Override.Inc`; must report a mismatch. -/
lean_exe difftest where
  root := `Difftest

/-- Fixture 4f: the difftest over `Override.Csimp`; its probe must stop it. -/
lean_exe difftest_csimp where
  root := `DifftestCsimp

/-- The aggregate of `Stale.Inc` as an earlier build left it. -/
target staleAggregate pkg : FilePath :=
  return Job.pure (pkg.buildDir / "asm_extern" / "Stale.Inc" / "asm_extern.o")

/-- The leftover-aggregate fixture: under `-K leftover=1`, the library does not build its
aggregate, and links the one left in `.lake` instead, through `moreLinkObjs`. -/
lean_lib Stale where
  globs := #[.submodules `Stale]
  nativeFacets := fun shouldExport =>
    if (get_config? leftover).isSome then
      #[if shouldExport then Module.oExportFacet else Module.oFacet]
    else
      #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
  moreLinkObjs := if (get_config? leftover).isSome then #[staleAggregate] else #[]

lean_exe staleapp where
  root := `StaleApp

/-- Named like the shared library `Routines:shared`, with `:` replaced by `_`. -/
lean_exe Routines_shared where
  root := `SharedName

/-- Links two libraries named `Caller`, of two packages. -/
lean_exe samelibapp where
  root := `SameLibApp

/-- Calls the routine through `Caller` and checks the results. -/
lean_exe app where
  root := `App

/-- Executables whose file names are those of the records beside a checked image: the image is
in a directory of its own, so neither record overwrites it, nor it a record. -/
lean_exe recname where
  root := `RecName
  exeName := "image.json"

lean_exe replayname where
  root := `ReplayName
  exeName := "replay.json"

/-- A shared library that links `moreLinkLibs`, which the image check does not support. -/
target noLib pkg : Dynlib :=
  return Job.pure { path := pkg.buildDir / "libnothing.so", name := "nothing" }

lean_lib Linked where
  roots := #[`Linked]
  moreLinkLibs := #[noLib]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
