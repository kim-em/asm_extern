/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! Build fixtures for the reader, the facet and the configuration checks
(`docs/soundness.md` §13). Each case is its own library, so that its failure is isolated: the
reader runs once per library. `run.sh` builds each case's `asm_extern.o` facet and checks the
outcome. No library here is a default target. -/

package asm_external_reader_fixture where
  -- Share the parent package's dependency checkouts, so that Kraken is built only once.
  packagesDir := "../../.lake/packages"

require asm_external from ".." / ".."

module_data asm_extern.o : FilePath


lean_lib Fixtures where
  globs := #[.submodules `Fixtures]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib Ok where
  roots := #[`Cases.Ok]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib JointFault where
  roots := #[`Cases.JointFault]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib EmitterFault where
  roots := #[`Cases.EmitterFault]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib PerturbSignature where
  roots := #[`Cases.PerturbSignature]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib PerturbPrototype where
  roots := #[`Cases.PerturbPrototype]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib WrongPrototype where
  roots := #[`Cases.WrongPrototype]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib DropCertificate where
  roots := #[`Cases.DropCertificate]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ReservedPrefix where
  roots := #[`Cases.ReservedPrefix]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ForbiddenAxiom where
  roots := #[`Cases.ForbiddenAxiom]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-! ## The supported configuration (§3.4) -/

/-- The LLVM backend. -/
lean_lib Llvm where
  roots := #[`Cases.Llvm]
  backend := .llvm
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A calling-convention option, untraced. -/
lean_lib WeakMabi where
  roots := #[`Cases.WeakMabi]
  weakLeancArgs := #["-mabi=ms"]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A macro that could rename the symbol after the prototype check. -/
lean_lib DefineFlag where
  roots := #[`Cases.DefineFlag]
  moreLeancArgs := #["-Dasm_extern_foo=other"]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Linker forwarding that could redirect references. -/
lean_lib WrapLink where
  roots := #[`Cases.WrapLink]
  moreLinkArgs := #["-Wl,--wrap=asm_extern_foo"]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Allowed: optimisation and debugging options. -/
lean_lib AllowedFlags where
  roots := #[`Cases.AllowedFlags]
  moreLeancArgs := #["-O2", "-g", "-fno-omit-frame-pointer"]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-! ## `include_asm` inputs (fixtures 9a and 9b) -/

input_dir needs_sources where
  path := "Needs"
  filter := .extension (.mem #["s", "S"])

/-- Fixture 9a: the `.s` files are in the library's `needs`. -/
lean_lib Needs where
  roots := #[`Needs.F]
  needs := #[needs_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Fixture 9b: they are not. -/
lean_lib NoNeeds where
  roots := #[`NoNeeds.G]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Runs the routine of fixture 9a. -/
lean_exe needs_demo where
  root := `NeedsDemo
