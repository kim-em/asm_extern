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
  -- `lake build -K pkgFlag=1`: a package-level C option, which every library's check must see.
  moreLeancArgs := if (get_config? pkgFlag).isSome then #["-DPKG_FLAG=1"] else #[]
  -- `lake build -K bootstrap=1`: Lake then compiles the package's C against other headers.
  bootstrap := (get_config? bootstrap).isSome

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

lean_lib ManifestDecl where
  roots := #[`Cases.ManifestDecl]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ManifestModule where
  roots := #[`Cases.ManifestModule]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ManifestCertificate where
  roots := #[`Cases.ManifestCertificate]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ManifestSymbol where
  roots := #[`Cases.ManifestSymbol]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib DropManifest where
  roots := #[`Cases.DropManifest]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib DropExtern where
  roots := #[`Cases.DropExtern]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ManifestOnly where
  roots := #[`Cases.ManifestOnly]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ExternBackend where
  roots := #[`Cases.ExternBackend]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib NonTheorem where
  roots := #[`Cases.NonTheorem]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlinePrefix where
  roots := #[`Cases.InlinePrefix]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib FinalParam where
  roots := #[`Cases.FinalParam]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib FinalResult where
  roots := #[`Cases.FinalResult]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib NonCanonical where
  roots := #[`Cases.NonCanonical]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ExportPrefix where
  roots := #[`Cases.ExportPrefix]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib Lowering where
  roots := #[`Cases.Lowering]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib DropInputs where
  roots := #[`Cases.DropInputs]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-! ## The supported configuration (§3.4) -/

/-- The LLVM backend. -/
lean_lib Llvm where
  roots := #[`Cases.Llvm]
  backend := .llvm
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- An untraced compiler option. (The toolchain's C compiler rejects calling-convention options
such as `-mabi=ms` for this target by itself; any option here is an error.) -/
lean_lib WeakArgs where
  roots := #[`Cases.WeakArgs]
  weakLeancArgs := #["-fno-builtin"]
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

/-- A 32-bit target, caught by the configuration probe (before the allowlist). -/
lean_lib ProbeM32 where
  roots := #[`Cases.ProbeM32]
  moreLeancArgs := #["-m32"]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- An untraced link option. -/
lean_lib WeakLink where
  roots := #[`Cases.WeakLink]
  weakLinkArgs := #["-Wl,-z,now"]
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
  -- `lake build -K exeFlag=1`: an executable-level C option of the package.
  weakLeancArgs := if (get_config? exeFlag).isSome then #["-mabi=ms"] else #[]
