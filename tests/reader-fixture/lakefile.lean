/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! Build fixtures for the reader, the facet and the configuration checks. Each case is its own
library, so that its failure is isolated: the reader runs once per library. `run.sh` builds each
case's `asm_extern.o` facet and checks the outcome. No library here is a default target. -/

package asm_extern_reader_fixture where
  -- Share the parent package's dependency checkouts, so that Kraken is built only once.
  packagesDir := "../../.lake/packages"
  -- `lake build -K pkgFlag=1`: a package-level C option, which every library's check must see.
  moreLeancArgs := if (get_config? pkgFlag).isSome then #["-DPKG_FLAG=1"] else #[]
  -- `lake build -K bootstrap=1`: Lake then compiles the package's C against other headers.
  bootstrap := (get_config? bootstrap).isSome

require asm_extern from ".." / ".."

module_data asm_extern.o : FilePath


lean_lib Fixtures where
  globs := #[.submodules `Fixtures]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib Ok where
  roots := #[`Cases.Ok]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib USizeOk where
  roots := #[`Cases.USizeOk]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib USizeNoPremise where
  roots := #[`Cases.USizeNoPremise]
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

lean_lib CapabilityTriple where
  roots := #[`Cases.CapabilityTriple]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- The imported `module` of `ImportedAxiom`. A library of its own, with no facets, so that the
reader meets it as an import. -/
lean_lib ImportedAxiomLemma where
  roots := #[`Cases.ImportedAxiomLemma]

lean_lib ImportedAxiom where
  roots := #[`Cases.ImportedAxiom]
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

lean_lib ManifestCapabilities where
  roots := #[`Cases.ManifestCapabilities]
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

lean_lib InlineDigraph where
  roots := #[`Cases.InlineDigraph]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineHash where
  roots := #[`Cases.InlineHash]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineTrigraph where
  roots := #[`Cases.InlineTrigraph]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineSplice where
  roots := #[`Cases.InlineSplice]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineNewline where
  roots := #[`Cases.InlineNewline]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlinePragma where
  roots := #[`Cases.InlinePragma]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineAsm where
  roots := #[`Cases.InlineAsm]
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

/-! ## The supported configuration

The facet checks the options of every library of the package, so a library with an unsupported
option would fail every case. Each such option is therefore set only under
`lake build -R -K cfg=<Library>`. -/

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
  weakLeancArgs := if (get_config? cfg) == some "WeakArgs" then
    #["-fno-builtin"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A macro that could rename the symbol after the prototype check. -/
lean_lib DefineFlag where
  roots := #[`Cases.DefineFlag]
  moreLeancArgs := if (get_config? cfg) == some "DefineFlag" then
    #["-Dasm_extern_foo=other"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- Linker forwarding that could redirect references. -/
lean_lib WrapLink where
  roots := #[`Cases.WrapLink]
  moreLinkArgs := if (get_config? cfg) == some "WrapLink" then
    #["-Wl,--wrap=asm_extern_foo"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A 32-bit target, caught by the configuration probe (before the allowlist). -/
lean_lib ProbeM32 where
  roots := #[`Cases.ProbeM32]
  moreLeancArgs := if (get_config? cfg) == some "ProbeM32" then
    #["-m32"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A `size_t` that is not 64 bits wide, with 64-bit pointers: caught by the probe's `size_t`
assertion (before the allowlist). -/
lean_lib ProbeSizeT where
  roots := #[`Cases.ProbeSizeT]
  moreLeancArgs := if (get_config? cfg) == some "ProbeSizeT" then
    #["-D__SIZE_TYPE__=unsigned int"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A `size_t` typedef that is 32 bits wide while `__SIZE_TYPE__` stays 64 bits (a `<stddef.h>`
found first through `-I`): caught only by asserting on `size_t` itself, not on the macro. -/
lean_lib ProbeTypedef where
  roots := #[`Cases.ProbeTypedef]
  moreLeancArgs := if (get_config? cfg) == some "ProbeTypedef" then
    #["-I", (__dir__ / "NarrowSizeT").toString] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- An untraced link option. -/
lean_lib WeakLink where
  roots := #[`Cases.WeakLink]
  weakLinkArgs := if (get_config? cfg) == some "WeakLink" then
    #["-Wl,-z,now"] else #[]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- A sibling library without the facet. Its modules are imported by the closure cases below;
under `-K cfg=Sibling` it has a macro that renames `Cases.Ok`'s routine in its own callers. -/
lean_lib Sibling where
  globs := #[.submodules `Sibling]
  moreLeancArgs := if (get_config? cfg) == some "Sibling" then
    #["-Dasm_extern_Cases_Ok_f=evil_f"] else #[]

/-- An audited module that imports a sibling module with a reserved extern symbol. -/
lean_lib ClosureExtern where
  roots := #[`Cases.ClosureExtern]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- An audited module that imports a sibling module with a forbidden inline pattern. -/
lean_lib ClosureInline where
  roots := #[`Cases.ClosureInline]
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

lean_lib InlineStatement where
  roots := #[`Cases.InlineStatement]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineSemicolon where
  roots := #[`Cases.InlineSemicolon]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineString where
  roots := #[`Cases.InlineString]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineAttribute where
  roots := #[`Cases.InlineAttribute]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InlineParen where
  roots := #[`Cases.InlineParen]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ExportRaw where
  roots := #[`Cases.ExportRaw]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-! ## A library without the `asm_extern.o` facet

`NoFacet` keeps Lake's default native facets, so its routine is not assembled; the link of
`nofacet_app` must fail with the diagnosis of the missing facet (the `asm_extern.facetcheck` facet of
`AsmExtern.Attr`), not with the linker's undefined symbol. -/

lean_lib NoFacet where
  roots := #[`Cases.NoFacet]

lean_exe nofacet_app where
  root := `NoFacetApp

lean_lib FallbackOrphan where
  roots := #[`Cases.FallbackOrphan]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib FallbackMisnamed where
  roots := #[`Cases.FallbackMisnamed]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceOk where
  roots := #[`Cases.InPlaceOk]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceUnexported where
  roots := #[`Cases.InPlaceUnexported]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceSquat where
  roots := #[`Cases.InPlaceSquat]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib FallbackCollision where
  roots := #[`Cases.FallbackCollision]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceLoop where
  roots := #[`Cases.InPlaceLoop]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceBorrowedProto where
  roots := #[`Cases.InPlaceBorrowedProto]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceProtoOverride where
  roots := #[`Cases.InPlaceProtoOverride]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib FallbackNotInPlace where
  roots := #[`Cases.FallbackNotInPlace]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceExternLoop where
  roots := #[`Cases.InPlaceExternLoop]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib InPlaceOpaqueExtern where
  roots := #[`Cases.InPlaceOpaqueExtern]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
