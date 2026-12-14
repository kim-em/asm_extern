/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! # Example 3, the package (`README.md`)

The contracts, the setup files, the completed fixture of `tests/challenge/`, `challenge_main` and
the checker `lake exe check`. They need Mathlib, which `asm_external` itself does not require, so
they are this package, which requires `asm_external` (`..`) and `asm_external_mathlib`
(`../mathlib`, and through it Mathlib). Run `lake` in this directory.

The modules are named after their files from the repository's root (`srcDir := ".."`), so
`Challenge.RSqrt.Fast` is `Challenge/RSqrt/Fast.lean`. -/

package asm_external_challenge where
  -- The dependency checkouts of `mathlib/`, so that Mathlib and its cache are there only once.
  packagesDir := "../mathlib/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

require asm_external from ".."
require asm_external_mathlib from ".." / "mathlib"

module_data asm_extern.o : FilePath

/-- The frozen definitions: the contracts over the reals (`Challenge.ContractReal`) and in exact
rational arithmetic (`Challenge.Value`, `Challenge.Round`, `Challenge.Contract`), and the proofs
that the two forms agree (`Challenge.Bridge`, `Challenge.ContractReal`). -/
@[default_target] lean_lib Challenge where
  srcDir := ".."
  roots := #[`Challenge]
  -- Explicit modules, so that the setup files and the checker are not part of this library.
  -- `Challenge.Probe` compares a routine with its prototype, for the executables below.
  globs := #[.one `Challenge, .one `Challenge.Value, .one `Challenge.Round,
    .one `Challenge.Contract, .one `Challenge.Bridge, .one `Challenge.ContractReal,
    .one `Challenge.Probe]

/-! The setup files do not build until they are solved, so they are not default targets: each is a
library of its own, with the executable that calls its routine only, so that one tier builds while
the other is unsolved. `ChallengeSolution` holds `challenge_main`, which calls both. -/

lean_lib ChallengeRSqrt where
  srcDir := ".."
  roots := #[`Challenge.RSqrt.Fast, `Challenge.MainRSqrt]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ChallengeCbrt where
  srcDir := ".."
  roots := #[`Challenge.Cbrt.Exact, `Challenge.MainCbrt]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

lean_lib ChallengeSolution where
  srcDir := ".."
  roots := #[`Challenge.Main]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- An executable that calls both routines: the linked-image check runs on it. -/
lean_exe challenge_main where
  srcDir := ".."
  root := `Challenge.Main

/-- An executable that calls `rsqrt` only, for `lake exe check --tier rsqrt`. -/
lean_exe challenge_main_rsqrt where
  srcDir := ".."
  root := `Challenge.MainRSqrt

/-- An executable that calls `cbrt` only, for `lake exe check --tier cbrt`. -/
lean_exe challenge_main_cbrt where
  srcDir := ".."
  root := `Challenge.MainCbrt

/-- `lake exe check`: the checker of example 3 (`Check.lean`). -/
lean_exe check where
  srcDir := ".."
  root := `Challenge.Check

/-- The relaxed contracts of the completed fixture in `tests/challenge/`. -/
@[default_target] lean_lib ChallengeFixture where
  srcDir := ".." / "tests" / "challenge"
  roots := #[`ChallengeFixture]
