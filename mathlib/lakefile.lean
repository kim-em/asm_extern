/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! # `asm_extern_mathlib`: binary floating point over the reals

A separate package, so that `asm_extern` itself does not depend on Mathlib. Its library
`MathlibFloat` depends on Mathlib only. It is written to Mathlib's conventions so that it can be
moved there: `MathlibFloat.X` is meant to become `Mathlib.X`. Example 3 (`Challenge/`) relates it
to its exact rational definitions.

Its dependency checkouts, `.lake/packages`, are also those of the package of example 3
(`Challenge/lakefile.lean`), so that Mathlib and its cache are there only once.
-/

package asm_extern_mathlib where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.37.0-rc2"

/-- Mathlib's own style linters run on this library, as they would in Mathlib. -/
@[default_target] lean_lib MathlibFloat where
  leanOptions := #[⟨`weak.linter.mathlibStandardSet, true⟩]

/-- Tests of `MathlibFloat`, as Mathlib's `MathlibTest`. -/
@[default_target] lean_lib MathlibFloatTest where
  globs := #[.submodules `MathlibFloatTest]
