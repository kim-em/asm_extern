/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! # `asm_extern_mathlib`: binary floating point over the reals

A separate package, so that `asm_extern` itself does not depend on Mathlib. Its library
`MathlibFloat` has two parts:
* the modules `MathlibFloat.Data.*`, imported by `MathlibFloat`, depend on Mathlib only. They are
  written to Mathlib's conventions so that they can be moved there: `MathlibFloat.X` is meant to
  become `Mathlib.X`. Example 3 (`Challenge/`) relates them to its exact rational definitions;
* the modules `MathlibFloat.AsmExtern.*`, imported by `MathlibFloat.AsmExtern`, state over `ℝ`
  the statements of `AsmExtern.FloatBridge`: Lean's `Float32` and `Float` operations, and
  hardwarefloat's `X86Float.F32` and `X86Float.F64` operations, as the rounding to nearest
  (`Real.toNearestFloat32`, `Real.toNearestFloat`) of the exact real result. They need the bridge
  `AsmExtern.FloatBridge`, from `asm_extern` (`..`).

`scripts/Lint.lean` checks that the first part does not import `asm_extern` or its dependencies.

Its dependency checkouts, `.lake/packages`, are also those of the package of example 3
(`Challenge/lakefile.lean`), so that Mathlib and its cache are there only once.
-/

package asm_extern_mathlib where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

require asm_extern from ".."
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.37.0-rc2"

/-- Mathlib's own style linters run on this library, as they would in Mathlib. -/
@[default_target] lean_lib MathlibFloat where
  globs := #[.andSubmodules `MathlibFloat]
  leanOptions := #[⟨`weak.linter.mathlibStandardSet, true⟩]

/-- Tests of `MathlibFloat`, as Mathlib's `MathlibTest`. -/
@[default_target] lean_lib MathlibFloatTest where
  globs := #[.submodules `MathlibFloatTest]
