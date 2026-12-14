/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! # `asm_external_mathlib`: binary floating point over the reals

A separate package, so that `asm_external` itself does not depend on Mathlib. It has two
libraries:
* `MathlibFloat` depends on Mathlib only. It is written to Mathlib's conventions so that it can be
  moved there: `MathlibFloat.X` is meant to become `Mathlib.X`.
* `AsmExternalMathlib` relates it to `asm_external`'s example 3 (`Challenge/`).
-/

package asm_external_mathlib where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.37.0-rc2"

require asm_external from ".."

/-- Mathlib's own style linters run on this library, as they would in Mathlib. -/
@[default_target] lean_lib MathlibFloat where
  leanOptions := #[⟨`weak.linter.mathlibStandardSet, true⟩]

@[default_target] lean_lib AsmExternalMathlib
