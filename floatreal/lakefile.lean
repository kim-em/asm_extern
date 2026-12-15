/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! # `asm_extern_floatreal`: the float bridge over the reals

The statements of `AsmExtern.FloatBridge` over `ℝ`: Lean's `Float32` and `Float` operations, and
hardwarefloat's `X86Float.F32` and `X86Float.F64` operations, as the rounding to nearest
(`Real.toNearestFloat32`, `Real.toNearestFloat`) of the exact real result. It needs both the
bridge `AsmExtern.FloatBridge` with hardwarefloat (`..`), and `MathlibFloat` with Mathlib
(`../mathlib`), so it is a package of its own: `asm_extern` does not depend on Mathlib, and
`MathlibFloat` depends on Mathlib only.

Its dependency checkouts are those of `mathlib/`, as for the package of example 3. -/

package asm_extern_floatreal where
  packagesDir := "../mathlib/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

require asm_extern from ".."
require asm_extern_mathlib from ".." / "mathlib"

@[default_target] lean_lib FloatReal
