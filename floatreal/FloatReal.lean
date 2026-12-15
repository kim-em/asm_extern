/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import FloatReal.Encoding
public import FloatReal.Round
public import FloatReal.Sqrt
public import FloatReal.Ops
public import FloatReal.Float32
public import FloatReal.Float64

/-!
# The float bridge over the reals

This library proves that hardwarefloat's rounding is `MathlibFloat`'s `Real.toNearest`
(`FloatReal.Round`, `FloatReal.Sqrt`), and hence that its operations, and through the bridge
`AsmExtern.FloatBridge` Lean's `Float32` and `Float` operations, are the rounding of the exact
real result (`FloatReal.Ops`, `FloatReal.Float32`, `FloatReal.Float64`).
-/
