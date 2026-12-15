/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import MathlibFloat.AsmExtern.Encoding
public import MathlibFloat.AsmExtern.Round
public import MathlibFloat.AsmExtern.Sqrt
public import MathlibFloat.AsmExtern.Ops
public import MathlibFloat.AsmExtern.Float32
public import MathlibFloat.AsmExtern.Float64

/-!
# The float bridge over the reals

This library proves that hardwarefloat's rounding is `MathlibFloat`'s `Real.toNearest`
(`MathlibFloat.AsmExtern.Round`, `MathlibFloat.AsmExtern.Sqrt`), and hence that its operations,
and through the bridge `AsmExtern.FloatBridge` Lean's `Float32` and `Float` operations, are the
rounding of the exact real result (`MathlibFloat.AsmExtern.Ops`, `MathlibFloat.AsmExtern.Float32`,
`MathlibFloat.AsmExtern.Float64`).
-/
