/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.FloatBridge.Float32
public import AsmExtern.FloatBridge.Float64

/-!
# The `Float32.Model` and `Float.Model` bridge to `X86Float`

Kraken's semantics computes the scalar SSE operations with `X86Float` (`X86Float.F32`,
`X86Float.F64`); Lean's `Float32` and `Float` are specified by `Float32.Model` and `Float.Model`.
This library proves that the two agree on every operation the profile admits whose Lean counterpart
has a model, and states the exact relation where they differ. The list of operations is in
the manual, "Float instructions in Lean's terms".

The generic statements are over a core `Float.Model.Format` (`AsmExtern.FloatBridge.Ops`,
`Div`, `Sqrt`, `Cmp`, `Conv`); `Float32` and `Float64` instantiate them.
-/
