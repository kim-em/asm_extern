/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import MathlibFloat
import Batteries.Linter

/-! The Mathlib-shaped part of `MathlibFloat` (the modules that `MathlibFloat` imports):
`lake env lean scripts/Lint.lean` fails if it imports a module of `asm_extern` or of its
dependencies (`AsmExtern`, `IEEEFloat`, `X86Float`, `Kraken`), or if any of Mathlib's environment
linters reports a problem in it. -/

open Lean Elab Command

run_cmd do
  let roots := [`AsmExtern, `IEEEFloat, `X86Float, `Kraken]
  let bad := (← getEnv).header.moduleNames.filter fun m => roots.any (·.isPrefixOf m)
  unless bad.isEmpty do
    throwError m!"the Mathlib-shaped part of MathlibFloat imports {bad.toList}"

#lint in MathlibFloat
