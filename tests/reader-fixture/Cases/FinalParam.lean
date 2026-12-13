/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Fixture 8b: a final parameter type that differs from the manifest's

The source replaces the compiler's final signature of `f` (an environment-extension entry written
by hand), giving its parameter the type `UInt32`. Everything else is as the attribute wrote it, so
the reader's final-signature check is the one that rejects the routine. -/

namespace Cases.FinalParam

@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

open Lean Compiler LCNF in
run_meta modifyEnv fun env =>
  match getSigCore? env impureSigExt ``f with
  | some s => impureSigExt.addEntry env { s with params := s.params.map ({ · with type := mkConst ``UInt32 }) }
  | none => env

end Cases.FinalParam
