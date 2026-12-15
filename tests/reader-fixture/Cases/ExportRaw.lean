/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lean

/-! # Correspondence: an export entry written by hand

`@[export]` checks that its name is an identifier, but the C emitter writes the stored name into
the C file verbatim. An entry added to the attribute's state by hand, not through `@[export]`,
can therefore carry raw C (here a comment that could hide the rest of a declaration). The reader
requires every stored export name to be a single canonical C identifier
(manual, "Extern and export names"). -/

namespace Cases.ExportRaw

def z (a : UInt64) : UInt64 := a

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  match exportAttr.setParam (← getEnv) ``z (.mkSimple "lean_z /*") with
  | .ok env => setEnv env
  | .error e => throwError e

end Cases.ExportRaw
