/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # A false spec, added without kernel checking

`add_unchecked_spec` adds `plusTwo.spec : Implements Inc.prog "inc" (· + 2)` with the proof of
`Inc.inc.spec`, which is about `· + 1`, under `debug.skipKernelTC`. Nothing records that the check
was skipped, and `#print axioms` reports only the standard axioms. `lake run asm_extern_replay` must reject the
certificate of `ReplayFixtures.Use`, which depends on it. This library is not a default target. -/

open Lean Elab Command AsmExtern

elab "add_unchecked_spec" : command => liftTermElabM do
  let ty ← Term.elabTerm (← `(Implements AsmExternTests.Inc.prog "inc" (fun x : UInt64 => x + 2)))
    none
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  withOptions (fun o => debug.skipKernelTC.set o true) do
    addDecl (.thmDecl { name := `ReplayFixtures.plusTwo.spec, levelParams := [], type := ty,
                        value := mkConst ``AsmExternTests.Inc.inc.spec })

add_unchecked_spec

/--
info: 'ReplayFixtures.plusTwo.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReplayFixtures.plusTwo.spec
