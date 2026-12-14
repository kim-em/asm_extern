/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import FloatReal
import Lean.Util.CollectAxioms

/-! The axioms of every declaration of `FloatReal` and `MathlibFloat`: only `propext`,
`Classical.choice` and `Quot.sound`. `lake env lean scripts/Axioms.lean` fails otherwise. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (c, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? c then
      let m := mods[idx.toNat]!
      if (`FloatReal).isPrefixOf m || (`MathlibFloat).isPrefixOf m then
        count := count + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless allowed.contains a do bad := bad.push (c, a)
  unless bad.isEmpty do
    throwError m!"declarations with other axioms: {bad.toList}"
  logInfo m!"{count} declarations of FloatReal and MathlibFloat use no axiom beyond propext, \
    Classical.choice and Quot.sound"
