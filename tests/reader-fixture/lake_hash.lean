/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake

/-! `lean --run lake_hash.lean FILE` prints Lake's hash of `FILE`, as Lake writes it to `FILE.hash`
(used by `run.sh` to substitute a build artifact consistently with its recorded hash). -/

def main (args : List String) : IO Unit := do
  let [f] := args | throw <| .userError "usage: lean --run lake_hash.lean FILE"
  IO.println (← Lake.computeBinFileHash f).toString
