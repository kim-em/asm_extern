/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Needs.F

/-! Prints `Needs.f` of a few values (fixture 9a runs it before and after editing `f.s`). -/

def main : IO Unit := do
  for x in [0, 5, 0x8000000000000001, 0xFFFFFFFFFFFFFFFF] do
    IO.println s!"f {x} = {Needs.f x}"
