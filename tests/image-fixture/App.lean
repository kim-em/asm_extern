/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Caller.Use

/-! Calls the routine through `Caller` and exits with a nonzero code if a result is wrong. -/

def main : IO UInt32 := do
  let mut failures := 0
  for (x, expected) in [((0 : UInt64), (2 : UInt64)), (41, 43), (0xFFFFFFFFFFFFFFFF, 1)] do
    let actual := Caller.incTwice x
    if actual == expected then
      IO.println s!"ok: incTwice {x} = {actual}"
    else
      IO.eprintln s!"FAIL: incTwice {x} = {actual}, expected {expected}"
      failures := failures + 1
  return if failures == 0 then 0 else 1
