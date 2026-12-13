/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Override.Inc

/-! Fixture 4e: calls the routine `Override.inc` and its compiled prototype `Override.incImpl` on
the same inputs, and reports every value on which they differ. -/

def main : IO UInt32 := do
  let mut mismatches := 0
  for x in [(0 : UInt64), 41, 0xFFFFFFFFFFFFFFFF] do
    let routine := Override.inc x
    let prototype := Override.incImpl x
    if routine != prototype then
      IO.println s!"mismatch: on {x}, the routine `asm_extern_Override_inc` gives {routine}, but \
        the compiled prototype `Override.incImpl` gives {prototype}"
      mismatches := mismatches + 1
  return if mismatches == 0 then 0 else 1
