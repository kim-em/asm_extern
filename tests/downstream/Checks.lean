/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import MyLib.Xor
import Downstream.Private
import AsmExternTests.Max

/-! Calls assembly defined in this package (`MyLib.myXor`, from the Quick start, and the private
routines of `Downstream`) and in a dependency (`umax`), and exits with a nonzero code if any
result is wrong. -/

def main : IO UInt32 := do
  let mut failures := 0
  for (name, actual, expected) in [
      ("myXor 0xF0 0xFF", MyLib.myXor 0xF0 0xFF, (0x0F : UInt64)),
      ("myXor 0 0", MyLib.myXor 0 0, 0),
      ("myXor 0xFFFFFFFFFFFFFFFF 1", MyLib.myXor 0xFFFFFFFFFFFFFFFF 1, 0xFFFFFFFFFFFFFFFE),
      ("myAnd 0xF0 0x3C", Downstream.myAnd 0xF0 0x3C, 0x30),
      ("myAnd 0xFFFFFFFFFFFFFFFF 0x8000000000000001",
        Downstream.myAnd 0xFFFFFFFFFFFFFFFF 0x8000000000000001, 0x8000000000000001),
      ("myOr 0xF0 0x0F", Downstream.myOr 0xF0 0x0F, 0xFF),
      ("umax 2 9", AsmExternTests.Max.umax 2 9, 9),
      ("umax (2^63) 9", AsmExternTests.Max.umax (2^63) 9, 2^63)] do
    if actual == expected then
      IO.println s!"ok: {name} = {actual}"
    else
      IO.eprintln s!"FAIL: {name} = {actual}, expected {expected}"
      failures := failures + 1
  if failures == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{failures} check(s) failed"
    return 1
