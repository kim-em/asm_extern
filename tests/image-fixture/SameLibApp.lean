/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Caller.Use
import SameLib.Mod

/-! Links the library `Caller` of this package and the library `Caller` of the package `samelib`,
whose C option is not allowed: the image check must check both. -/

def main : IO UInt32 :=
  return if Caller.incTwice SameLib.two == 4 then 0 else 1
