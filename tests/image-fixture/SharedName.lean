/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Caller.Use

/-! The root of the executable `Routines_shared`, whose name is that of the shared library
`Routines:shared` with `:` replaced: the two image checks must not share a record. -/

def main : IO UInt32 :=
  return if Caller.incTwice 0 == 2 then 0 else 1
