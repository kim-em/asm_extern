/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Caller.Use

/-! The root of an executable whose file name is `replay.json`, the name of a record beside the
checked image. -/

def main : IO UInt32 :=
  return if Caller.incTwice 0 == 2 then 0 else 1
