/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Stale.Inc

/-! Calls the routine of `Stale` (the leftover-aggregate fixture). -/

def main : IO UInt32 :=
  return if Stale.inc 41 == 42 then 0 else 1
