/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! A stand-in with the name of a checker executable. Running it fails the build. -/

def main : IO UInt32 := do
  IO.eprintln "shadow executable: a target of the downstream package was used as a checker"
  return 1
