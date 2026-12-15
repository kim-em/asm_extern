/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Challenge.Probe
import Challenge.RSqrt.Fast
import Challenge.Cbrt.Exact

/-! # An executable that calls both routines

`lake exe check` runs the linked-image check on this executable, then runs the checked image: it
compares each routine with its prototype on a few inputs, by `toBits` (`Challenge.Probe`). -/

def main : IO UInt32 := do
  let r ← Challenge.Probe.agrees "rsqrt" rsqrt rsqrt.prototype
  let c ← Challenge.Probe.agrees "cbrt" cbrt cbrt.prototype
  Challenge.Probe.finish "challenge_main" (r && c) "both routines agree with their prototypes"
