/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Challenge.Probe
import Challenge.RSqrt.Fast

/-! # An executable that calls `rsqrt` only

`lake exe check --tier rsqrt` runs the linked-image check on this executable, then runs the checked
image: it compares `rsqrt` with its prototype on a few inputs, by `toBits` (`Challenge.Probe`). -/

def main : IO UInt32 := do
  let ok ← Challenge.Probe.agrees "rsqrt" rsqrt rsqrt_prototype
  Challenge.Probe.finish "challenge_main_rsqrt" ok "rsqrt agrees with its prototype"
