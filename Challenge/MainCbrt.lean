/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Challenge.Probe
import Challenge.Cbrt.Exact

/-! # An executable that calls `cbrt` only

`lake exe check --tier cbrt` runs the linked-image check on this executable, then runs the checked
image: it compares `cbrt` with its prototype on a few inputs, by `toBits` (`Challenge.Probe`). -/

def main : IO UInt32 := do
  let ok ← Challenge.Probe.agrees "cbrt" cbrt cbrt_prototype
  Challenge.Probe.finish "challenge_main_cbrt" ok "cbrt agrees with its prototype"
