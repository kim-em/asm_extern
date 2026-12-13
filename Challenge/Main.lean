/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Challenge.RSqrt.Fast
import Challenge.Cbrt.Exact

/-! # An executable that calls both routines

`lake exe check` runs the linked-image check on this executable, then runs the checked image: it
compares each routine with its prototype on a few inputs, by `toBits`. -/

/-- A few inputs: `±0`, `±1`, `2`, `8`, `1/2`, the smallest subnormal and normal, the largest
finite value, `±∞` and NaN. -/
def inputs : List UInt32 :=
  [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x40000000, 0x41000000, 0x3f000000,
   0x00000001, 0x00800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000]

def hex (n : UInt32) : String :=
  "0x" ++ String.ofList ((Nat.toDigits 16 n.toNat).leftpad 8 '0')

def main : IO UInt32 := do
  let mut ok := true
  for a in inputs do
    let x := Float32.ofBits a
    for (name, routine, prototype) in
        [("rsqrt", rsqrt, rsqrt_prototype), ("cbrt", cbrt, cbrt_prototype)] do
      let r := (routine x).toBits
      let p := (prototype x).toBits
      if r != p then
        IO.eprintln s!"{name} {hex a}: the routine gives {hex r}, its prototype {hex p}"
        ok := false
  IO.println (if ok then "challenge_main: both routines agree with their prototypes"
    else "challenge_main: FAILED")
  return if ok then 0 else 1
