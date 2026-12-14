/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Comparing a routine with its prototype

The executables that `lake exe check` runs after the linked-image check (`Challenge/Main.lean`, and
`Challenge/MainRSqrt.lean` and `Challenge/MainCbrt.lean` for a single tier) compare each routine
with its prototype on a few inputs, by `toBits`. -/

namespace Challenge.Probe

/-- A few inputs: `±0`, `±1`, `2`, `8`, `1/2`, the smallest subnormal and normal, the largest
finite value, `±∞` and NaN. -/
def inputs : List UInt32 :=
  [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x40000000, 0x41000000, 0x3f000000,
   0x00000001, 0x00800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000]

def hex (n : UInt32) : String :=
  "0x" ++ String.ofList ((Nat.toDigits 16 n.toNat).leftpad 8 '0')

/-- Whether `routine` and `prototype` agree on `inputs`, by `toBits`; each disagreement is
printed. -/
def agrees (name : String) (routine prototype : Float32 → Float32) : IO Bool := do
  let mut ok := true
  for a in inputs do
    let x := Float32.ofBits a
    let r := (routine x).toBits
    let p := (prototype x).toBits
    if r != p then
      IO.eprintln s!"{name} {hex a}: the routine gives {hex r}, its prototype {hex p}"
      ok := false
  return ok

/-- Print the outcome of the executable `exe` and return its exit code. -/
def finish (exe : String) (ok : Bool) (success : String) : IO UInt32 := do
  IO.println (if ok then s!"{exe}: {success}" else s!"{exe}: FAILED")
  return if ok then 0 else 1

end Challenge.Probe
