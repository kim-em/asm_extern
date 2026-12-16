/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Mismatch

/-! # Runs the verified SSE2 loop next to the Lean prototype

`ByteArray.mismatch16` calls the verified assembly; `mismatch16.prototype` is the code Lean
compiles from the definition. The demo compares the two on pairs of arrays of every length up to a
few hundred bytes, equal or differing at one position, on arrays of different lengths, on an array
compared with itself, and times both. It exits with a nonzero code on any disagreement. -/

open Mismatch

/-- A step of the xorshift64 generator, for inputs. -/
@[inline] def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- `n` pseudo-random bytes from the seed `x`. -/
def randomBytes (n : Nat) (x : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x := x
  for _ in [0:n] do
    x := next x
    b := b.push x.toUInt8
  return b

/-- `mismatch_demo [N]`: `N` (default one thousand) is the number of comparisons of two 64 KiB
arrays, differing at most in their last block, timed. -/
def main (args : List String) : IO UInt32 := do
  let mut failures := 0
  -- Every length up to 300, equal, and differing at every position.
  let mut pairs := 0
  let mut mismatches := 0
  for n in [0:301] do
    let a := randomBytes n (n.toUInt64 + 1)
    let c := a.extract 0 a.size
    pairs := pairs + 1
    if a.mismatch16 c != mismatch16.prototype a c then mismatches := mismatches + 1
    for i in [0:n] do
      let b := a.set! i (a[i]! + 1)
      pairs := pairs + 1
      if a.mismatch16 b != mismatch16.prototype a b then mismatches := mismatches + 1
  -- Arrays of different lengths, with a common prefix.
  for n in [0:100] do
    let a := randomBytes (3 * n) 5
    let b := a.extract 0 (2 * n)
    pairs := pairs + 2
    if a.mismatch16 b != mismatch16.prototype a b then mismatches := mismatches + 1
    if b.mismatch16 a != mismatch16.prototype b a then mismatches := mismatches + 1
  -- An array compared with itself (one object, passed twice).
  let big := randomBytes 100000 7
  pairs := pairs + 1
  if big.mismatch16 big != mismatch16.prototype big big then mismatches := mismatches + 1
  IO.println s!"{if mismatches == 0 then "ok  " else "FAIL"} assembly and Lean agree on \
    {pairs} pairs of arrays ({mismatches} mismatches)"
  if mismatches != 0 then failures := failures + 1
  -- Timing.
  -- `n` is read at run time, so that the compiler cannot evaluate the loops ahead of time. Each
  -- comparison is of a copy of `a` with a byte of its last block cleared, so it scans all of it.
  let n := (args.head? >>= String.toNat?).getD 1000
  let a := randomBytes 65536 (n.toUInt64 + 3)
  let b := a.extract 0 a.size
  let t0 ← IO.monoNanosNow
  let mut x : UInt64 := 0
  for i in [0:n] do x := x ^^^ (a.set! (65535 - i % 16) 0).mismatch16 b
  let t1 ← IO.monoNanosNow
  let mut y : UInt64 := 0
  for i in [0:n] do y := y ^^^ mismatch16.prototype (a.set! (65535 - i % 16) 0) b
  let t2 ← IO.monoNanosNow
  if x != y then failures := failures + 1
  let perByte (dt : Nat) : String :=
    let hundredths := dt * 100 / (n * 65536)
    s!"{hundredths / 100}.{hundredths % 100 / 10}{hundredths % 10} ns"
  IO.println s!"time per byte ({n} comparisons of 64 KiB, including a copy): assembly \
    {perByte (t1 - t0)}, Lean {perByte (t2 - t1)}"
  if failures == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{failures} checks failed"
    return 1
