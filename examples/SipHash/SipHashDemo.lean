/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import SipHash

/-! # Runs clang's SipHash-1-3 next to the Lean prototype

`siphash13` calls the verified assembly; `siphash13_prototype` is the code Lean compiles from the
definition. The demo checks the test vectors, compares the two on a million random inputs, and
times both. It exits with a nonzero code on any disagreement. -/

open SipHash

/-- The test vectors of `SipHash.lean`: key, message, expected SipHash-1-3. -/
def vectors : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  [(0, 0, 0, 0xbd60acb658c79e45),
   (0, 0, 0x0706050403020100, 0xead411e67ebe2eea),
   (0, 0, 0xffffffffffffffff, 0x2f205be2fec8e38d),
   (0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x0706050403020100, 0x369095118d299a8e)]

/-- `x` as 16 hexadecimal digits. -/
def hex (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "0x" ++ "".pushn '0' (16 - s.length) ++ s

/-- A step of the xorshift64 generator, for inputs. -/
@[inline] def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- Hash `n` successive inputs with the assembly, folding the results so that no call is
optimized away. -/
def runAsm (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | n + 1 => let k1 := next x; let m := next k1; runAsm n (next m) (acc ^^^ siphash13 x k1 m)

/-- The same loop, with the Lean prototype. -/
def runLean (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | n + 1 =>
    let k1 := next x; let m := next k1; runLean n (next m) (acc ^^^ siphash13_prototype x k1 m)

/-- `siphash_demo [N]`: `N` (default ten million) is the number of calls timed. -/
def main (args : List String) : IO UInt32 := do
  let mut failures := 0
  for (k0, k1, m, expected) in vectors do
    let asm := siphash13 k0 k1 m
    let lean := siphash13_prototype k0 k1 m
    let ok := asm == expected && lean == expected
    unless ok do failures := failures + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} siphash13 {hex k0} {hex k1} {hex m}: \
      assembly {hex asm}, Lean {hex lean}, expected {hex expected}"
  -- A million random inputs, compared one by one.
  let mut x : UInt64 := 1
  let mut mismatches := 0
  for _ in [0:1000000] do
    let k0 := x
    let k1 := next x
    let m := next k1
    x := next m
    if siphash13 k0 k1 m != siphash13_prototype k0 k1 m then mismatches := mismatches + 1
  IO.println s!"{if mismatches == 0 then "ok  " else "FAIL"} assembly and Lean agree on 1000000 \
    random inputs ({mismatches} mismatches)"
  if mismatches != 0 then failures := failures + 1
  -- Timing.
  -- `n` is read at run time, so that the compiler cannot evaluate the loops ahead of time.
  let n := (args.head? >>= String.toNat?).getD 10000000
  let t0 ← IO.monoNanosNow
  let a := runAsm n 1 0
  let t1 ← IO.monoNanosNow
  let b := runLean n 1 0
  let t2 ← IO.monoNanosNow
  if a != b then failures := failures + 1
  let ns (dt : Nat) : String :=
    let tenths := dt * 10 / n
    s!"{tenths / 10}.{tenths % 10} ns"
  IO.println s!"time per call ({n} calls): assembly {ns (t1 - t0)}, Lean {ns (t2 - t1)}"
  if failures == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{failures} checks failed"
    return 1
