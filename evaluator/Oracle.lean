/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Challenge.Contract

/-! # The exact oracle of the benchmark protocol

```
lake env lean --run ../evaluator/Oracle.lean cbrt|rsqrt FILE
```

run in `Challenge/`, the package of example 3.

`FILE` is a dump of the benchmark (`Challenge/bench/bench.c --dump`): one input and one output per
line, as hexadecimal bit patterns. For `cbrt`, each output must be `Challenge.ieeeCbrt` of the
input, bit for bit (a NaN as any NaN encoding, since C passes NaNs through unchanged); for
`rsqrt`, each output must satisfy the inequality of `Challenge.Accurate` for its input. Both are
evaluated from the contract's own definitions, in exact rational arithmetic. The contracts over the
reals are equivalent to these (`Challenge.ieeeCbrt_eq`, `Challenge.accurate_iff`). -/

open Challenge

def parseHex (s : String) : Option UInt32 :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c && c ≤ '9' then some (n * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10))
    else none) (some 0) |>.bind fun n => if n < 2 ^ 32 then some n.toUInt32 else none

def isNaNBits (b : UInt32) : Bool := (b &&& 0x7fffffff) > 0x7f800000

/-- Whether the output bits `y` are right for the input bits `x`. -/
def ok (routine : String) (x y : UInt32) : Bool :=
  let fx := Float32.ofBits x
  if routine == "cbrt" then
    let e := (ieeeCbrt fx).toBits
    if isNaNBits e then isNaNBits y else e == y
  else
    match fx.toRat?, (Float32.ofBits y).toRat? with
    | some v, some r => !fx.isPositiveNormal ||
        (0 < r && (1 - ε) ^ 2 ≤ r ^ 2 * v && r ^ 2 * v ≤ (1 + ε) ^ 2)
    | _, _ => !fx.isPositiveNormal

def hex (n : UInt32) : String := String.ofList ((Nat.toDigits 16 n.toNat).leftpad 8 '0')

def main (args : List String) : IO UInt32 := do
  let [routine, file] := args | IO.eprintln "usage: Oracle.lean cbrt|rsqrt FILE"; return 2
  unless routine == "cbrt" || routine == "rsqrt" do
    IO.eprintln s!"oracle: unknown routine {routine}"; return 2
  let mut n := 0
  let mut bad := 0
  for line in (← IO.FS.lines file) do
    let some (x, y) := match line.splitOn " " with
        | [a, b] => (parseHex a).bind fun x => (parseHex b).map (x, ·)
        | _ => none
      | IO.eprintln s!"oracle: bad line {line}"; return 1
    n := n + 1
    unless ok routine x y do
      bad := bad + 1
      if bad ≤ 10 then IO.eprintln s!"oracle: {routine} {hex x} gives {hex y}, which is wrong"
  IO.println s!"oracle: {routine}: {n} outputs checked, {bad} wrong"
  return if bad == 0 && n > 0 then 0 else 1
