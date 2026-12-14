/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import FNV1a
import Lean.Environment

/-! # Runs the verified FNV-1a loop next to the Lean prototype

`ByteArray.fnv1a` calls the verified assembly; `fnv1a_prototype` is the code Lean compiles from
the definition. The demo checks the test vectors, compares the two on arrays of every length up to
a few kilobytes and on larger ones (Lean's small-object allocator serves objects up to 4096 bytes,
larger ones come from `malloc`), on an array shared between two references, on slices of one
array, and on arrays in a compacted region (the form of `.olean` data, written by
`saveModuleData` and mapped back by `readModuleData`, read-only where the mapping succeeds), and
times both. It exits with a nonzero code on any disagreement. -/

open FNV1a

/-- `x` as 16 hexadecimal digits. -/
def hex (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "0x" ++ "".pushn '0' (16 - s.length) ++ s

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

/-- Writes `bs` to `path` with Lean's compactor (`saveModuleData`, as for `.olean` files), reads
it back (`readModuleData`) and returns the arrays as they lie in the compacted region, and whether
the region is a memory mapping of the file. The region is never freed. -/
unsafe def compacted (path : System.FilePath) (bs : Array ByteArray) :
    IO (Array ByteArray × Bool) := do
  let entries : Array (Lean.Name × Array Lean.EnvExtensionEntry) :=
    #[(`fnv1a, bs.map unsafeCast)]
  Lean.saveModuleData path `FNV1aDemo.compacted
    { isModule := false, imports := #[], constNames := #[], constants := #[],
      extraConstNames := #[], entries }
  let (d, region) ← Lean.readModuleData path
  let some (_, es) := d.entries[0]? | throw (IO.userError "compacted: no entries")
  return (es.map unsafeCast, region.isMemoryMapped)

/-- `fnv1a_demo [N]`: `N` (default one thousand) is the number of hashes of a 64 KiB array timed. -/
unsafe def main (args : List String) : IO UInt32 := do
  let mut failures := 0
  for (s, expected) in [("", 0xcbf29ce484222325), ("a", 0xaf63dc4c8601ec8c),
      ("foobar", 0x85944171f73967e8)] do
    let b := s.toUTF8
    let asm := b.fnv1a
    let lean := fnv1a_prototype b
    let ok := asm == expected && lean == expected
    unless ok do failures := failures + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} fnv1a {repr s}: assembly {hex asm}, \
      Lean {hex lean}, expected {hex expected}"
  -- Every length up to 5000 (both sides of the small-object limit), and some large arrays.
  let mut mismatches := 0
  let lengths := (List.range 5001) ++ [65536, 100000, 1000000]
  for n in lengths do
    let b := randomBytes n (n.toUInt64 + 1)
    if b.fnv1a != fnv1a_prototype b then mismatches := mismatches + 1
  IO.println s!"{if mismatches == 0 then "ok  " else "FAIL"} assembly and Lean agree on \
    {lengths.length} arrays of lengths 0 to 1000000 ({mismatches} mismatches)"
  if mismatches != 0 then failures := failures + 1
  -- A shared array (reference count above one) and arrays built by `extract` from it.
  let big := randomBytes 10000 7
  let shared := big
  let ok := shared.fnv1a == big.fnv1a && big.fnv1a == fnv1a_prototype big &&
    (List.range 50).all fun i =>
      let s := big.extract (i * 97) (i * 97 + i * 31)
      s.fnv1a == fnv1a_prototype s
  IO.println s!"{if ok then "ok  " else "FAIL"} a shared array and 50 slices of it"
  unless ok do failures := failures + 1
  -- Arrays in a compacted region: below and above the small-object limit.
  let originals := #[ByteArray.empty, randomBytes 1 11, randomBytes 100 12, randomBytes 4096 13,
    randomBytes 100000 14]
  let (h, path) ← IO.FS.createTempFile
  h.truncate
  let (cs, mapped) ← compacted path originals
  IO.FS.removeFile path
  let ok := cs.size == originals.size &&
    (cs.zip originals).all fun (c, o) => c.fnv1a == fnv1a_prototype o && c.data == o.data
  IO.println s!"{if ok then "ok  " else "FAIL"} {cs.size} arrays in a compacted region \
    ({if mapped then "a read-only mapping of the file" else "read into memory"})"
  unless ok do failures := failures + 1
  -- Timing.
  -- `n` is read at run time, so that the compiler cannot evaluate the loops ahead of time.
  let n := (args.head? >>= String.toNat?).getD 1000
  let b := randomBytes 65536 (n.toUInt64 + 3)
  let t0 ← IO.monoNanosNow
  let mut a : UInt64 := 0
  for i in [0:n] do a := a ^^^ (b.set! (i % 65536) 0).fnv1a
  let t1 ← IO.monoNanosNow
  let mut c : UInt64 := 0
  for i in [0:n] do c := c ^^^ fnv1a_prototype (b.set! (i % 65536) 0)
  let t2 ← IO.monoNanosNow
  if a != c then failures := failures + 1
  let perByte (dt : Nat) : String :=
    let hundredths := dt * 100 / (n * 65536)
    s!"{hundredths / 100}.{hundredths % 100 / 10}{hundredths % 10} ns"
  IO.println s!"time per byte ({n} hashes of 64 KiB, including a copy): assembly \
    {perByte (t1 - t0)}, Lean {perByte (t2 - t1)}"
  if failures == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{failures} checks failed"
    return 1
