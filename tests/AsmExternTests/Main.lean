/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Double
import AsmExternTests.Inc
import AsmExternTests.IsZero
import AsmExternTests.Max
import AsmExternTests.BitScan
import AsmExternTests.Errors
import AsmExternTests.Stack
import AsmExternTests.Access
import AsmExternTests.ObjCheck
import AsmExternTests.Subset
import AsmExternTests.Freeze
import AsmExternTests.RoundTrip
import AsmExternTests.Include
import AsmExternTests.Manifest
import AsmExternTests.USizeRoutines
import AsmExternTests.TypeArgs
import AsmExternTests.Float
import AsmExternTests.FloatSubset
import AsmExternTests.FloatTable
import AsmExternTests.ConstLoads
import AsmExternTests.Aligned
import AsmExternTests.ConstPool
import AsmExternTests.Exec
import AsmExternTests.Float64
import AsmExternTests.FloatCanon
import AsmExternTests.SignBits
import AsmExternTests.Signatures
import AsmExternTests.StackMem
import AsmExternTests.Frames
import AsmExternTests.AluMem
import AsmExternTests.IsElf64
import AsmExternTests.Objects
import AsmExternTests.Arrays
import AsmExternTests.Command
import AsmExternTests.InPlace
import AsmExternTests.AddN
import AsmExternTests.SubN
import AsmExternTests.Mul1
import AsmExternTests.AddMul1
import AsmExternTests.SubMul1
import Lean.Environment

/-! # Runs the linked assembly and checks its results

`lake test` builds every test module (including the `#guard_msgs` rejection tests) and runs this
executable, which exits with a nonzero code if any result is wrong. -/

open AsmExternTests

def check {α : Type} [BEq α] [ToString α] (failures : IO.Ref Nat) (name : String)
    (actual expected : α) : IO Unit := do
  if actual == expected then
    IO.println s!"ok: {name} = {actual}"
  else
    IO.eprintln s!"FAIL: {name} = {actual}, expected {expected}"
    failures.modify (· + 1)
  -- Flushed, so that a crash later (a mutant of `tests/inplace/mutants.sh`) keeps every line.
  (← IO.getStdout).flush

/-- `n` floats with pseudo-random bit patterns (NaNs and infinities among them) from the seed `x`. -/
def randomFloats (n : Nat) (x : UInt64) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  let mut x := x
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    a := a.push (Float.ofBits x)
  return a

/-- Writes the groups of objects `gs` to `path` with Lean's compactor (`saveModuleData`, as for
`.olean` files), reads them back (`readModuleData`) and returns the objects as they lie in the
compacted region, and whether the region is a memory mapping of the file. The region is never
freed. One region holds all the groups: a second region read by the same process was read into
memory rather than mapped. -/
unsafe def compacted (path : System.FilePath) (gs : Array (Array Lean.EnvExtensionEntry)) :
    IO (Array (Array Lean.EnvExtensionEntry) × Bool) := do
  let entries := gs.mapIdx fun i g => (Lean.Name.mkSimple s!"group{i}", g)
  Lean.saveModuleData path `AsmExternTests.compacted
    { isModule := false, imports := #[], constNames := #[], constants := #[],
      extraConstNames := #[], entries }
  let (d, region) ← Lean.readModuleData path
  unless d.entries.size == gs.size do throw (IO.userError "compacted: unexpected entries")
  return (d.entries.map (·.2), region.isMemoryMapped)

/-- `n` pseudo-random words from the seed `x`. -/
def randomWords (n : Nat) (x : UInt64) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  let mut x := x
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    a := a.push x
  return a

/-- The four array routines against their prototypes, on arrays built from the same words. -/
def arraysOk (ws : Array UInt64) : Bool :=
  let u8 := ws.map (·.toUInt8)
  let u32 := ws.map (·.toUInt32)
  let fl := ws.map Float.ofBits
  Arrays.sumU8 u8 == Arrays.sumU8.prototype u8 &&
    Arrays.sumU32 u32 == Arrays.sumU32.prototype u32 &&
    Arrays.sumU64 ws == Arrays.sumU64.prototype ws &&
    Arrays.xorF fl == Arrays.xorF.prototype fl

/-- A string of `n` pseudo-random characters of one to four bytes, built with `String.push`. -/
def randomString (n : Nat) (x : UInt64) : String := Id.run do
  let mut s := ""
  let mut x := x
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    let c : UInt64 := match x % 4 with
      | 0 => (x >>> 8) % 0x80
      | 1 => (0x80 : UInt64) + (x >>> 8) % 0x780
      | 2 => (0xe000 : UInt64) + (x >>> 8) % 0x2000
      | _ => (0x10000 : UInt64) + (x >>> 8) % 0x100000
    s := s.push (Char.ofNat c.toNat)
  return s

/-- The three `String` routines against Lean: `byteSize` is `utf8ByteSize`, and `length64` (the
`m_length` field) and `leadBytes` (counted from the bytes) are both the number of characters,
here `s.toList.length`, which decodes the bytes. -/
def stringOk (s : String) : Bool :=
  Objects.byteSize s == s.utf8ByteSize.toUInt64 &&
    Objects.length64 s == s.toList.length.toUInt64 &&
    Objects.leadBytes s == s.toList.length.toUInt64

/-- A fresh `ByteArray` of `n` bytes 7, allocated when the action runs (not a closed term, which
would be made persistent). -/
@[noinline] def freshBytes (n : Nat) : IO ByteArray := pure ⟨Array.replicate n 7⟩

/-- `n`, read in `IO`, so that what is built from it is not a closed term. -/
@[noinline] def freshSize (n : Nat) : IO Nat := pure n

/-- The address of `a`, read in `IO`, so that the read stays before the call that consumes `a`. -/
@[noinline] unsafe def addrOf (a : @& ByteArray) : IO USize := pure (ptrAddrUnsafe a)

/-- A persistent `ByteArray` (count 0): a closed term, which the compiler emits as static data in
a read-only segment. -/
def persistentBytes : ByteArray := ⟨#[7, 7, 7]⟩

/-- The in-place routine `zeroFirst` (`AsmExternTests.InPlace`) on an exclusive array, which it
must update in place, and on shared, persistent and multi-threaded arrays, for which it must leave
through the fallback to the compiled prototype, which copies. Each case names the routine's
mutant it kills. -/
unsafe def inPlaceChecks (check : String → Bool → IO Unit) : IO Unit := do
  -- Exclusive (count 1): the same object, updated. Kills: the fallback always taken (the
  -- prototype copies, so the address differs).
  let a ← freshBytes 4
  let pa ← addrOf a
  let b := InPlace.zeroFirst a
  check "zeroFirst exclusive: in place" ((← addrOf b) == pa)
  check "zeroFirst exclusive: value" (b.toList == [0, 7, 7, 7])
  -- Exclusive and empty: returned as it is.
  let e ← freshBytes 0
  let pe ← addrOf e
  let e' := InPlace.zeroFirst e
  check "zeroFirst exclusive empty: in place" ((← addrOf e') == pe && e'.size == 0)
  -- Shared (count 2, the caller uses `s` after the call). Kills: the fast path at any positive
  -- count (`jl` in place of `jne`), which would change `s` under the caller.
  let s ← freshBytes 4
  let s' := InPlace.zeroFirst s
  check "zeroFirst shared: value" (s'.toList == [0, 7, 7, 7])
  check "zeroFirst shared: original unchanged" (s.toList == [7, 7, 7, 7])
  check "zeroFirst shared: copied" ((← addrOf s') != (← addrOf s))
  -- Persistent (count 0). Kills: the fast path at a count of at most 1 (`jg` in place of `jne`),
  -- whose store to the read-only array faults.
  let p' := InPlace.zeroFirst persistentBytes
  check "zeroFirst persistent: value" (p'.toList == [0, 7, 7])
  check "zeroFirst persistent: original unchanged" (persistentBytes.toList == [7, 7, 7])
  -- Multi-threaded (a negative count: the result of a task, which other threads may share).
  -- Kills the guard that updates negative counts in place.
  let n ← freshSize 4
  let m := (Task.spawn fun _ => ByteArray.mk (Array.replicate n 7)).get
  let m' := InPlace.zeroFirst m
  check "zeroFirst multi-threaded: value" (m'.toList == [0, 7, 7, 7])
  check "zeroFirst multi-threaded: original unchanged" (m.toList == [7, 7, 7, 7])
  check "zeroFirst multi-threaded: copied" ((← addrOf m') != (← addrOf m))

/-- The little-endian value of the bytes `[0, len)` of `b`, a byte past the end read as 0. -/
def natOfBytes (b : ByteArray) (len : Nat) : Nat :=
  (List.range len).foldr (fun i acc => acc * 256 + b[i]!.toNat) 0

/-- The `len` low bytes of `v`, little-endian. -/
def bytesOfNat (v len : Nat) : List UInt8 :=
  (List.range len).map fun i => (v / 256 ^ i % 256).toUInt8

/-- `addN` computed with `Nat`, for `r` of `8 (n + 1)` bytes: the `8 (n + 1)` bytes of
`x + y + [cin ≠ 0]` over the low `n` limbs of `x` and `y`. -/
def addNRef (rsize : Nat) (x y : ByteArray) (cin : UInt64) : List UInt8 :=
  let n := rsize / 8 - 1
  bytesOfNat (natOfBytes x (8 * n) + natOfBytes y (8 * n) + if cin != 0 then 1 else 0) (8 * (n + 1))

/-- A persistent `r` of three limbs (count 0). -/
def persistentLimbs : ByteArray := ⟨Array.replicate 24 7⟩

/-- `f r x y cin`, not inlined. Applied to `AddN.addN.proto`, it makes the prototype a closure, so
the image keeps the closure-ABI wrapper `addN.proto._boxed`, which the `_boxed` mutant of
`tests/inplace/mutants.sh` makes the fallback target. -/
@[noinline] def applyAddN (f : ByteArray → ByteArray → ByteArray → UInt64 → ByteArray)
    (r x y : ByteArray) (cin : UInt64) : ByteArray :=
  f r x y cin

/-- The in-place routine `addN` (`AsmExternTests.AddN`): on an exclusive `r` it must update `r` in
place; on a shared or persistent `r`, or one that fails a size check, it must leave through the
fallback, the compiled prototype, which copies. The values are checked against `addNRef`. Each
case names the mutant of `tests/inplace/mutants.sh` it kills. -/
unsafe def addNChecks (check : String → Bool → IO Unit) : IO Unit := do
  -- Two limbs of all ones plus one, with a carry into the carry limb, and a carry in.
  let x : ByteArray := ⟨Array.replicate 16 0xff⟩
  let y : ByteArray := ⟨#[1] ++ Array.replicate 15 0⟩
  -- Exclusive (count 1): the same object, updated. Kills: the fallback always taken (the
  -- prototype copies, so the address differs), and the saved pointer restored to the wrong
  -- register (the result is not the array).
  let a ← freshBytes 24
  let pa ← addrOf a
  let b := AddN.addN a x y 0
  check "addN exclusive: in place" ((← addrOf b) == pa)
  check "addN exclusive: value" (b.toList == addNRef 24 x y 0)
  let a ← freshBytes 24
  let pa ← addrOf a
  let b := AddN.addN a x x 7
  check "addN exclusive, carry in: in place" ((← addrOf b) == pa)
  check "addN exclusive, carry in: value" (b.toList == addNRef 24 x x 7)
  -- Shared (count 2, the caller uses `s` after the call). Kills: the fast path at a count above
  -- 1 (`jl` in place of `jne`), which would change `s` under the caller.
  let s ← freshBytes 24
  let s' := AddN.addN s x y 1
  check "addN shared: value" (s'.toList == addNRef 24 x y 1)
  check "addN shared: original unchanged" (s.toList == List.replicate 24 7)
  check "addN shared: copied" ((← addrOf s') != (← addrOf s))
  -- Persistent (count 0): a closed term, built at initialization and marked persistent, in the
  -- writable heap. Kills: the fast path at a count of at most 1 (`jg` in place of `jne`), which
  -- would change it.
  let p' := AddN.addN persistentLimbs x y 0
  check "addN persistent: value" (p'.toList == addNRef 24 x y 0)
  check "addN persistent: original unchanged" (persistentLimbs.toList == List.replicate 24 7)
  -- Exclusive, with `x` shorter than the limbs of `r`: the size check falls back, and the
  -- prototype reads the missing limb as 0.
  let u ← freshBytes 24
  let pu ← addrOf u
  let short : ByteArray := ⟨Array.replicate 8 0xff⟩
  let u' := AddN.addN u short y 0
  check "addN short x: value" (u'.toList == addNRef 24 short y 0)
  check "addN short x: copied" ((← addrOf u') != pu)
  -- Exclusive, with a size that is not a multiple of 8: limb 0 is the carry in, the rest is kept.
  let v ← freshBytes 12
  let pv ← addrOf v
  let v' := AddN.addN v x y 1
  check "addN size 12: value" (v'.toList == [1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7])
  check "addN size 12: copied" ((← addrOf v') != pv)
  -- Exclusive and empty: the size check `m_size ≥ 8` falls back.
  let e ← freshBytes 0
  check "addN empty: value" ((AddN.addN e x y 1).size == 0)
  -- The prototype as a closure agrees with the reference.
  let c ← freshBytes 24
  check "addN prototype: value" ((applyAddN AddN.addN.proto c x y 1).toList == addNRef 24 x y 1)

/-! The aliasing callers of the in-place design (§3.2), compiled: each passes one array as the
owned `r` and as a borrowed `x` or `y`, and the compiler's RC pass increments it first, so the
count at the call is at least 2 and `addN` falls back. A compiler or attribute change that dropped
the increment would let the fast path overwrite an array the caller still uses (`callLater`,
`callBorrowed`). The last caller passes distinct arrays and takes the fast path. -/

/-- `a` owned and dead after the call. -/
@[noinline] def callAAA (a : ByteArray) : ByteArray := AddN.addN a a a 0
/-- `a` passed as `r` and `y`. -/
@[noinline] def callABA (a b : ByteArray) : ByteArray := AddN.addN a b a 1
/-- `a` borrowed by the caller. -/
@[noinline] def callBorrowed (a : @& ByteArray) : ByteArray := AddN.addN a a a 0
/-- `a` used after the call. -/
@[noinline] def callLater (a : ByteArray) : ByteArray × List UInt8 × Nat :=
  (AddN.addN a a a 0, a.toList, a.size)
/-- `r` and `x` a projection of an owned pair. -/
@[noinline] def callProj (s : ByteArray × ByteArray) : ByteArray := AddN.addN s.1 s.1 s.2 0
/-- `r`, `x` and `y` bound by a `match` on an owned pair. -/
@[noinline] def callMatch (s : ByteArray × ByteArray) : ByteArray :=
  match s with
  | (p, _) => AddN.addN p p p 0
/-- `addN a a a 0` as the argument of a tail call, `n` times. -/
@[noinline] def loopy (a : ByteArray) : Nat → ByteArray
  | 0 => a
  | n + 1 => loopy (AddN.addN a a a 0) n
/-- `a` owned and distinct from `b`. -/
@[noinline] def callDistinct (a b : ByteArray) : ByteArray := AddN.addN a b b 0

/-- The callers above on fresh arrays: values against `addNRef`, results at a new address (the
fallback copies), inputs still in use unchanged, and the distinct caller in place. The reference
values are computed from fresh arrays too, not from a closed term that the compiler could share
with `persistentLimbs`. Kills: the fast path at a count of 2 (the guard `cmpl $2`), by every
`copied` check. -/
unsafe def addNCallerChecks (check : String → Bool → IO Unit) : IO Unit := do
  let ra ← freshBytes 24
  let seven := ra.toList
  let ref (cin : UInt64) := addNRef 24 ra ra cin
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := callAAA a
  check "addN caller a a a: value" (r.toList == ref 0)
  check "addN caller a a a: copied" ((← addrOf r) != pa)
  let b : ByteArray := ⟨Array.replicate 16 0xff⟩
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := callABA a b
  check "addN caller a b a: value" (r.toList == addNRef 24 b ra 1)
  check "addN caller a b a: copied" ((← addrOf r) != pa)
  let a ← freshBytes 24
  let r := callBorrowed a
  check "addN caller borrowed: value" (r.toList == ref 0)
  check "addN caller borrowed: input unchanged" (a.toList == seven)
  check "addN caller borrowed: copied" ((← addrOf r) != (← addrOf a))
  let a ← freshBytes 24
  let pa ← addrOf a
  let (r, after, size) := callLater a
  check "addN caller later: value" (r.toList == ref 0)
  check "addN caller later: input unchanged" (after == seven && size == 24)
  check "addN caller later: copied" ((← addrOf r) != pa)
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := callProj (a, (← freshBytes 24))
  check "addN caller projection: value" (r.toList == ref 0)
  check "addN caller projection: copied" ((← addrOf r) != pa)
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := callMatch (a, (← freshBytes 24))
  check "addN caller match: value" (r.toList == ref 0)
  check "addN caller match: copied" ((← addrOf r) != pa)
  -- One step, so that the input is still allocated when the copy is made; three for the value.
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := loopy a 1
  check "addN caller loopy: copied" ((← addrOf r) != pa)
  let l := loopy (← freshBytes 24) 3
  let l' := (List.range 3).foldl (fun (acc : ByteArray) _ => ⟨(addNRef 24 acc acc 0).toArray⟩) ra
  check "addN caller loopy: value" (l.toList == l'.toList)
  let d ← freshBytes 24
  let pd ← addrOf d
  let r := callDistinct d b
  check "addN caller distinct: in place" ((← addrOf r) == pd)
  check "addN caller distinct: value" (r.toList == addNRef 24 b b 0)

/-- `subN` computed with `Nat`, for `r` of `8 (n + 1)` bytes: `x - y - [bin ≠ 0]` modulo `2 ^ (64 n)`
over the low `n` limbs of `x` and `y`, and the borrow out in limb `n`. -/
def subNRef (rsize : Nat) (x y : ByteArray) (bin : UInt64) : List UInt8 :=
  let n := rsize / 8 - 1
  let X := natOfBytes x (8 * n)
  let Y := natOfBytes y (8 * n) + if bin != 0 then 1 else 0
  let borrow := if X < Y then 1 else 0
  bytesOfNat ((X + 2 ^ (64 * n) - Y) % 2 ^ (64 * n) + 2 ^ (64 * n) * borrow) (8 * (n + 1))

/-- A persistent `r` of three limbs (count 0), for `subN`; its bytes differ from those of
`persistentLimbs`, so the compiler does not share the two closed terms. -/
def persistentLimbs9 : ByteArray := ⟨Array.replicate 24 9⟩

/-- `f r x y bin`, not inlined. Applied to `SubN.subN.proto`, it makes the prototype a closure, so
the image keeps the closure-ABI wrapper `subN.proto._boxed`, which the `_boxed` mutant of
`tests/inplace/mutants.sh` makes the fallback target. -/
@[noinline] def applySubN (f : ByteArray → ByteArray → ByteArray → UInt64 → ByteArray)
    (r x y : ByteArray) (bin : UInt64) : ByteArray :=
  f r x y bin

/-- The in-place routine `subN` (`AsmExternTests.SubN`): on an exclusive `r` it must update `r` in
place; on a shared or persistent `r`, or one that fails a size check, it must leave through the
fallback, the compiled prototype, which copies. The values are checked against `subNRef`. Each
case names the mutant of `tests/inplace/mutants.sh` it kills. -/
unsafe def subNChecks (check : String → Bool → IO Unit) : IO Unit := do
  -- Two limbs of all ones minus one, without a borrow; and `x - x - 1`, all ones with a borrow
  -- out into the borrow limb.
  let x : ByteArray := ⟨Array.replicate 16 0xff⟩
  let y : ByteArray := ⟨#[1] ++ Array.replicate 15 0⟩
  -- Exclusive (count 1): the same object, updated. Kills: the fallback always taken (the
  -- prototype copies, so the address differs), and the saved pointer restored to the wrong
  -- register (the result is not the array).
  let a ← freshBytes 24
  let pa ← addrOf a
  let b := SubN.subN a x y 0
  check "subN exclusive: in place" ((← addrOf b) == pa)
  check "subN exclusive: value" (b.toList == subNRef 24 x y 0)
  let a ← freshBytes 24
  let pa ← addrOf a
  let b := SubN.subN a x x 7
  check "subN exclusive, borrow in: in place" ((← addrOf b) == pa)
  check "subN exclusive, borrow in: value" (b.toList == subNRef 24 x x 7)
  -- Shared (count 2, the caller uses `s` after the call). Kills: the fast path at a count above
  -- 1 (`jl` in place of `jne`), which would change `s` under the caller.
  let s ← freshBytes 24
  let s' := SubN.subN s x y 1
  check "subN shared: value" (s'.toList == subNRef 24 x y 1)
  check "subN shared: original unchanged" (s.toList == List.replicate 24 7)
  check "subN shared: copied" ((← addrOf s') != (← addrOf s))
  -- Persistent (count 0): a closed term, built at initialization and marked persistent, in the
  -- writable heap. Kills: the fast path at a count of at most 1 (`jg` in place of `jne`), which
  -- would change it.
  let p' := SubN.subN persistentLimbs9 x y 0
  check "subN persistent: value" (p'.toList == subNRef 24 x y 0)
  check "subN persistent: original unchanged" (persistentLimbs9.toList == List.replicate 24 9)
  -- Exclusive, with `x` shorter than the limbs of `r`: the size check falls back, and the
  -- prototype reads the missing limb as 0.
  let u ← freshBytes 24
  let pu ← addrOf u
  let short : ByteArray := ⟨Array.replicate 8 0xff⟩
  let u' := SubN.subN u short y 0
  check "subN short x: value" (u'.toList == subNRef 24 short y 0)
  check "subN short x: copied" ((← addrOf u') != pu)
  -- Exclusive, with a size that is not a multiple of 8: limb 0 is the borrow in, the rest is kept.
  let v ← freshBytes 12
  let pv ← addrOf v
  let v' := SubN.subN v x y 1
  check "subN size 12: value" (v'.toList == [1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7])
  check "subN size 12: copied" ((← addrOf v') != pv)
  -- Exclusive and empty: the size check `m_size ≥ 8` falls back.
  let e ← freshBytes 0
  check "subN empty: value" ((SubN.subN e x y 1).size == 0)
  -- The prototype as a closure agrees with the reference.
  let c ← freshBytes 24
  check "subN prototype: value" ((applySubN SubN.subN.proto c x y 1).toList == subNRef 24 x y 1)

/-! The aliasing callers of `addN` above, for `subN`. -/

/-- `a` owned and dead after the call. -/
@[noinline] def subAAA (a : ByteArray) : ByteArray := SubN.subN a a a 0
/-- `a` passed as `r` and `y`. -/
@[noinline] def subABA (a b : ByteArray) : ByteArray := SubN.subN a b a 1
/-- `a` borrowed by the caller. -/
@[noinline] def subBorrowed (a : @& ByteArray) : ByteArray := SubN.subN a a a 0
/-- `a` used after the call. -/
@[noinline] def subLater (a : ByteArray) : ByteArray × List UInt8 × Nat :=
  (SubN.subN a a a 0, a.toList, a.size)
/-- `r` and `x` a projection of an owned pair. -/
@[noinline] def subProj (s : ByteArray × ByteArray) : ByteArray := SubN.subN s.1 s.1 s.2 0
/-- `r`, `x` and `y` bound by a `match` on an owned pair. -/
@[noinline] def subMatch (s : ByteArray × ByteArray) : ByteArray :=
  match s with
  | (p, _) => SubN.subN p p p 0
/-- `subN a a a 0` as the argument of a tail call, `n` times. -/
@[noinline] def subLoopy (a : ByteArray) : Nat → ByteArray
  | 0 => a
  | n + 1 => subLoopy (SubN.subN a a a 0) n
/-- `a` owned and distinct from `b`. -/
@[noinline] def subDistinct (a b : ByteArray) : ByteArray := SubN.subN a b b 0

/-- The callers above on fresh arrays: values against `subNRef`, results at a new address (the
fallback copies), inputs still in use unchanged, and the distinct caller in place. The reference
values are computed from fresh arrays too, not from a closed term that the compiler could share
with `persistentLimbs9`. Kills: the fast path at a count of 2 (the guard `cmpl $2`), by every
`copied` check. -/
unsafe def subNCallerChecks (check : String → Bool → IO Unit) : IO Unit := do
  let ra ← freshBytes 24
  let seven := ra.toList
  let ref (bin : UInt64) := subNRef 24 ra ra bin
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := subAAA a
  check "subN caller a a a: value" (r.toList == ref 0)
  check "subN caller a a a: copied" ((← addrOf r) != pa)
  let b : ByteArray := ⟨Array.replicate 16 0xff⟩
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := subABA a b
  check "subN caller a b a: value" (r.toList == subNRef 24 b ra 1)
  check "subN caller a b a: copied" ((← addrOf r) != pa)
  let a ← freshBytes 24
  let r := subBorrowed a
  check "subN caller borrowed: value" (r.toList == ref 0)
  check "subN caller borrowed: input unchanged" (a.toList == seven)
  check "subN caller borrowed: copied" ((← addrOf r) != (← addrOf a))
  let a ← freshBytes 24
  let pa ← addrOf a
  let (r, after, size) := subLater a
  check "subN caller later: value" (r.toList == ref 0)
  check "subN caller later: input unchanged" (after == seven && size == 24)
  check "subN caller later: copied" ((← addrOf r) != pa)
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := subProj (a, (← freshBytes 24))
  check "subN caller projection: value" (r.toList == ref 0)
  check "subN caller projection: copied" ((← addrOf r) != pa)
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := subMatch (a, (← freshBytes 24))
  check "subN caller match: value" (r.toList == ref 0)
  check "subN caller match: copied" ((← addrOf r) != pa)
  -- One step, so that the input is still allocated when the copy is made; three for the value.
  let a ← freshBytes 24
  let pa ← addrOf a
  let r := subLoopy a 1
  check "subN caller subLoopy: copied" ((← addrOf r) != pa)
  let l := subLoopy (← freshBytes 24) 3
  let l' := (List.range 3).foldl (fun (acc : ByteArray) _ => ⟨(subNRef 24 acc acc 0).toArray⟩) ra
  check "subN caller subLoopy: value" (l.toList == l'.toList)
  let d ← freshBytes 24
  let pd ← addrOf d
  let r := subDistinct d b
  check "subN caller distinct: in place" ((← addrOf r) == pd)
  check "subN caller distinct: value" (r.toList == subNRef 24 b b 0)


/-! The gated routines `mul1`, `addmul1` and `submul1`, which run their `mulx`, `adcx` and `adox`
rows only when the flag of their capability set is nonzero (`AsmExtern.CpuFlags`). Which path an
exclusive `r` takes follows from the flag: in place when it is 1, through the fallback (a copy)
when it is 0. The flag is expected to be what the CPU reports in `/proc/cpuinfo`, or, for the
copies of `tests/inplace/gate.sh`, what `ASM_EXTERN_FLAGS` says. -/

/-- The expected value of each flag (`bmi2`, `adx`, `bmi2_adx`): from `ASM_EXTERN_FLAGS`
(`bmi2=0,adx=1,bmi2_adx=0`, say) where it names the flag, otherwise from the CPU flags of
`/proc/cpuinfo`. -/
def expectedFlags : IO (String → Bool) := do
  let cpu ← try IO.FS.readFile "/proc/cpuinfo" catch _ => pure ""
  let line := ((cpu.splitOn "\n").find? (·.startsWith "flags")).getD ""
  let has (f : String) := (line.splitOn " ").contains f
  let env := ((← IO.getEnv "ASM_EXTERN_FLAGS").getD "").splitOn ","
  let given (f : String) : Option Bool :=
    (env.find? (·.startsWith s!"{f}=")).map (· == s!"{f}=1")
  return fun
    | "bmi2" => (given "bmi2").getD (has "bmi2")
    | "adx" => (given "adx").getD (has "adx")
    | f => (given f).getD (has "bmi2" && has "adx")

/-- The little-endian bytes of limbs: `n` limbs of `v` (mod `2 ^ (64 n)`) and the word `c`. -/
def limbsAndWord (v : Int) (n : Nat) (c : Int) : List UInt8 :=
  bytesOfNat (v % 2 ^ (64 * n)).toNat (8 * n) ++ bytesOfNat (c % 2 ^ 64).toNat 8

/-- The reference of `mul1`, `addmul1` (`add`) and `submul1` (`sub`) for `r` of `8 (n + 1)`
bytes: `x * v`, `r + x * v` or `r - x * v` over the low `n` limbs, and the carry or borrow word. -/
def mulRef (op : String) (r x : ByteArray) (v : UInt64) : List UInt8 :=
  let n := r.size / 8 - 1
  let xv : Int := natOfBytes x (8 * n) * v.toNat
  let rn : Int := natOfBytes r (8 * n)
  let d : Int := match op with | "add" => rn + xv | "sub" => rn - xv | _ => xv
  let m : Int := 2 ^ (64 * n)
  limbsAndWord d n (if op == "sub" then -(d / m) else d / m)

/-- The checks of one gated routine `f` (`name`, with the reference `op` and the flag `flag`):
on an exclusive `r` it updates `r` in place exactly when the flag is 1, and leaves through the
fallback otherwise; on a shared `r`, or an `x` too short, it leaves through the fallback. Every
value is the reference's. Kills, with `tests/inplace/gate.sh`: the gate removed or its `je` made
`jne` (the path does not follow the flag), and a gate that reads another set's flag. -/
unsafe def gatedChecks (check : String → Bool → IO Unit) (open_ : String → Bool) (name op flag : String)
    (f : ByteArray → ByteArray → UInt64 → ByteArray) : IO Unit := do
  let gate := open_ flag
  -- Three limbs of all ones times all ones: a carry word in every limb.
  let x : ByteArray := ⟨Array.replicate 24 0xff⟩
  let v : UInt64 := 0xffffffffffffffff
  for (label, rsize, xv, vv) in [("", 32, x, v), (" one limb", 16, x, 3), (" no limbs", 8, x, v)] do
    let a ← freshBytes rsize
    let pa ← addrOf a
    let want := mulRef op a xv vv
    let b := f a xv vv
    check s!"{name} exclusive{label}: value" (b.toList == want)
    check s!"{name} exclusive{label}: path follows the flag ({if gate then "in place" else "fallback"})"
      (((← addrOf b) == pa) == gate)
  -- Shared: the caller uses `s` after the call.
  let s ← freshBytes 32
  let want := mulRef op s x v
  let s' := f s x v
  check s!"{name} shared: value" (s'.toList == want)
  check s!"{name} shared: original unchanged" (s.toList == List.replicate 32 7)
  check s!"{name} shared: copied" ((← addrOf s') != (← addrOf s))
  -- `x` shorter than the limbs of `r`: the size check falls back.
  let u ← freshBytes 32
  let pu ← addrOf u
  let short : ByteArray := ⟨Array.replicate 8 0xff⟩
  let want := mulRef op u short v
  let u' := f u short v
  check s!"{name} short x: value" (u'.toList == want)
  check s!"{name} short x: copied" ((← addrOf u') != pu)

unsafe def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check {α} [BEq α] [ToString α] := @check α _ _ failures
  check "double 21" (Double.double 21) 42
  check "double 0" (Double.double 0) 0
  check "double (2^63 + 5)" (Double.double (2^63 + 5)) 10
  check "double 0xFFFFFFFFFFFFFFFF" (Double.double 0xFFFFFFFFFFFFFFFF) 0xFFFFFFFFFFFFFFFE
  check "inc 41" (Inc.inc 41) 42
  check "inc 0xFFFFFFFFFFFFFFFF" (Inc.inc 0xFFFFFFFFFFFFFFFF) 0
  check "umax 3 7" (Max.umax 3 7) 7
  check "umax 7 3" (Max.umax 7 3) 7
  check "umax 1 (2^63)" (Max.umax 1 (2^63)) (2^63)
  check "umax (2^63) 1" (Max.umax (2^63) 1) (2^63)
  check "ctz64 0" (BitScan.ctz64 0) 64
  check "ctz64 40" (BitScan.ctz64 40) 3
  check "ctz64 (2^63)" (BitScan.ctz64 (2^63)) 63
  check "ctz32 0" (BitScan.ctz32 0) 32
  check "ctz32 0x80000000" (BitScan.ctz32 0x80000000) 31
  check "msb16 0" (BitScan.msb16 0) 0
  check "msb16 1" (BitScan.msb16 1) 0
  check "msb16 0x0f0f" (BitScan.msb16 0x0f0f) 11
  check "msb16 0x8000" (BitScan.msb16 0x8000) 15
  check "isZero 0" (IsZero.isZero 0) true
  check "isZero 5" (IsZero.isZero 5) false
  check "isZero 0x80000000" (IsZero.isZero 0x80000000) false
  check "inc64 41" (Stack.inc64 41) 42
  check "inc128 0xFFFFFFFFFFFFFFFF" (Stack.inc128 0xFFFFFFFFFFFFFFFF) 0
  check "mix 7 3 5" (StackMem.mix 7 3 5) 30
  check "mix 3 7 (2^32 + 1)" (StackMem.mix 3 7 (2^32 + 1)) 18
  check "det3 1 2 3 4 5 6 7 8 10" (Frames.det3 1 2 3 4 5 6 7 8 10) (0 - 3)
  check "det3 (identity)" (Frames.det3 1 0 0 0 1 0 0 0 1) 1
  check "spill 5" (Frames.spill 5) 35
  check "orElse 0 9" (Frames.orElse 0 9) 9
  check "orElse 4 9" (Frames.orElse 4 9) 4
  check "wsum 1..8" (StackMem.wsum 1 2 3 4 5 6 7 8) 204
  check "wsum stack args" (StackMem.wsum 0 0 0 0 0 0 1 (2^61)) 7
  check "xspill 1 2 (2^32 + 3)" (StackMem.xspill 1 2 (2^32 + 3)) 6
  check "constOps 0" (AluMem.constOps 0) 0x80000010
  check "constOps 0xffffffff" (AluMem.constOps 0xffffffff) 0x8f0f0f1d
  check "carryOps 7" (AluMem.carryOps 7) 9
  check "carryOps 0xfffffffffffffffd" (AluMem.carryOps 0xfffffffffffffffd) 0xffffffffffffffff
  check "stackOps 3 1 .. 2 10" (AluMem.stackOps 3 1 0 0 0 0 2 10) 16
  check "stackOps 3 5 .. 2 6" (AluMem.stackOps 3 5 0 0 0 0 2 6) 25
  check "sizeOps [1, 2, 3]" (AluMem.sizeOps ⟨#[1, 2, 3]⟩) 9
  check "sizeOps [1, 2]" (AluMem.sizeOps ⟨#[1, 2]⟩) 4
  check "sizeOps empty" (AluMem.sizeOps .empty) 0
  -- An ELF64 x86-64 header, the same with another class or machine, and one byte short.
  let elf : ByteArray := ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 62, 0]⟩
  check "isElf64 header" (IsElf64.isElf64 elf) true
  check "isElf64 ELFCLASS32" (IsElf64.isElf64 (elf.set! 4 1)) false
  check "isElf64 EM_AARCH64" (IsElf64.isElf64 (elf.set! 18 183)) false
  check "isElf64 19 bytes" (IsElf64.isElf64 (elf.extract 0 19)) false
  check "isElf64 this executable" (IsElf64.isElf64 (← IO.FS.readBinFile (← IO.appPath))) true
  check "succ 41" (Command.succ 41) 42
  check "succ 0xFFFFFFFFFFFFFFFF" (Command.succ 0xFFFFFFFFFFFFFFFF) 0
  check "ident 0x8000000000000001" (Command.ident 0x8000000000000001) 0x8000000000000001
  check "first 7" (Command.first 7 (ByteArray.mk #[1, 2])) 7
  check "stackMix" (Signatures.stackMix 1 2 3 4 5 6 0 0 0 0 0 0 0 0 1.5 (2^64 - 1) 255) 254
  inPlaceChecks fun name ok => check name ok true
  addNChecks fun name ok => check name ok true
  addNCallerChecks fun name ok => check name ok true
  subNChecks fun name ok => check name ok true
  subNCallerChecks fun name ok => check name ok true
  let flags ← expectedFlags
  gatedChecks (fun name ok => check name ok true) flags "mul1" "mul" "bmi2" Mul1.mul1
  gatedChecks (fun name ok => check name ok true) flags "addmul1" "add" "bmi2_adx" AddMul1.addmul1
  gatedChecks (fun name ok => check name ok true) flags "submul1" "sub" "bmi2_adx" SubMul1.submul1
  let objFailures ← AsmExternTests.ObjCheck.run
  failures.modify (· + objFailures)
  check "ident 0x8000000000000001" (Subset.ident 0x8000000000000001) 0x8000000000000001
  check "clangIdent 7" (Subset.clangIdent 7) 7
  check "cppIdent 0x0123456789ABCDEF" (Subset.cppIdent 0x0123456789ABCDEF) 0x0123456789ABCDEF
  check "computedIdent 0xFFFFFFFFFFFFFFFF" (Subset.computedIdent 0xFFFFFFFFFFFFFFFF)
    0xFFFFFFFFFFFFFFFF
  check "clangFile 0x8000000000000000" (Include.clangFile 0x8000000000000000) 0x8000000000000000
  -- `USize` with bit 63 set, in an argument and in the result.
  check "usizeXor 0x8000000000000005 3" (USizeRoutines.usizeXor 0x8000000000000005 3)
    0x8000000000000006
  check "usizeXor 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF"
    (USizeRoutines.usizeXor 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF) 0x8000000000000000
  check "usizeXor 0x0123456789ABCDEF 0" (USizeRoutines.usizeXor 0x0123456789ABCDEF 0)
    0x0123456789ABCDEF
  check "usizeToUInt64 0x8000000000000001" (USizeRoutines.usizeToUInt64 0x8000000000000001)
    0x8000000000000001
  check "usizeZero 0x8000000000000000" (USizeRoutines.usizeZero 0x8000000000000000) 0
  -- Under `numBits = 64`: a carry out of bit 31 is kept, and one out of bit 63 wraps.
  check "usizeAdd 0xFFFFFFFF 1" (USizeRoutines.usizeAdd 0xFFFFFFFF 1) 0x100000000
  check "usizeAdd 0xFFFFFFFFFFFFFFFF 2" (USizeRoutines.usizeAdd 0xFFFFFFFFFFFFFFFF 2) 1
  check "usizeMul 0x10000 0x10000" (USizeRoutines.usizeMul 0x10000 0x10000) 0x100000000
  check "usizeMul 0x8000000000000001 3" (USizeRoutines.usizeMul 0x8000000000000001 3)
    0x8000000000000003
  -- Type arguments are erased: nothing is passed for them.
  check "tagged Nat 41" (TypeArgs.tagged Nat 41) 42
  check "addAt 40 String 2" (TypeArgs.addAt 40 String 2) 42
  check "addAt 0xFFFFFFFFFFFFFFFF Unit 2" (TypeArgs.addAt 0xFFFFFFFFFFFFFFFF Unit 2) 1
  check "bump Bool ⟨41⟩" (TypeArgs.bump Bool ⟨41⟩).val 42
  check "taggedF (List Nat) 0xFFFFFFFFFFFFFFFF" (TypeArgs.taggedF (List Nat) 0xFFFFFFFFFFFFFFFF) 0
  -- The `Float32` routines, against their prototypes, by `toBits`. Compiled
  -- `Float32.ofBits` canonicalizes NaNs, so raw NaN patterns are tested from C
  -- (`tests/floats/rawnan.c`); here a NaN is Lean's NaN.
  let pats : List UInt32 := [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x40490fdb,
    0xc0490fdb, 0x00000001, 0x80000001, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
    0x3f7fffff, 0x3f800001]
  for a in pats do
    let x := Float32.ofBits a
    check s!"fabs 0x{String.ofList (Nat.toDigits 16 a.toNat)}" (Float.fabs x).toBits (Float32.abs x).toBits
    check s!"fminOne 0x{String.ofList (Nat.toDigits 16 a.toNat)}" (Float.fminOne x).toBits
      (Float32.minimum x (Float32.ofBits 0x3f800000)).toBits
    for b in pats do
      let y := Float32.ofBits b
      check s!"fmin 0x{String.ofList (Nat.toDigits 16 a.toNat)} 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        (Float.fmin x y).toBits (Float32.minimum x y).toBits
  -- Indexed loads from read-only data: every index, and indices with
  -- high bits set, which the mask drops.
  let idx : List UInt32 := [0, 1, 2, 3, 4, 7, 0x80000002, 0xFFFFFFFF]
  for i in idx do
    check s!"pick {i}" (FloatTable.pick i).toBits
      (FloatTable.Pick.table[(i &&& 3).toNat]!)
    check s!"nib {i}" (FloatTable.nib i) ([10, 20, 30, 40][(i &&& 3).toNat]! : UInt32)
  check "one 5" (FloatTable.one 5).toBits 0x3f800000
  -- Aligned 16-byte constant loads (`movaps`, `movapd`, `movdqa`, `pcmpeqb`), which fault if
  -- the constants are not 16-byte aligned in the image.
  for x in [0, 1, 0x0123456789abcdef, 0xffffffffffffffff] do
    check s!"xorK {x}" (Aligned.xorK x) (x ^^^ 0x0123456789abcdef)
    check s!"addK {x}" (Aligned.addK x) (x + 7)
    check s!"subK {x}" (Aligned.subK x) (100 - x)
  for (x, m) in [(0, 0), (0x0807060504030201, 0xff), (0x0201, 0x3), (0x0800000000000001, 0x81),
      (0xffffffffffffffff, 0)] do
    check s!"eqK {x}" (Aligned.eqK x) m
  for b in [0, 1, 2, 3, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF] do
    let want : UInt64 := if b &&& 1 != 0 then 0x3ff8000000000000 else 0x3fd0000000000000
    check s!"pickGcc {b}" (ConstPool.pickGcc b).toBits want
    check s!"pickClang {b}" (ConstPool.pickClang b).toBits want
  check "fabs (-0.5)" (Float.fabs (-0.5)).toBits 0x3f000000
  check "fmin 2 (-3)" (Float.fmin 2 (-3)).toBits (-3 : Float32).toBits
  check "fmin nan 1" (Float.fmin (0 / 0) 1).toBits 0x7fc00000
  -- `Float`, by `toBits`, as for `Float32`.
  let pats64 : List UInt64 := [0x0000000000000000, 0x8000000000000000, 0x3ff0000000000000,
    0xbff0000000000000, 0x400921fb54442d18, 0xc00921fb54442d18, 0x0000000000000001,
    0x8000000000000001, 0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000,
    0x7ff8000000000000]
  for a in pats64 do
    let x := Float.ofBits a
    check s!"fabs64 0x{String.ofList (Nat.toDigits 16 a.toNat)}" (Float64.fabs64 x).toBits
      (Float.abs x).toBits
  check "fabs64 (-0.5)" (Float64.fabs64 (-0.5)).toBits 0x3fe0000000000000
  check "fabs64 nan" (Float64.fabs64 (0 / 0)).toBits 0x7ff8000000000000
  -- `fabs`, `fneg` and `copysign` (`AsmExternTests.SignBits`), against their prototypes.
  for a in pats64 do
    let x := Float.ofBits a
    check s!"SignBits.fabs 0x{String.ofList (Nat.toDigits 16 a.toNat)}" (SignBits.fabs x).toBits
      (Float.abs x).toBits
    check s!"SignBits.fneg 0x{String.ofList (Nat.toDigits 16 a.toNat)}" (SignBits.fneg x).toBits
      (-x).toBits
    for b in pats64 do
      let y := Float.ofBits b
      check s!"SignBits.copysign 0x{String.ofList (Nat.toDigits 16 a.toNat)} 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        (SignBits.copysign x y).toBits (SignBits.Copysign.copysign.prototype x y).toBits
  check "SignBits.fneg 0" (SignBits.fneg 0).toBits 0x8000000000000000
  check "SignBits.copysign 3 (-0)" (SignBits.copysign 3 (-0)).toBits (-3 : Float).toBits
  check "SignBits.copysign (-3) nan" (SignBits.copysign (-3) (0 / 0)).toBits (3 : Float).toBits
  -- `fadd` and `fmul64` (`AsmExternTests.FloatCanon`), against Lean's `+` and `*`.
  for a in pats do
    for b in pats do
      let x := Float32.ofBits a
      let y := Float32.ofBits b
      check s!"fadd 0x{String.ofList (Nat.toDigits 16 a.toNat)} 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        (FloatCanon.fadd x y).toBits (x + y).toBits
  for a in pats64 do
    for b in pats64 do
      let x := Float.ofBits a
      let y := Float.ofBits b
      check s!"fmul64 0x{String.ofList (Nat.toDigits 16 a.toNat)} 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        (FloatCanon.fmul64 x y).toBits (x * y).toBits
  -- The routines of `Signatures`, called from compiled Lean code:
  -- an enumeration is passed and returned as its constructor index, a structure as its field, a
  -- signed type as its bits, `Char` as its scalar value, and a `Prop` argument not at all.
  for c in [Signatures.Color.red, .green, .blue] do
    check s!"next {c.ctorIdx}" (Signatures.next c).ctorIdx (Signatures.next.prototype c).ctorIdx
  for o in [Ordering.lt, .eq, .gt] do
    check s!"swap {o.ctorIdx}" (Signatures.swap o).ctorIdx o.swap.ctorIdx
  check "low32 0xFFFFFFFF" (Signatures.low32 0xFFFFFFFF (by decide)) 0xFFFFFFFF
  check "low32 7" (Signatures.low32 7 (by decide)) 7
  check "subLow32 0x80000000" (Signatures.subLow32 ⟨0x80000000, by decide⟩) 0x80000000
  check "addM" (Signatures.addM ⟨0xFFFFFFFFFFFFFFFF⟩ ⟨3⟩).val 2
  check "clamp 7" (Signatures.clamp 7).val 7
  check "clamp 255" (Signatures.clamp 255).val 255
  check "clamp 256" (Signatures.clamp 256).val 255
  check "clamp 2^63" (Signatures.clamp 0x8000000000000000).val 255
  check "neg8 (-128)" (Signatures.neg8 (-128)) (-128)
  check "neg8 5" (Signatures.neg8 5) (-5)
  check "neg8 (-1)" (Signatures.neg8 (-1)) 1
  check "add16 32767 1" (Signatures.add16 32767 1) (-32768)
  check "add16 (-3) (-4)" (Signatures.add16 (-3) (-4)) (-7)
  check "sub32 (-2147483648) 1" (Signatures.sub32 (-2147483648) 1) 2147483647
  check "sub32 5 7" (Signatures.sub32 5 7) (-2)
  check "sar1 (-7)" (Signatures.sar1 (-7)) (-4)
  check "sar1 (-9223372036854775808)" (Signatures.sar1 (-9223372036854775808))
    (-4611686018427387904)
  check "sar1 7" (Signatures.sar1 7) 3
  check "isizeToInt64 (-1)" (Signatures.isizeToInt64 (-1)) (-1)
  check "isizeToInt64 5" (Signatures.isizeToInt64 5) 5
  check "charVal 'A'" (Signatures.charVal 'A') 65
  check "charVal 'é'" (Signatures.charVal 'é') 0xE9
  check "charVal max" (Signatures.charVal (Char.ofNat 0x10FFFF)) 0x10FFFF
  -- Borrowed `ByteArray`s: small and large ones, and an aliased pair (the same
  -- object passed twice).
  let small : ByteArray := ⟨#[1, 2, 3]⟩
  let large : ByteArray := ⟨Array.replicate 100000 7⟩
  check "sizeSum small large" (Objects.sizeSum small large) 100003
  check "sizeSum small small" (Objects.sizeSum small small) 6
  check "sizeSum large large" (Objects.sizeSum large large) 200000
  check "sizeSum empty empty" (Objects.sizeSum .empty .empty) 0
  check "byteAt small 0" (Objects.byteAt small 0) 1
  check "byteAt small 2" (Objects.byteAt small 2) 3
  check "byteAt small 3" (Objects.byteAt small 3) 0
  check "byteAt small max" (Objects.byteAt small 0xFFFFFFFFFFFFFFFF) 0
  check "byteAt large 99999" (Objects.byteAt large 99999) 7
  check "byteAt empty 0" (Objects.byteAt .empty 0) 0
  -- Borrowed `FloatArray`s: fixed values, every length up to 600 (random bit patterns; objects on
  -- both sides of the small-object limit, 4096 bytes, at 509 elements), large arrays, NaNs
  -- computed at run time, and arrays in a compacted region.
  check "xorBits #[]" (Objects.xorBits ⟨#[]⟩) 0
  check "xorBits #[1.0]" (Objects.xorBits ⟨#[1.0]⟩) 0x3FF0000000000000
  check "xorBits #[1.0, -2.0]" (Objects.xorBits ⟨#[1.0, -2.0]⟩) 0xFFF0000000000000
  check "xorBits #[1.0, 1.0]" (Objects.xorBits ⟨#[1.0, 1.0]⟩) 0
  check "xorBits #[inf]" (Objects.xorBits ⟨#[1.0 / 0.0]⟩) 0x7FF0000000000000
  let lengths := List.range 601 ++ [65536, 1000000]
  let mismatches := lengths.filter fun n =>
    let a := randomFloats n (n.toUInt64 + 1)
    Objects.xorBits a != Objects.xorBits.prototype a
  check s!"xorBits agrees with the prototype on {lengths.length} arrays" mismatches.length 0
  -- A NaN computed at run time: x86's default NaN, `0xfff8000000000000`, which the routine must
  -- treat as Lean's one NaN, `0x7ff8000000000000` (`Float.toBits`, here and in the model). The
  -- zero goes through a reference so that the compiler does not fold the division.
  let zero ← IO.mkRef (0.0 : Float)
  let z ← zero.get
  let nans : FloatArray := ⟨#[z / z, z / z, -(z / z), 1.0]⟩
  check "xorBits of computed NaNs" (Objects.xorBits nans) (Objects.xorBits.prototype nans)
  check "xorBits #[0/0]" (Objects.xorBits ⟨#[z / z]⟩) 0x7ff8000000000000
  -- (The arrays in a compacted region are checked with the strings below.)
  -- Borrowed arrays of scalars: fixed values (literals, which the compiler may build as
  -- persistent objects), every length up to 600 from random words, large arrays, an array whose
  -- elements are all one box (`replicate`), boxes of values computed at run time, NaNs with
  -- random payloads and computed NaNs, and arrays in a compacted region (below).
  check "sumU8 #[]" (Arrays.sumU8 #[]) 0
  check "sumU8 #[1, 2, 255]" (Arrays.sumU8 #[1, 2, 255]) 258
  check "sumU32 #[0xFFFFFFFF, 1]" (Arrays.sumU32 #[0xFFFFFFFF, 1]) 0x100000000
  check "sumU64 #[2^63, 2^63, 5]" (Arrays.sumU64 #[0x8000000000000000, 0x8000000000000000, 5]) 5
  check "sumU64 #[0xFFFFFFFFFFFFFFFF]" (Arrays.sumU64 #[0xFFFFFFFFFFFFFFFF]) 0xFFFFFFFFFFFFFFFF
  check "xorF #[]" (Arrays.xorF #[]) 0
  check "xorF #[1.0, -2.0]" (Arrays.xorF #[1.0, -2.0]) 0xFFF0000000000000
  let lengths := List.range 601 ++ [65536, 1000000]
  let bad := lengths.filter fun n => !arraysOk (randomWords n (n.toUInt64 + 31))
  check s!"array routines agree with the prototypes on {lengths.length} arrays" bad.length 0
  let one ← IO.mkRef (0x8000000000000001 : UInt64)
  let w ← one.get
  check "sumU64 of one shared box" (Arrays.sumU64 (Array.replicate 1001 (w + 2)))
    (0x8000000000000003 * 1001)
  check "sumU32 of shared scalars" (Arrays.sumU32 (Array.replicate 1001 (w.toUInt32 + 2))) 3003
  let fnans : Array Float := #[z / z, -(z / z), Float.ofBits 0x7ff0000000000001,
    Float.ofBits 0xfff0000deadbeef1, 1.0]
  check "xorF of NaNs" (Arrays.xorF fnans) (Arrays.xorF.prototype fnans)
  check "xorF #[0/0]" (Arrays.xorF #[z / z]) 0x7ff8000000000000
  -- Borrowed `String`s: literals (whose `m_length` the compiler computes), strings built by
  -- `push`, `++`, `intercalate`, `map`, `replace`, `fromUTF8?` and `ofList`, objects on both
  -- sides of the small-object limit, and strings in a compacted region.
  let literals := ["", "a", "é", "€", "𝔸", "L∃∀N", "a\x00b", "\x00", "日本語のテキスト",
    "\uE000\u07FF\u0800\uFFFF𐀀"]
  for s in literals do
    check s!"String routines on the literal {repr s}" (stringOk s) true
  check "byteSize \"L∃∀N\"" (Objects.byteSize "L∃∀N") 8
  check "length64 \"L∃∀N\"" (Objects.length64 "L∃∀N") 4
  check "leadBytes \"L∃∀N\"" (Objects.leadBytes "L∃∀N") 4
  let lengths := List.range 300 ++ [1000, 1020, 1030, 4000, 4100, 100000]
  let built := lengths.map fun n => randomString n (n.toUInt64 + 3)
  let derived := built.flatMap fun s =>
    [s ++ s, " ".intercalate [s, "x", s], s.map Char.toUpper, s.replace "a" "日本",
      (String.fromUTF8? s.toUTF8).getD "?", String.ofList s.toList.reverse]
  let bad := (built ++ derived).filter (!stringOk ·)
  check s!"String routines on {built.length + derived.length} built strings" bad.length 0
  -- A compacted region with `FloatArray`s, `String`s and arrays of scalars.
  let floatOriginals := #[⟨#[]⟩, randomFloats 1 11, randomFloats 100 12, randomFloats 509 13,
    randomFloats 510 14, randomFloats 100000 15]
  let stringOriginals := (literals ++ built.take 40 ++ [randomString 100000 9]).toArray
  let wordOriginals := #[#[], randomWords 1 21, randomWords 100 22, randomWords 1000 23,
    Array.replicate 50 0x8000000000000001]
  let u8Originals := wordOriginals.map (·.map (·.toUInt8))
  let u32Originals := wordOriginals.map (·.map (·.toUInt32))
  let flOriginals := wordOriginals.map (·.map Float.ofBits)
  let (h, path) ← IO.FS.createTempFile
  h.truncate
  let (gs, mapped) ← compacted path #[floatOriginals.map unsafeCast,
    stringOriginals.map unsafeCast, u8Originals.map unsafeCast, u32Originals.map unsafeCast,
    wordOriginals.map unsafeCast, flOriginals.map unsafeCast]
  let #[cfs, css, cu8, cu32, cu64, cfl] := gs | throw (IO.userError "compacted: groups")
  let cfs : Array FloatArray := cfs.map unsafeCast
  let css : Array String := css.map unsafeCast
  let cu8 : Array (Array UInt8) := cu8.map unsafeCast
  let cu32 : Array (Array UInt32) := cu32.map unsafeCast
  let cu64 : Array (Array UInt64) := cu64.map unsafeCast
  let cfl : Array (Array Float) := cfl.map unsafeCast
  IO.FS.removeFile path
  IO.println s!"compacted region: \
    {if mapped then "a read-only mapping of the file" else "read into memory"}"
  check "compacted arrays" cfs.size floatOriginals.size
  for (c, o) in cfs.zip floatOriginals do
    check s!"xorBits of a compacted {o.size}-element array"
      (Objects.xorBits c == Objects.xorBits.prototype o &&
        c.data.map Float.toBits == o.data.map Float.toBits) true
  check "compacted strings" css.size stringOriginals.size
  check "String routines on the compacted strings"
    ((css.zip stringOriginals).all fun (c, o) => stringOk c && c == o) true
  check "compacted arrays of scalars" [cu8.size, cu32.size, cu64.size, cfl.size]
    (List.replicate 4 wordOriginals.size)
  for i in [0:wordOriginals.size] do
    let n := wordOriginals[i]!.size
    check s!"sumU8 of a compacted {n}-element array"
      (Arrays.sumU8 cu8[i]! == Arrays.sumU8.prototype u8Originals[i]! && cu8[i]! == u8Originals[i]!)
      true
    check s!"sumU32 of a compacted {n}-element array"
      (Arrays.sumU32 cu32[i]! == Arrays.sumU32.prototype u32Originals[i]! &&
        cu32[i]! == u32Originals[i]!) true
    check s!"sumU64 of a compacted {n}-element array"
      (Arrays.sumU64 cu64[i]! == Arrays.sumU64.prototype wordOriginals[i]! &&
        cu64[i]! == wordOriginals[i]!) true
    check s!"xorF of a compacted {n}-element array"
      (Arrays.xorF cfl[i]! == Arrays.xorF.prototype flOriginals[i]! &&
        cfl[i]!.map Float.toBits == flOriginals[i]!.map Float.toBits) true
  let n ← failures.get
  if n == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{n} check(s) failed"
    return 1
