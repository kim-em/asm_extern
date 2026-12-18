/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern.Spec
import Lean.Elab.Deriving.Meta.ToExpr
import Std.Data.HashSet

/-!
# The difftest's runtime

`asm_extern_difftest_main` (`AsmExternDifftest.Generate`) describes every `@[asm_extern]` routine
of the environment as a `Routine`: its symbol's address, its passed parameters, its result, and a
compiled reference `ref`, which decodes the arguments, applies the routine's prototype to them, and
encodes the result with the canonical `SysVScalar` or `SysVSSE` instance. `run` draws inputs for
each routine, mostly edge cases, computes the reference on all of them under the probe, then calls
the routine on each through the trampoline (`trampoline.c`) and compares:

* an integer result in its low bits, and a `Float32` or `Float` result bit for bit, where a NaN
  that the prototype returns stands for the canonical NaN (`0x7fc00000`, `0x7ff8000000000000`);
* the callee-saved registers, `rsp`, the direction flag, and the MXCSR and x87 control state,
  which the routine must leave as it found them.

A `Float32` or `Float` argument is passed to the routine with the bits drawn, NaN payloads
included, and to the prototype as the value they denote, with NaNs canonical; `FloatArray` and
`Array Float` arguments likewise get two copies. An input on which an erased hypothesis, or the
invariant of a structure argument, does not hold is skipped.
-/

namespace AsmExtern.Difftest

/-- A borrowed object argument. -/
inductive Obj where
  | byteArray (a : ByteArray)
  | floatArray (a : FloatArray)
  | string (s : String)
  | arrayUInt8 (a : Array UInt8)
  | arrayUInt32 (a : Array UInt32)
  | arrayUInt64 (a : Array UInt64)
  | arrayFloat (a : Array Float)
  deriving Inhabited

/-- One argument: the value of a scalar (zero-extended to 64 bits; a float's bits), or an object,
as the routine gets it and as the prototype gets it, with a description for messages. -/
inductive Arg where
  | bits (v : UInt64)
  | obj (routine prototype : Obj) (desc : String)
  deriving Inhabited

/-- The object types. -/
inductive ObjType where
  | byteArray | floatArray | string | arrayUInt8 | arrayUInt32 | arrayUInt64 | arrayFloat
  deriving Inhabited, BEq, Lean.ToExpr

/-- Where the inputs of a parameter are drawn from: integers of a width, `Bool`, `Char` scalar
values, constructor indices, float bit patterns, or objects. -/
inductive Domain where
  | bits (w : Nat)
  | bool
  | char
  | enum (n : Nat)
  | float32
  | float
  | obj (t : ObjType)
  deriving Inhabited, Lean.ToExpr

/-- A passed parameter: its name and type, for messages; its domain; whether it is passed in an
SSE register; and the width of its value, above which the register holds garbage. -/
structure Param where
  name : String
  type : String
  domain : Domain
  sse : Bool
  width : Nat
  deriving Inhabited, Lean.ToExpr

/-- The result: in the low `w` bits of `rax`, or in the low 32 or 64 bits of `xmm0`. -/
inductive Result where
  | int (w : Nat)
  | float32
  | float
  deriving Inhabited, Lean.ToExpr

/-- A routine, as `asm_extern_difftest_main` generates it. `ref` is `none` on an input that does
not satisfy the prototype's hypotheses. -/
structure Routine where
  decl : String
  symbol : String
  prototype : String
  address : USize
  params : Array Param
  result : Result
  ref : Array Arg → Option UInt64

/-! ## Floats -/

def isNaN32 (b : UInt32) : Bool := b &&& 0x7fffffff > 0x7f800000
def isNaN64 (b : UInt64) : Bool := b &&& 0x7fffffffffffffff > 0x7ff0000000000000

/-- The bits with a NaN replaced by the canonical one. -/
def canon32 (b : UInt32) : UInt32 := if isNaN32 b then 0x7fc00000 else b
def canon64 (b : UInt64) : UInt64 := if isNaN64 b then 0x7ff8000000000000 else b

/-! ## Decoding arguments, for the prototype -/

namespace Arg

def bits? : Arg → Option UInt64
  | .bits v => some v
  | .obj .. => none

def uint8? (a : Arg) : Option UInt8 := a.bits?.map (·.toUInt8)
def uint16? (a : Arg) : Option UInt16 := a.bits?.map (·.toUInt16)
def uint32? (a : Arg) : Option UInt32 := a.bits?.map (·.toUInt32)
def uint64? (a : Arg) : Option UInt64 := a.bits?
def usize? (a : Arg) : Option USize := a.bits?.map (·.toUSize)
def int8? (a : Arg) : Option Int8 := a.bits?.map (·.toUInt8.toInt8)
def int16? (a : Arg) : Option Int16 := a.bits?.map (·.toUInt16.toInt16)
def int32? (a : Arg) : Option Int32 := a.bits?.map (·.toUInt32.toInt32)
def int64? (a : Arg) : Option Int64 := a.bits?.map (·.toInt64)
def isize? (a : Arg) : Option ISize := a.bits?.map (·.toUSize.toISize)

def bool? (a : Arg) : Option Bool := do
  let v ← a.bits?
  if v == 0 then some false else if v == 1 then some true else none

def char? (a : Arg) : Option Char := do
  let v ← a.bits?
  if v.toNat.IsValidChar then some (Char.ofNat v.toNat) else none

/-- A float argument as the prototype gets it: the value the bits denote, a NaN as the canonical
one. -/
def float32? (a : Arg) : Option Float32 := a.bits?.map (Float32.ofBits ∘ canon32 ∘ (·.toUInt32))
def float? (a : Arg) : Option Float := a.bits?.map (Float.ofBits ∘ canon64)

/-- The constructor of an enumeration with the index the argument holds. -/
def pick {α : Type} (cs : Array α) (a : Arg) : Option α := do
  cs[(← a.bits?).toNat]?

def byteArray? : Arg → Option ByteArray
  | .obj _ (.byteArray b) _ => some b
  | _ => none
def floatArray? : Arg → Option FloatArray
  | .obj _ (.floatArray b) _ => some b
  | _ => none
def string? : Arg → Option String
  | .obj _ (.string s) _ => some s
  | _ => none
def arrayUInt8? : Arg → Option (Array UInt8)
  | .obj _ (.arrayUInt8 b) _ => some b
  | _ => none
def arrayUInt32? : Arg → Option (Array UInt32)
  | .obj _ (.arrayUInt32 b) _ => some b
  | _ => none
def arrayUInt64? : Arg → Option (Array UInt64)
  | .obj _ (.arrayUInt64 b) _ => some b
  | _ => none
def arrayFloat? : Arg → Option (Array Float)
  | .obj _ (.arrayFloat b) _ => some b
  | _ => none

end Arg

/-- The argument `i`. -/
def argAt (args : Array Arg) (i : Nat) : Arg := args[i]?.getD (.bits 0)

/-! ## Encoding the prototype's result -/

/-- An integer result, by the canonical instance. -/
def encScalar {α : Type} [SysVScalar α] (x : α) : UInt64 :=
  (SysVScalar.encode x).toNat.toUInt64

/-- A float result, by the canonical instance. -/
def encSSE {α : Type} [SysVSSE α] (x : α) : UInt64 :=
  (SysVSSE.encode x).toNat.toUInt64

/-! ## The trampoline and the probe (`trampoline.c`) -/

/-- Call the routine at `fn` through the trampoline. `args` holds a triple (class, width, value)
per passed argument: class 0 is an integer, 1 a float, 2 an object (the value is its index in
`objs`). Returns `#[rax, rdx, xmm0 low, xmm0 high, violations]`; `seed` seeds the garbage and the
canaries. -/
@[extern "difftest_call"]
opaque callRaw (fn : USize) (args : @& Array UInt64) (objs : @& Array Obj) (seed : UInt64) :
  BaseIO (Array UInt64)

/-- `on = 1`: write `int3` over the first byte at `fn`, so that reaching it prints `msg` and exits
with code 3. `on = 0`: restore it. -/
@[extern "difftest_probe"]
opaque probe (fn : USize) (on : UInt8) (msg : @& String) : IO Unit

/-- The address of the trampoline's self-test function `i` (`trampoline.c`), or 0. -/
@[extern "difftest_selftest_fn"]
opaque selfTestFn (i : UInt32) : USize

/-- Compute the reference on an input, at this point of the program: it is not inlined, so the
call stays between the probe's `on` and `off`. -/
@[noinline] def evalRef (f : Array Arg → Option UInt64) (c : Array Arg) : BaseIO (Option UInt64) :=
  pure (f c)

/-! ## Inputs -/

/-- SplitMix64. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

abbrev GenM := StateM UInt64

def rand : GenM UInt64 := modifyGet splitmix

/-- A number below `n` (`n > 0`). -/
def randBelow (n : Nat) : GenM Nat := return (← rand).toNat % n

def maskOf (w : Nat) : UInt64 := if w ≥ 64 then 0xffffffffffffffff else (1 <<< w.toUInt64) - 1

def dedup (vs : Array UInt64) : Array UInt64 := Id.run do
  let mut seen : Std.HashSet UInt64 := {}
  let mut out := #[]
  for v in vs do
    unless seen.contains v do
      seen := seen.insert v
      out := out.push v
  return out

/-- Integers of width `w`: all of them up to 8 bits; otherwise 0 to 16, `-1` to `-16`, every power
of two and its neighbours, a few bit patterns, and random values. -/
def intValues (w : Nat) : GenM (Array UInt64) := do
  if w ≤ 8 then return (Array.range (2 ^ w)).map (·.toUInt64)
  let m := maskOf w
  let mut vs : Array UInt64 := (Array.range 17).map (·.toUInt64)
  for i in [0:17] do vs := vs.push (m - i.toUInt64)
  for k in [0:w] do
    let p := (1 : UInt64) <<< k.toUInt64
    vs := vs ++ #[p, p - 1, p + 1, m - p]
  vs := vs ++ #[0x5555555555555555, 0xaaaaaaaaaaaaaaaa, 0x0f0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0,
    0x0123456789abcdef, 0xfedcba9876543210, 0x00000000ffffffff, 0xffffffff00000000]
  for _ in [0:48] do vs := vs.push (← rand)
  return dedup (vs.map (· &&& m))

/-- `Char` scalar values: the ends of each UTF-8 length and of the surrogate gap, and random
ones. -/
def charValues : GenM (Array UInt64) := do
  let mut vs : Array UInt64 := (Array.range 17).map (·.toUInt64)
  vs := vs ++ #[0x20, 0x41, 0x7e, 0x7f, 0x80, 0xff, 0x100, 0x7ff, 0x800, 0xfff, 0x1000, 0xd7ff,
    0xe000, 0xfffd, 0xfffe, 0xffff, 0x10000, 0x1f600, 0xfffff, 0x100000, 0x10fffe, 0x10ffff]
  for _ in [0:48] do
    let v := (← rand) % 0x110000
    if v.toNat.IsValidChar then vs := vs.push v
  return dedup vs

/-- Constructor indices: all of them, or for a large enumeration the first and last 256 and random
ones. -/
def enumValues (n : Nat) : GenM (Array UInt64) := do
  if n ≤ 1024 then return (Array.range n).map (·.toUInt64)
  let mut vs : Array UInt64 := (Array.range 256).map (·.toUInt64)
  for i in [0:256] do vs := vs.push (n - 1 - i).toUInt64
  for _ in [0:256] do vs := vs.push (← randBelow n).toUInt64
  return dedup vs

/-- `Float32` bit patterns: signalling and quiet NaNs of both signs and several payloads, zeros,
infinities, subnormals, the ends of the normal range, powers of two, a few ordinary values, and
random patterns. -/
def float32Values : GenM (Array UInt64) := do
  let mut vs : Array UInt32 := #[
    0x7f800001, 0xff800001, 0x7fa00000, 0xffa00000, 0x7fbfffff, 0xffbfffff,
    0x7fc00000, 0xffc00000, 0x7fc00001, 0xffd23456, 0x7fffffff, 0xffffffff,
    0x00000000, 0x80000000, 0x7f800000, 0xff800000, 0x00000001, 0x80000001, 0x00000002,
    0x00400000, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000, 0x00800001, 0x7f7fffff,
    0xff7fffff, 0x7f000000, 0x3f800000, 0xbf800000, 0x3f7fffff, 0x3f800001, 0x3f000000,
    0x40000000, 0x40200000, 0xc0200000, 0x34000000, 0x4b000000, 0x4b7fffff, 0x4b800000,
    0x4f000000, 0xcf000000, 0x5f000000, 0xdf000000, 0x5f800000, 0x3eaaaaab, 0x40490fdb,
    0x3dcccccd, 0x41200000, 0x42c80000, 0xc2c80000, 0x501502f9]
  for _ in [0:32] do vs := vs.push (← rand).toUInt32
  -- Random NaNs, and random values in [1, 2) and its negatives.
  for _ in [0:8] do
    let r ← rand
    vs := vs.push ((r.toUInt32 &&& 0x803fffff) ||| 0x7f800001)
    vs := vs.push ((r >>> 32).toUInt32 &&& 0x807fffff ||| 0x3f800000)
  return dedup (vs.map (·.toUInt64))

/-- `Float` bit patterns, as for `float32Values`. -/
def floatValues : GenM (Array UInt64) := do
  let mut vs : Array UInt64 := #[
    0x7ff0000000000001, 0xfff0000000000001, 0x7ff4000000000000, 0xfff4000000000000,
    0x7ff7ffffffffffff, 0x7ff8000000000000, 0xfff8000000000000, 0x7ff8000000000001,
    0xfffa123456789abc, 0x7fffffffffffffff, 0xffffffffffffffff,
    0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000, 0xfff0000000000000,
    0x0000000000000001, 0x8000000000000001, 0x0008000000000000, 0x000fffffffffffff,
    0x800fffffffffffff, 0x0010000000000000, 0x8010000000000000, 0x7fefffffffffffff,
    0xffefffffffffffff, 0x7fe0000000000000, 0x3ff0000000000000, 0xbff0000000000000,
    0x3fefffffffffffff, 0x3ff0000000000001, 0x3fe0000000000000, 0x4000000000000000,
    0x4004000000000000, 0xc004000000000000, 0x3cb0000000000000, 0x4330000000000000,
    0x433fffffffffffff, 0x4340000000000000, 0x41e0000000000000, 0xc1e0000000000000,
    0x43e0000000000000, 0xc3e0000000000000, 0x43f0000000000000, 0x3fd5555555555555,
    0x400921fb54442d18, 0x3fb999999999999a, 0x4024000000000000, 0x4059000000000000,
    0xc059000000000000, 0x4202a05f20000000, 0x36a0000000000000, 0x47efffffe0000000]
  for _ in [0:32] do vs := vs.push (← rand)
  for _ in [0:8] do
    let r ← rand
    vs := vs.push ((r &&& 0x8007ffffffffffff) ||| 0x7ff0000000000001)
    vs := vs.push ((r &&& 0x800fffffffffffff) ||| 0x3ff0000000000000)
  return dedup vs

/-- Sizes of arrays: the small ones, both sides of word and vector widths, and of the runtime's
small-object limit (4096 bytes with the header). -/
def sizes : Array Nat :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 23, 24, 25, 31, 32, 33, 47, 48, 49, 63, 64, 65,
    100, 127, 128, 129, 255, 256, 257, 1000, 1024, 4071, 4072, 4073, 4095, 4096, 4097, 10000]

/-- `n` elements drawn from `vs`. -/
def drawFrom (vs : Array UInt64) (n : Nat) : GenM (Array UInt64) := do
  let mut out := Array.mkEmpty n
  for _ in [0:n] do out := out.push vs[← randBelow vs.size]!
  return out

def byteArrays : GenM (Array Arg) := do
  let mut out := #[]
  for n in sizes do
    let mut b := ByteArray.emptyWithCapacity n
    for _ in [0:n] do b := b.push (← rand).toUInt8
    out := out.push (.obj (.byteArray b) (.byteArray b) s!"a ByteArray of {n} random bytes")
    if n ≤ 64 || n == 4096 then
      let ff := ByteArray.mk (Array.replicate n 0xff)
      out := out.push (.obj (.byteArray ff) (.byteArray ff) s!"a ByteArray of {n} bytes 0xff")
  return out

/-- An array of floats for the routine (the bits drawn) and for the prototype (NaNs canonical). -/
def floatPair (n : Nat) : GenM (Array Float × Array Float) := do
  let bits ← drawFrom (← floatValues) n
  return (bits.map Float.ofBits, bits.map (Float.ofBits ∘ canon64))

def floatSizes : Array Nat :=
  #[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 100, 255, 256, 509, 510, 511, 512, 513,
    1000]

/-- Two arrays of floats of each size. -/
def floatArrays : GenM (Array Arg) := do
  let mut out := #[]
  for n in floatSizes do
    for _ in [0:2] do
      let (r, p) ← floatPair n
      out := out.push (.obj (.floatArray ⟨r⟩) (.floatArray ⟨p⟩) s!"a FloatArray of {n} elements")
  return out

def arrayFloats : GenM (Array Arg) := do
  let mut out := #[]
  for n in floatSizes do
    for _ in [0:2] do
      let (r, p) ← floatPair n
      out := out.push (.obj (.arrayFloat r) (.arrayFloat p) s!"an Array Float of {n} elements")
  return out

/-- Arrays of integers of width `w`, of each size: one drawn from the edge cases, and one of the
largest value. -/
def arrayUInts (w : Nat) : GenM (Array Arg) := do
  let vs ← intValues w
  let mut out := #[]
  for n in floatSizes do
    for xs in #[← drawFrom vs n, Array.replicate n (maskOf w)] do
      let (o, ty) := match w with
        | 8 => (Obj.arrayUInt8 (xs.map UInt64.toUInt8), "UInt8")
        | 32 => (Obj.arrayUInt32 (xs.map UInt64.toUInt32), "UInt32")
        | _ => (Obj.arrayUInt64 xs, "UInt64")
      out := out.push (.obj o o s!"an Array {ty} of {n} elements")
  return out

/-- A string's description: the string itself if it is short, else its sizes. -/
def describe (s : String) : String :=
  if s.utf8ByteSize ≤ 40 then s!"the String {s.quote}"
  else s!"a String of {s.utf8ByteSize} bytes and {s.length} characters"

/-- Strings: fixed ones with characters of each UTF-8 length, and random ones of various lengths
over ASCII, two-, three- and four-byte characters. -/
def strings : GenM (Array Arg) := do
  let fixed := #["", "a", "ab", "abc", "abcdefg", "abcdefgh", "abcdefghi", "é", "€", "𝄞",
    "aé€𝄞", "𝄞€éa", "\x00", "\x00a\x00", String.ofList (List.replicate 4096 'x'),
    String.ofList (List.replicate 1000 '€')]
  let palette := #[0x61, 0x5a, 0x30, 0x20, 0x7f, 0xe9, 0xff, 0x7df, 0x800, 0x20ac, 0xfffd, 0xffff,
    0x10000, 0x1d11e, 0x1f600, 0x10ffff].map Char.ofNat
  let mut out := fixed.map fun s => Arg.obj (.string s) (.string s) (describe s)
  for n in #[1, 2, 3, 5, 8, 13, 16, 17, 31, 32, 33, 64, 100, 300, 1000] do
    let mut s := ""
    for _ in [0:n] do s := s.push palette[← randBelow palette.size]!
    out := out.push (.obj (.string s) (.string s) (describe s))
    let mut t := ""
    for _ in [0:n] do t := t.push (Char.ofNat ((← randBelow 95) + 32))
    out := out.push (.obj (.string t) (.string t) (describe t))
  return out

def domainArgs : Domain → GenM (Array Arg)
  | .bits w => return (← intValues w).map .bits
  | .bool => return #[.bits 0, .bits 1]
  | .char => return (← charValues).map .bits
  | .enum n => return (← enumValues n).map .bits
  | .float32 => return (← float32Values).map .bits
  | .float => return (← floatValues).map .bits
  | .obj .byteArray => byteArrays
  | .obj .floatArray => floatArrays
  | .obj .string => strings
  | .obj .arrayUInt8 => arrayUInts 8
  | .obj .arrayUInt32 => arrayUInts 32
  | .obj .arrayUInt64 => arrayUInts 64
  | .obj .arrayFloat => arrayFloats

/-- A fresh random value of an unbounded domain (integers wider than 8 bits, `Char`, floats, large
enumerations), to fill up the inputs. -/
def fresh : Domain → Option (GenM Arg)
  | .bits w => if w ≤ 8 then none else some do
    -- A random value of `w` bits, or of a random smaller width.
    let r ← rand
    let k : Nat ← if r >>> 63 == 0 then pure w else pure ((← randBelow w) + 1)
    return .bits (r &&& maskOf k)
  | .char => some do
    let v := (← rand) % 0x110000
    return .bits (if v.toNat.IsValidChar then v else v &&& 0xd7ff)
  | .enum n => if n ≤ 1024 then none else some (return .bits (← randBelow n).toUInt64)
  | .float32 => some do
    let r ← rand
    -- A random pattern, or a value of magnitude in [0.5, 4).
    return .bits (if r >>> 63 == 0 then r &&& 0xffffffff else r &&& 0x80ffffff ||| 0x3f000000)
  | .float => some do
    let r ← rand
    return .bits (if r &&& 1 == 0 then r else r &&& 0x801fffffffffffff ||| 0x3fe0000000000000)
  | _ => none

/-- The inputs, from the values `lists` of the domains `ds`: every combination if there are at
most `limit`, filled up to `limit` with fresh values if a domain is unbounded; otherwise each value
of each parameter once, with the others drawn at random, then random combinations up to
`limit`. -/
def combine (ds : Array Domain) (lists : Array (Array Arg)) (limit : Nat) :
    GenM (Array (Array Arg)) := do
  let total := lists.foldl (· * ·.size) 1
  let draw : GenM (Array Arg) := lists.mapM fun vs => return vs[← randBelow vs.size]!
  if total ≤ limit then
    let mut out := lists.foldl (init := #[#[]]) fun acc vs => acc.flatMap fun c => vs.map c.push
    if ds.any (fresh · |>.isSome) then
      while out.size < limit do
        let mut c := #[]
        for h : i in [0:ds.size] do
          match fresh ds[i] with
          | some g => c := c.push (← g)
          | none => c := c.push (lists[i]!)[← randBelow lists[i]!.size]!
        out := out.push c
    return out
  let mut out := #[]
  for h : i in [0:lists.size] do
    for v in lists[i] do
      out := out.push ((← draw).set! i v)
  while out.size < limit do
    out := out.push (← draw)
  return out

/-! ## Running -/

def hex (v : UInt64) (digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v.toNat)
  "0x" ++ String.ofList (List.replicate (digits - s.length) '0') ++ s

def showArg (p : Param) : Arg → String
  | .obj _ _ d => s!"{p.name} = {d}"
  | .bits v => match p.domain with
    | .float32 => s!"{p.name} = {hex v 8}"
    | .float => s!"{p.name} = {hex v 16}"
    | _ => s!"{p.name} = {v}"

def showResult : Result → UInt64 → String
  | .int _, v => toString v
  | .float32, v => hex v 8
  | .float, v => hex v 16

def violationNames : Array String :=
  #["changed rbx", "changed rbp", "changed r12", "changed r13", "changed r14", "changed r15",
    "did not restore rsp", "left the direction flag set", "changed the MXCSR control bits",
    "changed the x87 control word", "changed the x87 stack top",
    "has more stack arguments than the trampoline passes"]

/-- What the routine must return for the prototype's encoded result `e`, and the part of the
registers that holds the routine's: the low bits of `rax`, or of `xmm0`. -/
def compareParts (r : Result) (e : UInt64) (out : Array UInt64) : UInt64 × UInt64 :=
  match r with
  | .int w => (e &&& maskOf w, out[0]! &&& maskOf w)
  | .float32 => ((canon32 e.toUInt32).toUInt64, out[2]! &&& 0xffffffff)
  | .float => (canon64 e, out[2]!)

/-- The (class, width, value) triples and the objects of one input, for `callRaw`. -/
def pack (ps : Array Param) (c : Array Arg) : Array UInt64 × Array Obj := Id.run do
  let mut words := #[]
  let mut objs := #[]
  for h : i in [0:ps.size] do
    let p := ps[i]
    match argAt c i with
    | .bits v => words := words ++ #[if p.sse then 1 else 0, p.width.toUInt64, v]
    | .obj o _ _ =>
      words := words ++ #[2, 64, objs.size.toUInt64]
      objs := objs.push o
  return (words, objs)

/-- The outcome of one routine. -/
structure Outcome where
  calls : Nat := 0
  skipped : Nat := 0
  failures : Array String := #[]

/-- Test one routine on `limit` inputs drawn from `seed`. -/
def runRoutine (r : Routine) (limit : Nat) (seed : UInt64) : IO Outcome := do
  if r.address == 0 then
    return { failures := #[s!"the address of `{r.symbol}` is 0"] }
  let ds := r.params.map (·.domain)
  let (cases, s) := (do combine ds (← ds.mapM domainArgs) limit : GenM _).run seed
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  -- The prototype, with `int3` over the routine's first byte: its compiled code must not reach it.
  probe r.address 1 s!"asm_extern_difftest: FAIL: {r.decl}: the compiled prototype \
    `{r.prototype}` reached the routine's code (`{r.symbol}`): a compiler substitution routes it to \
    the assembly, so the difftest would compare the routine with itself"
  let mut expected := Array.mkEmpty cases.size
  for c in cases do
    expected := expected.push (← evalRef r.ref c)
  probe r.address 0 ""
  let mut o : Outcome := {}
  let mut rng := s
  for h : i in [0:cases.size] do
    let c := cases[i]
    let some e := expected[i]! | o := { o with skipped := o.skipped + 1 }
    let (words, objs) := pack r.params c
    let (callSeed, rng') := splitmix rng
    rng := rng'
    let out ← callRaw r.address words objs callSeed
    o := { o with calls := o.calls + 1 }
    let args := ", ".intercalate (r.params.toList.zipIdx.map fun (p, j) => showArg p (argAt c j))
    let (want, got) := compareParts r.result e out
    if want != got then
      o := { o with failures := o.failures.push s!"on {args}, the routine `{r.symbol}` returns \
        {showResult r.result got}, but the compiled prototype `{r.prototype}` returns \
        {showResult r.result want}" }
    let v := out[4]!
    for h : k in [0:violationNames.size] do
      if v &&& ((1 : UInt64) <<< k.toUInt64) != 0 then
        o := { o with failures := o.failures.push s!"on {args}, the routine \
          {violationNames[k]}" }
  if o.calls == 0 then
    o := { o with failures := o.failures.push s!"none of the {cases.size} inputs satisfies the \
      prototype's hypotheses" }
  return o

/-- The trampoline's self-test: each rule that it checks is reported when a function breaks it, and
the registers it passes have garbage above the arguments, and an aligned stack. -/
def selfTest : IO UInt32 := do
  let mut failed := 0
  let call (i : UInt32) (args : Array UInt64) : BaseIO (Array UInt64) :=
    callRaw (selfTestFn i) args #[] 0x5e1f
  -- The functions that break one rule each, and the violation bit each must cause.
  for (i, bit) in [(0, 0), (1, 1), (2, 2), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10)] do
    let out ← call i.toUInt32 #[]
    let v := out[4]!
    if v == (1 : UInt64) <<< bit.toUInt64 then
      IO.println s!"ok: self-test: a function that {violationNames[bit]!} is reported"
    else
      IO.println s!"FAIL: self-test: a function that {violationNames[bit]!} gives the \
        violations {hex v 4}"
      failed := failed + 1
  let checks : List (String × UInt32 × Array UInt64 × (Array UInt64 → Bool)) := [
    ("a UInt8 argument in rdi has garbage above bit 7", 9, #[0, 8, 0x5a],
      fun o => o[0]! &&& 0xff == 0x5a && o[0]! >>> 8 != 0),
    ("a Float32 argument in xmm0 has garbage above bit 31", 10, #[1, 32, 0x3f800000],
      fun o => o[2]! &&& 0xffffffff == 0x3f800000 && o[2]! >>> 32 != 0 && o[3]! != 0),
    ("a UInt16 stack argument has garbage above bit 15", 11,
      #[0, 64, 1, 0, 64, 2, 0, 64, 3, 0, 64, 4, 0, 64, 5, 0, 64, 6, 0, 16, 0x1234],
      fun o => o[0]! &&& 0xffff == 0x1234 && o[0]! >>> 16 != 0),
    ("the stack is aligned with no stack argument", 12, #[], fun o => o[0]! % 16 == 8),
    ("the stack is aligned with one stack argument", 12,
      #[1, 64, 1, 1, 64, 2, 1, 64, 3, 1, 64, 4, 1, 64, 5, 1, 64, 6, 1, 64, 7, 1, 64, 8, 1, 64, 9],
      fun o => o[0]! % 16 == 8),
    ("the stack is aligned with two stack arguments", 12,
      #[1, 64, 1, 1, 64, 2, 1, 64, 3, 1, 64, 4, 1, 64, 5, 1, 64, 6, 1, 64, 7, 1, 64, 8, 1, 64, 9,
        1, 64, 10],
      fun o => o[0]! % 16 == 8)]
  for (what, i, args, ok) in checks do
    let out ← call i args
    if ok out && out[4]! == 0 then
      IO.println s!"ok: self-test: {what}"
    else
      IO.println s!"FAIL: self-test: {what}: {out.map (hex · 16)}"
      failed := failed + 1
  return if failed == 0 then 0 else 1

def usage : String :=
  "usage: asm_extern_difftest [--inputs N] [--seed S] [NAME…]\n" ++
  "       asm_extern_difftest --self-test\n\
  Calls every @[asm_extern] routine and its compiled prototype on N inputs per routine (default \
  4096) and compares them; with NAMEs, only the routines whose declaration name contains one. \
  --self-test checks the trampoline on functions that break each rule it checks."

/-- The difftest's `main`, over the generated routines. -/
def run (rs : Array Routine) (args : List String) : IO UInt32 := do
  let mut limit := 4096
  let mut seed : UInt64 := 0x5eed
  let mut names := #[]
  let mut args := args
  while !args.isEmpty do
    match args with
    | "--inputs" :: n :: rest =>
      let some k := n.toNat? | IO.eprintln usage; return 2
      limit := k
      args := rest
    | "--seed" :: n :: rest =>
      let some k := n.toNat? | IO.eprintln usage; return 2
      seed := k.toUInt64
      args := rest
    | "--help" :: _ => IO.println usage; return 0
    | ["--self-test"] => return ← selfTest
    | n :: rest =>
      if n.startsWith "--" then IO.eprintln usage; return 2
      names := names.push n
      args := rest
    | [] => pure ()
  let rs := if names.isEmpty then rs else rs.filter fun r => names.any (r.decl.contains ·)
  let mut failed := 0
  let mut calls := 0
  for h : i in [0:rs.size] do
    let r := rs[i]
    let o ← runRoutine r limit (seed + i.toUInt64)
    calls := calls + o.calls
    let skipped := if o.skipped == 0 then "" else s!", {o.skipped} skipped by the hypotheses"
    if o.failures.isEmpty then
      IO.println s!"ok: {r.decl} (`{r.symbol}`): {o.calls} inputs{skipped}"
    else
      failed := failed + 1
      IO.println s!"FAIL: {r.decl} (`{r.symbol}`): {o.failures.size} failures in {o.calls} \
        inputs{skipped}"
      for f in o.failures.extract 0 5 do
        IO.println s!"  {f}"
      if o.failures.size > 5 then IO.println s!"  … and {o.failures.size - 5} more"
  IO.println s!"asm_extern_difftest: {rs.size} routines, {calls} calls, {failed} failed"
  if rs.isEmpty then
    IO.eprintln "asm_extern_difftest: no routine to test"
    return 1
  return if failed == 0 then 0 else 1

end AsmExtern.Difftest
