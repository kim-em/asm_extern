/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Double
import AsmExternalTests.Inc
import AsmExternalTests.IsZero
import AsmExternalTests.Max
import AsmExternalTests.Errors
import AsmExternalTests.Stack
import AsmExternalTests.Access
import AsmExternalTests.ObjCheck
import AsmExternalTests.Subset
import AsmExternalTests.Freeze
import AsmExternalTests.RoundTrip
import AsmExternalTests.Include
import AsmExternalTests.Manifest
import AsmExternalTests.USizeRoutines
import AsmExternalTests.Float
import AsmExternalTests.FloatSubset
import AsmExternalTests.FloatTable
import AsmExternalTests.VCGen

/-! # Runs the linked assembly and checks its results

`lake test` builds every test module (including the `#guard_msgs` rejection tests) and runs this
executable, which exits with a nonzero code if any result is wrong. -/

open AsmExternalTests

def check {α : Type} [BEq α] [ToString α] (failures : IO.Ref Nat) (name : String)
    (actual expected : α) : IO Unit := do
  if actual == expected then
    IO.println s!"ok: {name} = {actual}"
  else
    IO.eprintln s!"FAIL: {name} = {actual}, expected {expected}"
    failures.modify (· + 1)

def main : IO UInt32 := do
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
  check "isZero 0" (IsZero.isZero 0) true
  check "isZero 5" (IsZero.isZero 5) false
  check "isZero 0x80000000" (IsZero.isZero 0x80000000) false
  check "inc64 41" (Stack.inc64 41) 42
  check "inc128 0xFFFFFFFFFFFFFFFF" (Stack.inc128 0xFFFFFFFFFFFFFFFF) 0
  let objFailures ← AsmExternalTests.ObjCheck.run
  failures.modify (· + objFailures)
  check "ident 0x8000000000000001" (Subset.ident 0x8000000000000001) 0x8000000000000001
  check "clangIdent 7" (Subset.clangIdent 7) 7
  check "cppIdent 0x0123456789ABCDEF" (Subset.cppIdent 0x0123456789ABCDEF) 0x0123456789ABCDEF
  check "computedIdent 0xFFFFFFFFFFFFFFFF" (Subset.computedIdent 0xFFFFFFFFFFFFFFFF)
    0xFFFFFFFFFFFFFFFF
  check "clangFile 0x8000000000000000" (Include.clangFile 0x8000000000000000) 0x8000000000000000
  -- `USize` with bit 63 set, in an argument and in the result (`docs/soundness.md` §13).
  check "usizeXor 0x8000000000000005 3" (USizeRoutines.usizeXor 0x8000000000000005 3)
    0x8000000000000006
  check "usizeXor 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF"
    (USizeRoutines.usizeXor 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF) 0x8000000000000000
  check "usizeXor 0x0123456789ABCDEF 0" (USizeRoutines.usizeXor 0x0123456789ABCDEF 0)
    0x0123456789ABCDEF
  check "usizeToUInt64 0x8000000000000001" (USizeRoutines.usizeToUInt64 0x8000000000000001)
    0x8000000000000001
  check "usizeZero 0x8000000000000000" (USizeRoutines.usizeZero 0x8000000000000000) 0
  -- The `Float32` routines (`docs/floats.md` §9), against their prototypes, by `toBits`. Compiled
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
  -- Indexed loads from read-only data (`docs/floats.md` §6.2): every index, and indices with
  -- high bits set, which the mask drops.
  let idx : List UInt32 := [0, 1, 2, 3, 4, 7, 0x80000002, 0xFFFFFFFF]
  for i in idx do
    check s!"pick {i}" (FloatTable.pick i).toBits
      (FloatTable.Pick.table[(i &&& 3).toNat]!)
    check s!"nib {i}" (FloatTable.nib i) ([10, 20, 30, 40][(i &&& 3).toNat]! : UInt32)
  check "one 5" (FloatTable.one 5).toBits 0x3f800000
  check "fabs (-0.5)" (Float.fabs (-0.5)).toBits 0x3f000000
  check "fmin 2 (-3)" (Float.fmin 2 (-3)).toBits (-3 : Float32).toBits
  check "fmin nan 1" (Float.fmin (0 / 0) 1).toBits 0x7fc00000
  let n ← failures.get
  if n == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{n} check(s) failed"
    return 1
