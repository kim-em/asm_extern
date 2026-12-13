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
  let n ← failures.get
  if n == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{n} check(s) failed"
    return 1
