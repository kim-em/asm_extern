/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import AsmExternal.ObjCheck

/-! # `asm_extern_objcheck <expected.json> <S.o>`

Checks that the object `S.o` is exactly the routine described by the expected-object record
(`AsmExternal.ObjCheck.Json`), as specified in `docs/soundness.md` §9.2. Exits with 0 if it is, and
with 1 and a message on standard error otherwise. -/

open Lean AsmExternal.ObjCheck

public def main (args : List String) : IO UInt32 := do
  let [expected, obj] := args | do
    IO.eprintln "usage: asm_extern_objcheck <expected.json> <S.o>"
    return 2
  let text ← IO.FS.readFile expected
  let e ← match Json.parse text >>= Json.Expected.fromJson with
    | .ok e => pure e
    | .error m =>
      IO.eprintln s!"asm_extern: cannot read the expected-object record {expected}: {m}"
      return 1
  match ← checkObject e obj with
  | .ok s =>
    IO.println s!"asm_extern_objcheck: `{e.symbol}` matches its program \
      ({s.instructions} instructions, {s.size} bytes)"
    return 0
  | .error m =>
    IO.eprintln m
    return 1
