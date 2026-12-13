/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import AsmExternal.ObjCheck
import AsmExternal.Sha256

/-! # `asm_extern_objcheck [--evidence FILE] <expected.json> <S.o>`

Checks that the object `S.o` is exactly the routine described by the expected-object record
(`AsmExternal.ObjCheck.Json`), as specified in `docs/soundness.md` §9.2. Exits with 0 if it is, and
with 1 and a message on standard error otherwise.

With `--evidence FILE`, and only after a successful comparison, it writes the evidence for the
routine (§8.3): the symbol, the SHA-256 of the object, and the size and bytes of its `.text.S`
section. Nothing is written for an object that fails the check. -/

open Lean AsmExternal.ObjCheck

public def main (args : List String) : IO UInt32 := do
  let (evidence, args) := match args with
    | "--evidence" :: f :: rest => (some f, rest)
    | _ => (none, args)
  let [expected, obj] := args | do
    IO.eprintln "usage: asm_extern_objcheck [--evidence FILE] <expected.json> <S.o>"
    return 2
  let text ← IO.FS.readFile expected
  let e ← match Json.parse text >>= Json.Expected.fromJson with
    | .ok e => pure e
    | .error m =>
      IO.eprintln s!"asm_extern: cannot read the expected-object record {expected}: {m}"
      return 1
  -- Read the object once, so that the evidence's digest is of the bytes that were checked.
  let raw ← IO.FS.readBinFile obj
  match ← checkObject e obj with
  | .ok s =>
    if let some f := evidence then
      unless (← IO.FS.readBinFile obj) == raw do
        IO.eprintln s!"asm_extern: `{obj}` changed while it was checked"
        return 1
      let record := Json.mkObj [("schema", "asm_extern.evidence"), ("version", (1 : Nat)),
        ("symbol", e.symbol), ("object", obj), ("objectSha256", AsmExternal.Sha256.hexDigest raw),
        ("section", s!".text.{e.symbol}"), ("size", s.size),
        ("bytes", AsmExternal.Sha256.hex s.bytes)]
      IO.FS.writeFile f (record.pretty ++ "\n")
    IO.println s!"asm_extern_objcheck: `{e.symbol}` matches its program \
      ({s.instructions} instructions, {s.size} bytes)"
    return 0
  | .error m =>
    IO.eprintln m
    return 1
