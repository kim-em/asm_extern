/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import AsmExtern.CpuFlags
import AsmExtern.ObjCheck
import AsmExtern.Sha256

/-! # `asm_extern_objcheck`

```
asm_extern_objcheck [--evidence FILE] <expected.json> <S.o>
asm_extern_objcheck --aggregate FILE <asm_extern.o> [<S.evidence.json>…]
asm_extern_objcheck --write-flags FILE
asm_extern_objcheck --write-flags-source FILE
```

The first form checks that the object `S.o` is exactly the routine described by the
expected-object record (`AsmExtern.ObjCheck.Json`).
It reads the object once, and runs the tools on a private copy of those bytes. Exits with 0 if it
is, and with 1 and a message on standard error otherwise. With `--evidence FILE`, and only after a
successful comparison, it writes the evidence for the routine: the symbol, the object's path
and the SHA-256 of the bytes that were checked, and the size and bytes of its `.text.S` section;
for a routine with a fallback symbol, also that symbol and the offset of the displacement its
relocation applies to, and for a gated routine the gate's flag and the offset of its displacement.
Nothing is written for an object that fails the check.

The second form checks the `ld -r` aggregate of a module's routine objects against their evidence:
each member object still has the digest its evidence records, and the aggregate contains exactly
the checked sections and symbols (`checkAggregate`). Only then does it write FILE, the member
record: the aggregate's SHA-256 and, per routine, the section and the member object that carries
it, with the member's digest.

The third form writes the flag object, the fixed bytes `AsmExtern.CpuFlags.object`, to FILE, and the
fourth its assembly source `AsmExtern.CpuFlags.source` (`tests/inplace/gate.sh` compares the two). -/

open Lean AsmExtern.ObjCheck

/-- Decode lowercase hexadecimal. -/
def unhex (s : String) : Option ByteArray := do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let cs := s.toList.toArray
  unless cs.size % 2 == 0 do none
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)).toUInt8
  return out

/-- One routine's evidence, as written by the first form. -/
structure Evidence where
  symbol : String
  object : String
  objectSha256 : String
  bytes : ByteArray
  /-- The fallback symbol, and the offset in `.text.S` of the displacement its relocation applies
  to. -/
  fallback : Option (String × Nat)
  /-- For a gated routine, the gate's flag, and the offset of the displacement its relocation
  applies to. -/
  gate : Option (String × Nat)

def readEvidence (file : String) : IO (Except String Evidence) := do
  let text ← try IO.FS.readFile file catch e =>
    return .error s!"asm_extern: cannot read the evidence {file}: {e}"
  let parse : Except String Evidence := do
    let j ← Json.parse text
    unless (← j.getObjValAs? String "schema") == "asm_extern.evidence" do throw "not evidence"
    unless (← j.getObjValAs? Nat "version") == 1 do throw "not version 1"
    let bytes ← (unhex (← j.getObjValAs? String "bytes")).elim (.error "bad bytes") pure
    let symbol ← j.getObjValAs? String "symbol"
    unless (← j.getObjValAs? String "section") == s!".text.{symbol}" do throw "bad section"
    unless (← j.getObjValAs? Nat "size") == bytes.size do throw "bad size"
    let fallback ← match j.getObjVal? "fallback" with
      | .error _ => pure none
      | .ok fb => pure (some (← fb.getObjValAs? String "symbol", ← fb.getObjValAs? Nat "offset"))
    let gate ← match j.getObjVal? "gate" with
      | .error _ => pure none
      | .ok g => pure (some (← g.getObjValAs? String "symbol", ← g.getObjValAs? Nat "offset"))
    return { symbol, object := ← j.getObjValAs? String "object",
             objectSha256 := ← j.getObjValAs? String "objectSha256", bytes, fallback, gate }
  return parse.mapError (s!"asm_extern: the evidence {file} cannot be read: " ++ ·)

def aggregate (record agg : String) (evidence : List String) : IO UInt32 := do
  let mut members := #[]
  let mut entries := #[]
  for f in evidence do
    let e ← match ← readEvidence f with
      | .ok e => pure e
      | .error m => IO.eprintln m; return 1
    let now ← try AsmExtern.Sha256.hexDigest <$> IO.FS.readBinFile e.object catch err =>
      IO.eprintln s!"asm_extern: cannot read the member `{e.object}`: {err}"; return 1
    unless now == e.objectSha256 do
      IO.eprintln s!"asm_extern: the member `{e.object}` of `{e.symbol}` has SHA-256 {now}, but \
        its evidence records {e.objectSha256}, the digest of the object that was checked"
      return 1
    let m : Checked :=
      { symbol := e.symbol, bytes := e.bytes, fallback := e.fallback, gate := e.gate }
    members := members.push m
    entries := entries.push <| Json.mkObj [("symbol", e.symbol),
      ("section", s!".text.{e.symbol}"), ("member", e.object), ("memberSha256", now),
      ("size", e.bytes.size)]
  let raw ← IO.FS.readBinFile agg
  match ← checkAggregateBytes members raw with
  | .error m => IO.eprintln m; return 1
  | .ok () =>
    let j := Json.mkObj [("schema", "asm_extern.members"), ("version", (1 : Nat)),
      ("aggregate", agg), ("sha256", AsmExtern.Sha256.hexDigest raw),
      ("members", .arr entries)]
    IO.FS.writeFile record (j.pretty ++ "\n")
    IO.println s!"asm_extern_objcheck: the aggregate `{agg}` holds exactly the {members.size} \
      checked routine(s)"
    return 0

public def main (args : List String) : IO UInt32 := do
  if let "--aggregate" :: record :: agg :: evidence := args then
    return ← aggregate record agg evidence
  if let ["--write-flags", f] := args then
    IO.FS.writeBinFile f AsmExtern.CpuFlags.object
    return 0
  if let ["--write-flags-source", f] := args then
    IO.FS.writeFile f AsmExtern.CpuFlags.source
    return 0
  let (evidence, args) := match args with
    | "--evidence" :: f :: rest => (some f, rest)
    | _ => (none, args)
  let [expected, obj] := args | do
    IO.eprintln "usage: asm_extern_objcheck [--evidence FILE] <expected.json> <S.o>\n       \
      asm_extern_objcheck --aggregate FILE <asm_extern.o> [<S.evidence.json>…]\n       \
      asm_extern_objcheck --write-flags FILE\n       \
      asm_extern_objcheck --write-flags-source FILE"
    return 2
  let text ← IO.FS.readFile expected
  let e ← match Json.parse text >>= Json.Expected.fromJson with
    | .ok e => pure e
    | .error m =>
      IO.eprintln s!"asm_extern: cannot read the expected-object record {expected}: {m}"
      return 1
  -- Read the object once: the check runs on these bytes, and the evidence records their digest.
  let raw ← try IO.FS.readBinFile obj catch err =>
    IO.eprintln s!"asm_extern: cannot read `{obj}`: {err}"; return 1
  match ← checkObjectBytes e raw with
  | .ok s =>
    if let some f := evidence then
      let record := Json.mkObj [("schema", "asm_extern.evidence"), ("version", (1 : Nat)),
        ("symbol", e.symbol), ("object", obj), ("objectSha256", AsmExtern.Sha256.hexDigest raw),
        ("section", s!".text.{e.symbol}"), ("size", s.size),
        ("bytes", AsmExtern.Sha256.hex s.bytes)]
      let record := match s.fallback with
        | some (fb, o) => record.setObjVal! "fallback" (Json.mkObj [("symbol", fb), ("offset", o)])
        | none => record
      let record := match s.gate with
        | some (g, o) => record.setObjVal! "gate" (Json.mkObj [("symbol", g), ("offset", o)])
        | none => record
      IO.FS.writeFile f (record.pretty ++ "\n")
    IO.println s!"asm_extern_objcheck: `{e.symbol}` matches its program \
      ({s.instructions} instructions, {s.size} bytes)"
    return 0
  | .error m =>
    IO.eprintln m
    return 1
