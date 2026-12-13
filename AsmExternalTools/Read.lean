/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal.Manifest
import AsmExternal.Freeze
import AsmExternal.ObjCheck.Json
import Lean.Compiler.ExternAttr
import Lean.Compiler.NameMangling
import Lean.Compiler.LCNF.PhaseExt
import Lean.Util.Path

/-!
# `asm_extern_read`: the certificate reader (`docs/soundness.md` §8.2–8.3)

```
asm_extern_read <request.json> <out-dir>
```

The `asm_extern.read` library facet runs this once per library, as a separate process. The request
names the library's modules, and for each module the exact `.olean` parts of one build result
(selected by the module's format: `.olean` alone for a legacy file, `.olean`, `.olean.server` and
`.olean.private` for a `module`) with their SHA-256 digests. The reader:

1. checks that each part exists and has its digest, then imports the modules from exactly those
   parts (`importModules` with explicit artifacts, at the private level), with typed access to every
   constant, private ones included. No `unsafeCast` and no environment-extension entry is involved;
2. for each module, computes the declarations `E` with an extern registration that mentions the
   reserved prefix `asm_extern_`, `C` with a certificate `X._asm_verified` and `M` with a manifest
   `X._asm_manifest`, and requires `E = C = M`;
3. for each routine `X`:
   - parses the manifest (strictly), and checks that its `decl`, `module`, `symbol`
     (`X.mangle "asm_extern_"`) and `certificate` are `X`'s;
   - requires `X._asm_verified` to be a theorem whose type is equal (`Expr.eqv`) to the type
     rebuilt from the manifest, `@Certified α inst lit elit X n`, with `α` and `inst` from the
     signature (`Manifest.certifiedType`) and `lit = reifyProgram` of the manifest's program;
   - walks the certificate's dependency closure in the imported environment (no precomputed
     summaries) and requires that its only axioms are `propext`, `Classical.choice` and
     `Quot.sound`;
   - requires `X` to be a definition whose value is, up to eta, the manifest's `prototype`, with
     exactly one extern entry, `standard all S`;
   - compares the compiler's final signature (`getImpureSignature?`) with the manifest's (§10,
     part 2);
4. requires symbols to be unique across the library;
5. writes, per module, the routine records for the facet: the **expected-object record** (the
   symbol, the entry and the **certified literal**, decoded with `unreifyProgram` from the
   certificate's type), the source to assemble, the expected C prototype and the `include_asm`
   inputs; and the library's **inventory** (symbols, owning modules, certificate names and type
   hashes). These are derived from certificates only. Nothing is written for a library that fails
   a check.
-/

open Lean AsmExternal

namespace AsmExternal.Read

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The reserved symbol prefix. -/
def prefix_ : String := "asm_extern_"

/-- An error of the reader. -/
def fail {α} (msg : String) : ExceptT String IO α := throw s!"asm_extern: {msg}"

/-- SHA-256 digests of `files`, computed by `sha256sum`. -/
def sha256 (files : Array System.FilePath) : IO (Array String) := do
  if files.isEmpty then return #[]
  let out ← IO.Process.output { cmd := "sha256sum", args := files.map (·.toString) }
  unless out.exitCode == 0 do throw <| .userError s!"sha256sum failed: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  unless lines.length == files.size do throw <| .userError "sha256sum: unexpected output"
  return (lines.map fun l => (l.splitOn " ").headD "").toArray

/-- A part of a module's build result. -/
structure Part where
  kind : String
  path : System.FilePath
  sha256 : String

structure ModuleReq where
  name : Name
  isModule : Bool
  parts : Array Part

structure Request where
  library : String
  modules : Array ModuleReq

def Request.fromJson (j : Json) : Except String Request := do
  let f ← Manifest.fields "the request" j ["schema", "library", "modules"]
  unless (← Manifest.str "schema" (f "schema")) == "asm_extern.read-request" do
    throw "not a reader request"
  let mods ← (← Manifest.arrField "modules" (f "modules")).mapM fun m => do
    let g ← Manifest.fields "a module" m ["module", "isModule", "parts"]
    let parts ← (← Manifest.arrField "parts" (g "parts")).mapM fun p => do
      let h ← Manifest.fields "a part" p ["kind", "path", "sha256"]
      return ({ kind := ← Manifest.str "kind" (h "kind"), path := ← Manifest.str "path" (h "path"),
                sha256 := ← Manifest.str "sha256" (h "sha256") } : Part)
    return ({ name := ← Manifest.decName (g "module"),
              isModule := ← Manifest.boolField "isModule" (g "isModule"), parts } : ModuleReq)
  return { library := ← Manifest.str "library" (f "library"), modules := mods }

/-- The parts a module of the given format must have, in the order `importModules` expects. -/
def expectedKinds (isModule : Bool) : List String :=
  if isModule then ["olean", "olean.server", "olean.private"] else ["olean"]

/-- Check the parts of each module against its format and digests, before anything is imported. -/
def checkParts (req : Request) : ExceptT String IO (NameMap ImportArtifacts) := do
  let mut arts : NameMap ImportArtifacts := {}
  for m in req.modules do
    let kinds := m.parts.toList.map (·.kind)
    unless kinds == expectedKinds m.isModule do
      fail s!"module `{m.name}`: expected the parts {expectedKinds m.isModule} of a \
        {if m.isModule then "`module`" else "legacy (non-`module`) file"}, but the build result \
        has {kinds}"
    for p in m.parts do
      unless ← p.path.pathExists do
        fail s!"module `{m.name}`: the part `.{p.kind}` ({p.path}) is missing"
    let digests ← sha256 (m.parts.map (·.path))
    for (p, d) in m.parts.zip digests do
      unless p.sha256 == d do
        fail s!"module `{m.name}`: the part `.{p.kind}` ({p.path}) has SHA-256 {d}, but the \
          build result recorded {p.sha256}"
    arts := arts.insert m.name (.ofArrays #[m.parts.map (·.path)])
  return arts

/-- The constants a constant depends on: those of its type and value, and the members of its
inductive family. -/
def deps (ci : ConstantInfo) : List Name :=
  let used := ci.getUsedConstantsAsSet.toList
  match ci with
  | .inductInfo i => i.ctors ++ i.all ++ used
  | .ctorInfo c => c.induct :: used
  | .recInfo r => r.all ++ used
  | _ => used

/-- The axioms in the dependency closure of `root`, walked in `env` itself, and the closure.
Constants in `clean` are skipped: they are the closures of certificates already found to depend on
the standard axioms only, so their own closures are in `clean` too, and contain no other axiom. -/
def closureAxioms (env : Environment) (clean : NameHashSet) (root : Name) :
    Except String (Array Name × NameHashSet) := do
  let mut todo := [root]
  let mut seen : NameHashSet := {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n || clean.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw s!"unknown constant `{n}` in the closure of `{root}`"
    if ci matches .axiomInfo _ then axioms := axioms.push n
    todo := deps ci ++ todo
  return (axioms.qsort (·.toString < ·.toString), seen)

/-- Whether an extern entry mentions the reserved prefix. -/
def mentionsPrefix : ExternEntry → Bool
  | .standard _ s => s.startsWith prefix_
  | .inline _ p => (p.splitOn prefix_).length > 1
  | .adhoc _ | .opaque => false

/-- The first directive at which two programs differ. -/
def firstDifference (a b : Program) : Nat := Id.run do
  let mut i := 0
  for (x, y) in a.zip b do
    unless decide (x = y) do return i
    i := i + 1
  return min a.length b.length

/-- One checked routine. -/
structure Routine where
  module : Name
  decl : Name
  symbol : String
  certificate : Name
  typeHash : UInt64
  expected : ObjCheck.Json.Expected
  manifest : Manifest.Manifest

/-- The impure signature of `decl`, as recorded by the compiler. -/
def impureSignature (env : Environment) (decl : Name) :
    IO (Option (Compiler.LCNF.Signature .impure)) := do
  let (s, _) ← (Compiler.LCNF.getImpureSignature? decl).toIO
    { fileName := "<asm_extern_read>", fileMap := default } { env }
  return s

/-- The text of a final signature, in the manifest's notation. -/
def impureText (s : Compiler.LCNF.Signature .impure) : String :=
  let ps := s.params.toList.map fun p =>
    s!"({p.type}, {if p.borrow then "borrowed" else "owned"})"
  s!"{" × ".intercalate ps} → {s.type}"

/-- Check one routine `X` of module `mod`. -/
def checkRoutine (env : Environment) (clean : IO.Ref NameHashSet) (mod : Name) (x : Name) :
    ExceptT String IO Routine := do
  let mname := x ++ `_asm_manifest
  let cname := x ++ `_asm_verified
  -- The manifest.
  let text ← match env.find? mname with
    | some (.defnInfo { type := .const ``String [], value := .lit (.strVal t), levelParams := [], .. }) =>
      pure t
    | _ => fail s!"`{mname}` is not a string literal definition"
  let m ← match Manifest.Manifest.parse text with
    | .ok m => pure m
    | .error e => fail s!"the manifest of `{x}` cannot be read: {e}"
  unless m.decl == x do fail s!"the manifest `{mname}` records the declaration `{m.decl}`"
  unless m.module == mod do
    fail s!"the manifest of `{x}` records the module `{m.module}`, but it is in `{mod}`"
  unless m.certificate == cname do
    fail s!"the manifest of `{x}` records the certificate `{m.certificate}`"
  let sym := x.mangle prefix_
  unless m.symbol == sym do
    fail s!"the manifest of `{x}` records the symbol `{m.symbol}`, but `{x}` maps to `{sym}`"
  unless Sha256.ofString m.source == m.sourceSha256 do
    fail s!"the manifest of `{x}` records a source whose digest is not `sourceSha256`"
  -- The certificate, and its type against the manifest.
  let some (.thmInfo cert) := env.find? cname
    | fail s!"the certificate `{cname}` is not a theorem"
  unless cert.levelParams.isEmpty do fail s!"the certificate `{cname}` is universe polymorphic"
  let expectedType := Manifest.certifiedType m.signature (reifyProgram m.program) m.entry x m.stack
  unless cert.type == expectedType do
    let where_ := match cert.type.getAppFn, cert.type.getAppArgs with
      | .const ``Certified [], #[_, _, lit, _, _, _] =>
        match unreifyProgram lit with
        | .ok p =>
          if decide (p = m.program) then "its signature, entry, declaration or stack budget"
          else s!"directive {firstDifference p m.program}"
        | .error e => s!"the literal is not canonical: {e}"
      | _, _ => "it does not state `AsmExternal.Certified`"
    fail s!"the certificate type of `{x}` does not match its manifest ({where_})"
  -- The literal the object check compares with: the certificate's, decoded.
  let lit := cert.type.getAppArgs[2]!
  let program ← match unreifyProgram lit with
    | .ok p => pure p
    | .error e => fail s!"cannot decode the literal of `{cname}`: {e}"
  -- The proof policy, on this exact theorem.
  let (axioms, closure) ← match closureAxioms env (← clean.get) cname with
    | .ok a => pure a
    | .error e => fail e
  for a in axioms do
    unless standardAxioms.contains a do
      fail s!"the certificate `{cname}` depends on the axiom `{a}`"
  clean.modify fun c => closure.fold (·.insert ·) c
  -- The prototype, and the extern registration.
  let some (.defnInfo d) := env.find? x | fail s!"`{x}` is not a definition"
  match d.value.eta with
  | .const p [] =>
    unless p == m.prototype do
      fail s!"`{x}` is defined as `{p}`, but its manifest records the prototype `{m.prototype}`"
  | v => fail s!"`{x}` is defined as `{v}`, but its manifest records the prototype `{m.prototype}`"
  match getExternAttrData? env x with
  | some { entries := [.standard `all s] } =>
    unless s == sym do fail s!"`{x}` is registered as `{s}`, but its manifest records `{sym}`"
  | _ => fail s!"`{x}` must have exactly one extern entry, `standard all {sym}`"
  -- The final signature (§10, part 2).
  let some fs ← impureSignature env x
    | fail s!"`{x}` has no final signature (it was not compiled)"
  let ok := fs.params.size == m.signature.params.size &&
    (fs.params.zip m.signature.params).all (fun (q, p) =>
      q.type.consumeMData == mkConst p.ty.impureName && q.borrow == p.borrow) &&
    fs.type == mkConst m.signature.result.impureName
  unless ok do
    fail s!"the final signature of `{x}` is `{impureText fs}`, but the manifest expects \
      `{m.signature.text (impure := true)}`"
  return { module := mod, decl := x, symbol := sym, certificate := cname,
           typeHash := cert.type.hash, expected := { symbol := sym, entry := m.entry, program },
           manifest := m }

/-- The routines of module `mod`, after the set-equality check. -/
def checkModule (env : Environment) (clean : IO.Ref NameHashSet) (mod : Name) :
    ExceptT String IO (Array Routine) := do
  let some idx := env.getModuleIdx? mod | fail s!"module `{mod}` was not imported"
  let some data := env.header.moduleData[idx.toNat]? | fail s!"module `{mod}` has no data"
  let mut e : NameSet := {}
  let mut c : NameSet := {}
  let mut ms : NameSet := {}
  let mut syms : NameMap String := {}
  for n in data.constNames do
    if let some ext := getExternAttrData? env n then
      if ext.entries.any mentionsPrefix then
        e := e.insert n
        if let some s := getExternNameFor env `c n then syms := syms.insert n s
    if let .str p s := n then
      if s == "_asm_verified" then c := c.insert p
      if s == "_asm_manifest" then ms := ms.insert p
  let sorted (s : NameSet) := s.toArray.qsort (·.toString < ·.toString)
  for x in sorted e do
    unless c.contains x do
      fail s!"`{x}` is registered as `{syms.getD x "?"}`, which uses the reserved prefix \
        `{prefix_}`, but has no certificate"
  for x in sorted c do
    unless ms.contains x do fail s!"`{x}` has a certificate `{x}._asm_verified` but no manifest"
    unless e.contains x do
      fail s!"`{x}` has a certificate but no extern registration with the prefix `{prefix_}`"
  for x in sorted ms do
    unless c.contains x do fail s!"`{x}` has a manifest `{x}._asm_manifest` but no certificate"
  (sorted c).mapM (checkRoutine env clean mod)

def Routine.toJson (r : Routine) : Except String Json := do
  return .mkObj [("decl", Manifest.encName r.decl), ("symbol", r.symbol),
    ("certificate", Manifest.encName r.certificate), ("typeHash", toString r.typeHash),
    ("expected", ← r.expected.toJson), ("source", r.manifest.source),
    ("cPrototype", r.manifest.cPrototype),
    ("inputs", .arr (r.manifest.inputs.map Manifest.Input.toJson))]

def run (reqFile : System.FilePath) (out : System.FilePath) : ExceptT String IO Unit := do
  let req ← match Json.parse (← IO.FS.readFile reqFile) >>= Request.fromJson with
    | .ok r => pure r
    | .error e => fail s!"cannot read the request {reqFile}: {e}"
  let arts ← checkParts req
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let env ← importModules (req.modules.map ({ module := ·.name })) {} (loadExts := false)
    (arts := arts)
  let t1 ← IO.monoMsNow
  let mut perModule : Array (Name × Array Routine) := #[]
  let mut symbols : Std.HashMap String Name := {}
  let clean ← IO.mkRef {}
  for m in req.modules do
    let rs ← checkModule env clean m.name
    for r in rs do
      if let some other := symbols[r.symbol]? then
        fail s!"the symbol `{r.symbol}` is defined by both `{other}` and `{r.decl}`"
      symbols := symbols.insert r.symbol r.decl
    perModule := perModule.push (m.name, rs)
  let t2 ← IO.monoMsNow
  IO.FS.createDirAll (out / "modules")
  let mut inventory := #[]
  for (mod, rs) in perModule do
    let routines ← match rs.mapM Routine.toJson with
      | .ok j => pure j
      | .error e => fail s!"cannot encode the records of `{mod}`: {e}"
    let record := Json.mkObj [("schema", "asm_extern.module-records"), ("version", (1 : Nat)),
      ("module", Manifest.encName mod), ("asFlags", toJson Emit.asFlags),
      ("routines", .arr routines)]
    IO.FS.writeFile (out / "modules" / s!"{mod}.json") (record.compress ++ "\n")
    for r in rs do
      inventory := inventory.push <| Json.mkObj [("module", Manifest.encName mod),
        ("decl", Manifest.encName r.decl), ("symbol", r.symbol),
        ("certificate", Manifest.encName r.certificate), ("typeHash", toString r.typeHash)]
  let inv := Json.mkObj [("schema", "asm_extern.inventory"), ("version", (1 : Nat)),
    ("library", req.library), ("routines", .arr inventory)]
  IO.FS.writeFile (out / "inventory.json") (inv.pretty ++ "\n")
  IO.FS.writeFile (out / "timing.json") <| (Json.mkObj [("modules", req.modules.size),
    ("routines", symbols.size), ("importMs", t1 - t0), ("checkMs", t2 - t1)]).compress ++ "\n"
  IO.println s!"asm_extern_read: {req.library}: {req.modules.size} module(s), {symbols.size} \
    routine(s); import {t1 - t0} ms, checks {t2 - t1} ms"

end AsmExternal.Read

def main (args : List String) : IO UInt32 := do
  let [req, out] := args | do
    IO.eprintln "usage: asm_extern_read <request.json> <out-dir>"
    return 2
  match ← (AsmExternal.Read.run req out).run with
  | .ok () => return 0
  | .error e => IO.eprintln e; return 1
