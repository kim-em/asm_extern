/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern.Manifest
import AsmExtern.Classify
import AsmExtern.Freeze
import AsmExtern.ObjCheck.Json
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.BorrowedAnnotation
import AsmExtern.Include
import Lean.Compiler.NameMangling
import Lean.Compiler.LCNF.PhaseExt
import Lean.Util.Path
import AsmExtern.Fallback
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr

/-!
# `asm_extern_read`: the certificate reader

```
asm_extern_read <request.json> <out-dir>
```

The `asm_extern.read` library facet runs this once per library, on every build, as a separate
process. The request names the toolchain's sysroot, and every module the library's modules import,
transitively, that is not part of the toolchain: the library's own modules (to be audited) and their
dependencies. For each, it gives the exact `.olean` parts of one build result (selected by the
module's format: `.olean` alone for a legacy file, `.olean`, `.olean.server` and `.olean.private`
for a `module`). The request carries no digests. The reader:

1. checks that each part exists and computes its SHA-256 digest (recorded in the inventory), then
   imports the library's modules from exactly those parts (`importModules` with explicit
   artifacts, at the private level), with the search path set to the toolchain's own `lib/lean` only: `LEAN_PATH` is not used, so a
   dependency that is not in the request fails the import rather than resolving elsewhere. No
   `unsafeCast` and no environment-extension entry is involved;
2. for each audited module, computes the declarations `E` with an extern registration under the
   reserved prefix `asm_extern_`, `C` with a certificate `X._asm_verified` and `M` with a manifest
   `X._asm_manifest`, and requires `E = C = M`. Every `standard` extern entry must be a canonical
   C identifier (Lean writes it into the C file verbatim), an `inline` entry may not mention the
   prefix, and neither may an `@[export]` name, except the generated fallback wrapper
   `X._asm_fallback` of an in-place routine `X` of the same module, exported as exactly
   `Manifest.fallbackSymbolFor X`;
3. for each routine `X`:
   - parses the manifest (strictly), and checks that its `decl`, `module`, `symbol`
     (`X.mangle "asm_extern_"`) and `certificate` are `X`'s;
   - classifies `X`'s type (`AsmExtern.Classify`, the attribute's code) and requires the
     manifest's signature to be the result;
   - requires the manifest's capability set `c` to be exactly the capabilities that its
     program's instructions need (`Profile.capsOf`), to be empty unless `X` is an in-place
     routine, and, until the build checks the gate's flag object, to be empty;
   - requires `X._asm_verified` to be a theorem whose type is equal (`Expr.eqv`) to the type
     rebuilt from the manifest and the classification, `@Certified α inst lit elit X n k` (or
     `@CertifiedInPlace β inst lit elit F X n k c` for an in-place routine), with
     `k` the signature's stack argument words (`Signature.stackWords`), with the canonical `α` and
     `inst` (`Manifest.certifiedTypeOf`) and `lit = reifyProgram` of the manifest's program,
     under the premise `System.Platform.numBits = 64` exactly when the signature has `USize` or
     `ISize`;
   - walks the certificate's dependency closure in the imported environment (no precomputed
     summaries) and requires that its only axioms are `propext`, `Classical.choice` and
     `Quot.sound`;
   - requires the manifest's `spec` to be used by the certificate's proof, and its `inputs` to be
     exactly the `include_asm` records of the spec (`inputsIn`);
   - requires `X` to be a definition whose value is, up to eta, the manifest's `prototype`, with
     exactly one extern entry, `standard all S`, and the manifest's borrow bits to be those of
     `X`'s binders (`@&`);
   - compares the compiler's final signature (`getImpureSignature?`) with the manifest's, and
     derives the C prototype from it and the symbol, which must equal the manifest's;
   - for an in-place routine (`Signature.isInPlace`), the certificate states
     `@CertifiedInPlace β inst lit elit F X n k c` (`Manifest.certifiedInPlaceTypeOf`) with
     `F = fallbackSymbolFor X`, the manifest records `F`, the wrapper `X._asm_fallback` and the
     owned register `rdi`, and the wrapper is a definition of `X`'s type whose value is, up to eta,
     the prototype, with no compiler override, exported as `F`, whose final signature is the
     manifest's (the first argument owned, the other object arguments borrowed): so `F` is the
     compiled prototype, entered with the extern's ABI. Its C prototype is recorded for the image
     check. Every other routine has no wrapper;
4. requires symbols to be unique across the library;
5. writes, per module, the routine records for the facet: the **expected-object record** (the
   symbol, the entry, the capability set and the **certified literal**, decoded with
   `unreifyProgram` from the certificate's type), the source to assemble and the assembler's
   flags for its capability set (`Emit.asFlagsFor`), the derived C prototype and the
   `include_asm` inputs; and the library's **inventory**: the configuration it was given, the
   SHA-256 of each module's records, and per routine the symbol, owning module, certificate name and type hash.
   These are derived from certificates only. Nothing is written for a library that fails a check.
-/

open Lean AsmExtern

namespace AsmExtern.Read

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

structure ModuleReq where
  name : Name
  isModule : Bool
  /-- A module of the library (audited), rather than one of its dependencies. -/
  audit : Bool
  parts : Array Part

structure Request where
  library : String
  sysroot : System.FilePath
  configuration : String
  modules : Array ModuleReq

def requestVersion : Nat := 1

def Request.fromJson (j : Json) : Except String Request := do
  let f ← Manifest.fields "the request" j
    ["schema", "version", "library", "sysroot", "configuration", "modules"]
  unless (← Manifest.str "schema" (f "schema")) == "asm_extern.read-request" do
    throw "not a reader request"
  unless (← Manifest.natField "version" (f "version")) == requestVersion do
    throw s!"the request is not version {requestVersion}"
  let mods ← (← Manifest.arrField "modules" (f "modules")).mapM fun m => do
    let g ← Manifest.fields "a module" m ["module", "isModule", "audit", "parts"]
    let parts ← (← Manifest.arrField "parts" (g "parts")).mapM fun p => do
      let h ← Manifest.fields "a part" p ["kind", "path"]
      return ({ kind := ← Manifest.str "kind" (h "kind"),
                path := ← Manifest.str "path" (h "path") } : Part)
    return ({ name := ← Manifest.decName (g "module"),
              isModule := ← Manifest.boolField "isModule" (g "isModule"),
              audit := ← Manifest.boolField "audit" (g "audit"), parts } : ModuleReq)
  return { library := ← Manifest.str "library" (f "library"),
           sysroot := ← Manifest.str "sysroot" (f "sysroot"),
           configuration := ← Manifest.str "configuration" (f "configuration"), modules := mods }

/-- The parts a module of the given format must have, in the order `importModules` expects. -/
def expectedKinds (isModule : Bool) : List String :=
  if isModule then ["olean", "olean.server", "olean.private"] else ["olean"]

/-- Check the parts of each module against its format, before anything is imported, and compute
their SHA-256 digests (recorded in the inventory). -/
def checkParts (req : Request) :
    ExceptT String IO (NameMap ImportArtifacts × Array (Name × String × String)) := do
  let mut arts : NameMap ImportArtifacts := {}
  let mut files : Array (Name × Part) := #[]
  for m in req.modules do
    if arts.contains m.name then fail s!"module `{m.name}` is listed twice in the request"
    let kinds := m.parts.toList.map (·.kind)
    unless kinds == expectedKinds m.isModule do
      fail s!"module `{m.name}`: expected the parts {expectedKinds m.isModule} of a \
        {if m.isModule then "`module`" else "legacy (non-`module`) file"}, but the build result \
        has {kinds}"
    for p in m.parts do
      unless ← p.path.pathExists do
        fail s!"module `{m.name}`: the part `.{p.kind}` ({p.path}) is missing"
      files := files.push (m.name, p)
    arts := arts.insert m.name (.ofArrays #[m.parts.map (·.path)])
  let digests ← sha256 (files.map (·.2.path))
  return (arts, (files.zip digests).map fun ((m, p), d) => (m, p.path.toString, d))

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

/-- Whether `s` is a canonical C identifier: `[A-Za-z_][A-Za-z0-9_]*`. Lean's C backend writes a
`standard` extern entry into the C file verbatim, so anything else (leading space, a comment, a
macro call) could name a symbol other than the one it appears to. -/
def isCIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_')
  | [] => false

/-- Whether `s` contains the reserved prefix. -/
def containsPrefix (s : String) : Bool := (s.splitOn prefix_).length > 1

/-- The substrings that an inline extern pattern outside the toolchain may not contain
(manual, "Extern and export names"). Lean pastes the pattern into the caller's C with each `#N`
replaced by an argument, so a pattern could otherwise reach the preprocessor (digraphs, trigraphs,
line splices, `_Pragma`), inline assembly, or the reserved names. (`asm` also covers `__asm`,
`__asm__` and the reserved prefix in any spelling that the preprocessor cannot assemble.) The
rest keep the pattern a single C expression: no braces or `;` (which could close the caller's
function and open file-scope C), no string or character literals (which could spell the
reserved prefix in pieces, as `"as" "m_extern_…"` does), and no attributes, `__declspec`,
`__extension__` or `typeof` (which could declare an alias of a routine, as `weakref` does). -/
def inlineForbidden : Array (String × String) :=
  #[("%:", "`%:`"), ("??=", "`??=`"), ("\\", "a backslash"), ("\n", "a newline"),
    ("\r", "a carriage return"), ("_Pragma", "`_Pragma`"), ("__pragma", "`__pragma`"),
    ("asm", "`asm`"), ("{", "`{`"), ("}", "`}`"), (";", "`;`"), ("\"", "a string literal"),
    ("'", "a character literal"), ("__attribute__", "`__attribute__`"),
    ("__declspec", "`__declspec`"), ("__extension__", "`__extension__`"),
    ("typeof", "`typeof`")]

/-- Why the inline pattern `p` is not allowed, if it is not: a `#` that is not an argument
placeholder `#N`, a forbidden substring, or unbalanced parentheses. -/
def inlineHazard? (p : String) : Option String := Id.run do
  let cs := p.toList.toArray
  for i in [0:cs.size] do
    if cs[i]! == '#' && !(cs[i+1]?.any Char.isDigit) then
      return some "`#` other than an argument placeholder `#N`"
  for (t, shown) in inlineForbidden do
    if (p.splitOn t).length > 1 then
      return some shown
  let mut depth : Int := 0
  for c in cs do
    if c == '(' then depth := depth + 1
    if c == ')' then
      depth := depth - 1
      if depth < 0 then return some "unbalanced parentheses"
  if depth != 0 then return some "unbalanced parentheses"
  return none

/-- The C type of a final-signature type. -/
def impureCType? : Expr → Option String
  | .const ``UInt8 [] => some "uint8_t"
  | .const ``UInt16 [] => some "uint16_t"
  | .const ``UInt32 [] => some "uint32_t"
  | .const ``UInt64 [] => some "uint64_t"
  | .const ``USize [] => some "size_t"
  | .const ``Float32 [] => some "float"
  | .const ``Float [] => some "double"
  | .const `obj [] => some Manifest.objectCType
  | _ => none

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
  cPrototype : String
  /-- For an in-place routine, the generated wrapper and its C prototype. -/
  wrapper : Option (Name × String) := none

/-- The impure signature of `decl`, as recorded by the compiler. -/
def impureSignature (env : Environment) (decl : Name) :
    IO (Option (Compiler.LCNF.Signature .impure)) := do
  let (s, _) ← (Compiler.LCNF.getImpureSignature? decl).toIO
    { fileName := "<asm_extern_read>", fileMap := default } { env }
  return s

/-- Run `k` in `env`. -/
def runCore {α} (env : Environment) (k : CoreM α) : IO α := do
  let (a, _) ← k.toIO { fileName := "<asm_extern_read>", fileMap := default } { env }
  return a

/-- Classify `ty` in `env` (`AsmExtern.Classify.classify`). -/
def classifyIn (env : Environment) (ty : Expr) : IO (Except String Classify.Classified) := do
  try
    let (c, _) ← ((Classify.classify ty).run').toIO
      { fileName := "<asm_extern_read>", fileMap := default } { env }
    return .ok c
  catch e => return .error (toString e)

/-- The text of a final signature, in the manifest's notation. -/
def impureText (s : Compiler.LCNF.Signature .impure) : String :=
  let ps := s.params.toList.map fun p =>
    s!"({p.type}, {if p.borrow then "borrowed" else "owned"})"
  s!"{" × ".intercalate ps} → {s.type}"

/-- The C prototype that Lean's C backend writes for a function with the final signature `fs`
exported or registered as `sym` (`EmitC`): erased parameters have no C parameter
(`paramsWithoutErased`). -/
def cPrototypeOf (x : Name) (sym : String) (fs : Compiler.LCNF.Signature .impure) :
    ExceptT String IO String := do
  let some res := impureCType? fs.type | fail s!"`{x}` has an unsupported final result type"
  let some ps := (fs.params.filter (·.type.consumeMData != mkConst ``lcErased)).mapM
      (impureCType? ·.type.consumeMData)
    | fail s!"`{x}` has an unsupported final parameter type"
  return s!"{res} {sym}({", ".intercalate ps.toList});"

/-- Check that the final signature `fs` of `x` is the manifest's signature `sig`. -/
def checkFinal (x : Name) (sig : Manifest.Signature) (fs : Compiler.LCNF.Signature .impure) :
    ExceptT String IO Unit := do
  unless Fallback.finalMatches sig fs do
    fail s!"the final signature of `{x}` is `{impureText fs}`, but the manifest expects \
      `{sig.text (impure := true)}`"

/-- A compiler override of `n` in `env`: `@[implemented_by]`, a `@[csimp]` lemma about `n`,
`@[extern]` or `@[export]`, named. -/
def overrideOf? (env : Environment) (n : Name) : Option String :=
  if let some q := Compiler.getImplementedBy? env n then some s!"`@[implemented_by {q}]`"
  else if let some e := (Compiler.CSimp.ext.getState env).map.find? n then
    some s!"the `@[csimp]` lemma `{e.thmName}`"
  else if isExtern env n then some "`@[extern]`"
  else if let some ex := getExportNameFor? env n then some s!"`@[export {ex}]`"
  else none

/-- Check the fallback wrapper `w` of the in-place routine `x` (type `ty`, prototype `proto`),
exported as `fb`: a definition of `x`'s type whose value is, up to eta, `proto`; with no compiler
override on it or, in this final environment, on `proto`; whose final signature is `sig`; and
whose compiled code does not reach `x` or another routine (`Fallback.reachesRoutine`). Returns its
C prototype. -/
def checkWrapper (env : Environment) (x w : Name) (ty : Expr) (proto : Name) (fb : String)
    (sig : Manifest.Signature) : ExceptT String IO String := do
  let some (.defnInfo d) := env.find? w
    | fail s!"`{x}` is an in-place routine, but its fallback wrapper `{w}` is not a definition"
  unless d.levelParams.isEmpty && d.type == ty do
    fail s!"the fallback wrapper `{w}` does not have the type of `{x}`"
  unless d.value.eta == mkConst proto do
    fail s!"the fallback wrapper `{w}` is defined as `{d.value}`, not as the prototype `{proto}`"
  unless getExportNameFor? env w == some (.mkSimple fb) do
    fail s!"the fallback wrapper `{w}` is not exported as `{fb}`"
  if isExtern env w || (Compiler.getImplementedBy? env w).isSome ||
      ((Compiler.CSimp.ext.getState env).map.find? w).isSome then
    fail s!"the fallback wrapper `{w}` has a compiler override"
  if let some o := overrideOf? env proto then
    fail s!"the prototype `{proto}` of the in-place routine `{x}` has a compiler override, {o}, \
      which changes what its fallback wrapper `{w}` runs"
  let some fs ← impureSignature env w
    | fail s!"the fallback wrapper `{w}` has no final signature (it was not compiled)"
  checkFinal w sig fs
  let hasCode : Bool ← (runCore env (Fallback.hasCode w) : IO Bool)
  unless hasCode do
    fail s!"the fallback wrapper `{w}` has no compiled code"
  let reach : Option (Array Name) ← (runCore env (Fallback.reachesRoutine x w) : IO _)
  if let some path := reach then
    fail s!"the compiled fallback wrapper `{w}` calls the routine `{path.back!}` \
      ({" → ".intercalate (path.toList.map toString)})"
  cPrototypeOf w fb fs

/-- Check one routine `X` of module `mod`. `wrapped` says whether `mod` exports a fallback wrapper
`X._asm_fallback`. -/
def checkRoutine (env : Environment) (clean : IO.Ref NameHashSet) (mod : Name) (wrapped : Bool)
    (x : Name) : ExceptT String IO Routine := do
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
  -- The declaration's type, classified as the attribute does, against the manifest.
  let some (.defnInfo d) := env.find? x | fail s!"`{x}` is not a definition"
  let r ← (ExceptT.lift (classifyIn env d.type) : ExceptT String IO _)
  let cls ← match r with
    | .ok c => pure c
    | .error e => fail s!"the type of `{x}` cannot be classified: {e}"
  -- Borrow bits are compared below, with their own message.
  let unborrowed (s : Manifest.Signature) :=
    { s with params := s.params.map fun (p : Manifest.Param) => { p with borrow := false } }
  unless unborrowed cls.sig == unborrowed m.signature do
    fail s!"the manifest of `{x}` records the signature `{m.signature.text}`, but the type of \
      `{x}` gives `{cls.sig.text}`"
  let (α, inst) := cls.fn
  -- The certificate, and its type against the manifest.
  let some (.thmInfo cert) := env.find? cname
    | fail s!"the certificate `{cname}` is not a theorem"
  unless cert.levelParams.isEmpty do fail s!"the certificate `{cname}` is universe polymorphic"
  -- The capability set: exactly the capabilities that the manifest's program needs, so that the
  -- set is a function of the program. Nothing keeps a capability routine off CPUs without the
  -- feature yet, so a nonempty set is refused even under a certificate that states it.
  unless m.caps == Profile.capsOf m.program do
    fail s!"the manifest of `{x}` records the capabilities {m.caps.map (·.name)}, but its literal \
      needs {(Profile.capsOf m.program).map (·.name)}"
  let inPlace := cls.sig.isInPlace
  -- Capability rows stand only in gated in-place routines (`Profile.capsSited`), so a routine that
  -- is not in place has the empty set, and its certificate (`Certified`) states none.
  unless m.caps.isEmpty || inPlace do
    fail s!"the manifest of `{x}` records the capabilities {m.caps.map (·.name)}, but `{x}` is not \
      an in-place routine: capability rows are admitted only in gated in-place routines"
  unless m.caps.isEmpty do
    fail s!"the manifest of `{x}` records the capabilities {m.caps.map (·.name)}, and no routine \
      with a capability is admitted yet: nothing keeps it off CPUs without them"
  let fb := Manifest.fallbackSymbolFor x
  let expectedType := if inPlace then
      Manifest.certifiedInPlaceTypeOf α inst (reifyProgram m.program) (mkStrLit m.entry) fb x
        m.caps m.stack cls.sig.stackWords cls.sig.hasPlatformWidth cls.sig.fnLevel
    else
      Manifest.certifiedTypeOf α inst (reifyProgram m.program) (mkStrLit m.entry) x
        m.stack cls.sig.stackWords cls.sig.hasPlatformWidth cls.sig.fnLevel
  let certName := if inPlace then ``CertifiedInPlace else ``Certified
  let body := Manifest.certifiedBody cert.type
  unless cert.type == expectedType do
    let lit? := match body.getAppFn, body.getAppArgs with
      | .const n [_], #[_, _, lit, _, _, _, _] => some (n, lit)
      | .const n [_], #[_, _, lit, _, _, _, _, _, _] => some (n, lit)
      | _, _ => none
    let where_ := match lit? with
      | some (n, lit) =>
        if n != certName then s!"it states `{n}`, not `{certName}`"
        else match unreifyProgram lit with
        | .ok p =>
          if decide (p = m.program) then
            if (body != cert.type) != cls.sig.hasPlatformWidth then
              if cls.sig.hasPlatformWidth then
                "the signature has `USize` or `ISize`, but it is not under \
                  `System.Platform.numBits = 64`"
              else "it is under `System.Platform.numBits = 64`, but the signature has no \
                `USize` or `ISize`"
            else "its signature, entry, fallback symbol, declaration, stack budget, stack \
              argument count or capability set"
          else s!"directive {firstDifference p m.program}"
        | .error e => s!"the literal is not canonical: {e}"
      | none => s!"it does not state `{certName}`"
    fail s!"the certificate type of `{x}` does not match its manifest ({where_})"
  -- The literal the object check compares with: the certificate's, decoded.
  let lit := body.getAppArgs[2]!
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
  -- The spec, and the `include_asm` inputs recorded in its statement and the definitions it uses.
  unless cert.value.getUsedConstants.contains m.spec do
    fail s!"the certificate `{cname}` does not use the spec `{m.spec}` that its manifest records"
  let some specInfo := env.find? m.spec | fail s!"the spec `{m.spec}` of `{x}` is not imported"
  let inputs ← match inputsIn env #[specInfo.type] with
    | .ok i => pure i
    | .error e => fail s!"the spec of `{x}`: {e}"
  unless inputs == m.inputs do
    let paths (is : Array Manifest.Input) := ", ".intercalate (is.toList.map (·.path))
    fail s!"the manifest of `{x}` records the `include_asm` inputs [{paths m.inputs}], but its spec \
      reads [{paths inputs}]"
  -- The prototype, and the extern registration.
  match d.value.eta with
  | .const p [] =>
    unless p == m.prototype do
      fail s!"`{x}` is defined as `{p}`, but its manifest records the prototype `{m.prototype}`"
  | v => fail s!"`{x}` is defined as `{v}`, but its manifest records the prototype `{m.prototype}`"
  match getExternAttrData? env x with
  | some { entries := [.standard `all s] } =>
    unless s == sym do fail s!"`{x}` is registered as `{s}`, but its manifest records `{sym}`"
  | _ => fail s!"`{x}` must have exactly one extern entry, `standard all {sym}`"
  -- The borrow bits the manifest records are those of `X`'s binders.
  let declared := Id.run do
    let mut bs := #[]
    let mut t := d.type
    while true do
      match t.consumeMData with
      | .forallE _ a b _ => bs := bs.push (isMarkedBorrowed a); t := b
      | _ => break
    return bs
  unless declared == m.signature.params.map (·.borrow) do
    let how (bs : Array Bool) := ", ".intercalate
      (bs.toList.map fun b => if b then "borrowed" else "owned")
    fail s!"the manifest of `{x}` records the parameters as ({how (m.signature.params.map (·.borrow))}), \
      but the binders of `{x}` declare ({how declared})"
  -- The final signature.
  let some fs ← impureSignature env x
    | fail s!"`{x}` has no final signature (it was not compiled)"
  checkFinal x m.signature fs
  -- The C prototype that Lean's C backend writes for this signature (`EmitC`), derived here.
  let cPrototype ← cPrototypeOf x sym fs
  unless cPrototype == m.cPrototype do
    fail s!"the manifest of `{x}` records the C prototype `{m.cPrototype}`, but its final \
      signature gives `{cPrototype}`"
  -- An in-place routine: the fallback symbol, the owned register and the wrapper.
  let w := Manifest.wrapperFor x
  let wrapper ← if inPlace then do
      unless m.inPlace == some { fallback := fb, wrapper := w, owned := .rdi } do
        fail s!"the manifest of `{x}` does not record the fallback `{fb}`, the wrapper `{w}` and \
          the owned register `rdi`"
      unless wrapped do fail s!"`{x}` is an in-place routine, but `{w}` is not exported as `{fb}`"
      pure (some (w, ← checkWrapper env x w d.type m.prototype fb m.signature))
    else do
      if wrapped then fail s!"`{x}` is not an in-place routine, but `{w}` is exported"
      pure none
  let expected : ObjCheck.Json.Expected :=
    { symbol := sym, entry := m.entry, program := program, stack := m.stack,
      stackArgs := cls.sig.stackWords, inPlace := if inPlace then some (fb, .rdi) else none,
      caps := m.caps }
  return { module := mod, decl := x, symbol := sym, certificate := cname,
           typeHash := cert.type.hash, expected, manifest := m, cPrototype, wrapper }

/-- The routines of module `mod`, after the set-equality check. -/
def checkModule (env : Environment) (clean : IO.Ref NameHashSet) (mod : Name) :
    ExceptT String IO (Array Routine) := do
  let some idx := env.getModuleIdx? mod | fail s!"module `{mod}` was not imported"
  let some data := env.header.moduleData[idx.toNat]? | fail s!"module `{mod}` has no data"
  let mut e : NameSet := {}
  let mut c : NameSet := {}
  let mut ms : NameSet := {}
  let mut syms : NameMap String := {}
  let mut wrappers : NameSet := {}
  for n in data.constNames do
    if let some ext := getExternAttrData? env n then
      for entry in ext.entries do
        match entry with
        | .standard _ s =>
          unless isCIdent s do
            fail s!"`{n}` has the extern entry `\"{s}\"`, which is not a canonical C identifier"
          if s.startsWith prefix_ then
            e := e.insert n
            syms := syms.insert n s
        | .inline _ p =>
          if containsPrefix p then
            fail s!"`{n}` has an inline extern entry that mentions the reserved prefix `{prefix_}`"
          if let some why := inlineHazard? p then
            fail s!"`{n}` has an inline extern entry that contains {why}, which is not allowed \
              in an inline pattern outside the toolchain (forbidden: `#` other than `#N`, \
              {", ".intercalate (inlineForbidden.toList.map (·.2))}, unbalanced parentheses)"
        | .adhoc _ | .opaque => pure ()
    if let .str p s := n then
      if s == "_asm_verified" then c := c.insert p
      if s == "_asm_manifest" then ms := ms.insert p
  -- The export names: of the module's constants, and every entry of the export attribute's
  -- state that the module wrote (also on declarations that are not among its constants, such as
  -- the compiler's auxiliary declarations).
  let mut exports : NameMap Name := {}
  for n in data.constNames do
    if let some ex := getExportNameFor? env n then exports := exports.insert n ex
  for (n, ex) in exportAttr.ext.getModuleEntries env idx.toNat do
    match exports.find? n with
    | some ex' =>
      unless ex' == ex do fail s!"`{n}` has two export names, `{ex'}` and `{ex}`"
    | none => exports := exports.insert n ex
  for (n, ex) in exports do
    -- The C emitter writes a stored export name into the C file verbatim, and an entry added
    -- by hand (not through `@[export]`, whose parser checks it) need not be an identifier.
    let simple := match ex with
      | .str .anonymous s => isCIdent s
      | _ => false
    unless simple do
      fail s!"`{n}` has the export name `{ex}`, which is not a single canonical C identifier"
    if containsPrefix ex.toString then
      -- Only the generated fallback wrapper of a routine `x` of this module, exported as `x`'s
      -- fallback symbol; `x` is checked to be an in-place routine below.
      match n with
      | .str x "_asm_fallback" =>
        unless ex.toString == Manifest.fallbackSymbolFor x do
          fail s!"`{n}` is exported as `{ex}`, but the fallback wrapper of `{x}` must be \
            exported as `{Manifest.fallbackSymbolFor x}`"
        wrappers := wrappers.insert x
      | _ => fail s!"`{n}` is exported as `{ex}`, which uses the reserved prefix `{prefix_}`"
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
  for x in sorted wrappers do
    unless c.contains x do
      fail s!"`{Manifest.wrapperFor x}` is exported as `{Manifest.fallbackSymbolFor x}`, but `{x}` \
        has no certificate"
  (sorted c).mapM fun x => checkRoutine env clean mod (wrappers.contains x) x

def Routine.toJson (r : Routine) : Except String Json := do
  return .mkObj <| [("decl", Manifest.encName r.decl), ("symbol", r.symbol),
    ("certificate", Manifest.encName r.certificate), ("typeHash", toString r.typeHash),
    ("expected", ← r.expected.toJson), ("source", r.manifest.source),
    ("asFlags", Lean.toJson (Emit.asFlagsFor r.expected.caps)),
    ("cPrototype", r.cPrototype),
    ("inputs", .arr (r.manifest.inputs.map Manifest.Input.toJson))] ++
    (r.wrapper.map fun (w, p) => [("wrapper", Json.mkObj [("decl", Manifest.encName w),
      ("cPrototype", p)])]).getD []

def run (reqFile : System.FilePath) (out : System.FilePath) : ExceptT String IO Unit := do
  let req ← match Json.parse (← IO.FS.readFile reqFile) >>= Request.fromJson with
    | .ok r => pure r
    | .error e => fail s!"cannot read the request {reqFile}: {e}"
  let (arts, digests) ← checkParts req
  let t0 ← IO.monoMsNow
  -- Only the toolchain's own modules are found through the search path; every other module comes
  -- from the parts in the request.
  searchPathRef.set [req.sysroot / "lib" / "lean"]
  let audited := req.modules.filter (·.audit)
  let env ← match ← (importModules (audited.map ({ module := ·.name })) {} (loadExts := false)
      (arts := arts)).toBaseIO with
    | .ok env => pure env
    | .error e =>
      fail s!"the library's modules cannot be imported from exactly the parts in the request \
        (every imported module outside the toolchain must be listed): {e}"
  let sysLib ← IO.FS.realPath (req.sysroot / "lib" / "lean")
  for m in env.header.moduleNames do
    unless arts.contains m do
      -- A module that is not in the request must be the toolchain's.
      let f ← IO.FS.realPath (← findOLean m)
      unless f.toString.startsWith (sysLib.toString ++ "/") do
        fail s!"module `{m}` is imported from {f}, which is neither in the request nor the \
          toolchain's"
  let t1 ← IO.monoMsNow
  let mut perModule : Array (Name × Array Routine) := #[]
  let mut symbols : Std.HashMap String Name := {}
  let clean ← IO.mkRef {}
  -- Every module outside the toolchain that the library imports is checked as its own modules
  -- are (the extern and export scans, the set relations and each routine), so that a reserved
  -- symbol or an inline pattern in an imported module of a library without the facet is caught
  -- too; only the library's own modules get records.
  let mut nRoutines := 0
  for m in req.modules do
    let rs ← checkModule env clean m.name
    for r in rs do
      if let some other := symbols[r.symbol]? then
        fail s!"the symbol `{r.symbol}` is defined by both `{other}` and `{r.decl}`"
      symbols := symbols.insert r.symbol r.decl
    if m.audit then
      perModule := perModule.push (m.name, rs)
      nRoutines := nRoutines + rs.size
  let t2 ← IO.monoMsNow
  IO.FS.createDirAll (out / "modules")
  let mut inventory := #[]
  let mut records := #[]
  for (mod, rs) in perModule do
    let routines ← match rs.mapM Routine.toJson with
      | .ok j => pure j
      | .error e => fail s!"cannot encode the records of `{mod}`: {e}"
    let record := Json.mkObj [("schema", "asm_extern.module-records"), ("version", (2 : Nat)),
      ("module", Manifest.encName mod), ("asFlags", Lean.toJson (Emit.asFlagsFor [])),
      ("routines", .arr routines)]
    let text := record.compress ++ "\n"
    IO.FS.writeFile (out / "modules" / s!"{mod}.json") text
    -- The facet uses a module's records only if their digest is the one listed here.
    records := records.push <| Json.mkObj [("module", Manifest.encName mod),
      ("sha256", Sha256.ofString text)]
    for r in rs do
      inventory := inventory.push <| Json.mkObj [("module", Manifest.encName mod),
        ("decl", Manifest.encName r.decl), ("symbol", r.symbol),
        ("certificate", Manifest.encName r.certificate), ("typeHash", toString r.typeHash)]
  let inv := Json.mkObj [("schema", "asm_extern.inventory"), ("version", (1 : Nat)),
    ("library", req.library), ("configuration", req.configuration),
    ("records", .arr records), ("routines", .arr inventory),
    ("imports", .arr (digests.map fun (m, f, d) =>
      Json.mkObj [("module", Manifest.encName m), ("path", f), ("sha256", d)]))]
  IO.FS.writeFile (out / "inventory.json") (inv.pretty ++ "\n")
  IO.FS.writeFile (out / "timing.json") <| (Json.mkObj [("modules", audited.size),
    ("imported", req.modules.size),
    ("routines", nRoutines), ("importMs", t1 - t0), ("checkMs", t2 - t1)]).compress ++ "\n"
  IO.println s!"asm_extern_read: {req.library}: {audited.size} module(s), {nRoutines} \
    routine(s); import {t1 - t0} ms, checks {t2 - t1} ms"

end AsmExtern.Read

def main (args : List String) : IO UInt32 := do
  let [req, out] := args | do
    IO.eprintln "usage: asm_extern_read <request.json> <out-dir>"
    return 2
  match ← (AsmExtern.Read.run req out).run with
  | .ok () => return 0
  | .error e => IO.eprintln e; return 1
