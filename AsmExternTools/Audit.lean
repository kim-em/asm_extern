/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern.Manifest
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Util.Path

/-!
# `asm_extern_audit`: the axiom and override audit of `scripts/audit.sh`

```
asm_extern_audit --sysroot DIR --parts FILE… [--require-certificates]
  (--library MODULE | --module MODULE)…
```

Run by `lake run asm_extern_audit`, which builds the modules and writes a module parts file
(`asm_extern.module-parts`) with the `.olean` parts of their build results and of those of every
module they import. Every module outside the toolchain at `--sysroot` is imported from exactly the
parts that a `--parts` file names (with Lake's artifact cache, files of the cache, not of the
packages' build directories); only the toolchain's modules are found through the search path, and
`LEAN_PATH` plays no part. The modules are imported together, except executable roots (which each
declare `main`), each imported on its own; at the private level, so theorem bodies are visible.
For every module:

- every certificate `X._asm_verified` that the module declares, and every spec that a manifest
  `X._asm_manifest` of the module names (with the certificate it names), is audited: the axioms of
  its dependency closure, walked in the imported environment, must be among `propext`,
  `Classical.choice` and `Quot.sound`. This is `#print axioms` for each of them, and the result is
  printed. The axioms of a constant's closure are computed once per imported environment and kept
  for the rest of that environment's audit, so a constant shared by several closures is walked
  once; nothing is kept from one environment to the next, nor across runs;
- for a `--library` module, in addition, every theorem it declares is audited in the same way, and
  no declaration of the module may carry `@[extern]` or `@[implemented_by]`, except a routine
  of the attribute's own output (an `asm_extern_` registration with a manifest beside it) and the
  overrides that Lean generates (`generatedOverride`).

With `--require-certificates`, the run fails if it finds no certificate at all, so that a broken
module list cannot pass by auditing nothing. Every failure is reported, and the exit code is 1 if
there was any.
-/

open Lean

namespace AsmExtern.Audit

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants a constant depends on: those of its type and value, and the members of its
inductive family (as `#print axioms` and the reader walk them). -/
def deps (ci : ConstantInfo) : List Name :=
  let used := ci.getUsedConstantsAsSet.toList
  match ci with
  | .inductInfo i => i.ctors ++ i.all ++ used
  | .ctorInfo c => c.induct :: used
  | .recInfo r => r.all ++ used
  | _ => used

/-- The axioms of the dependency closures of the constants walked so far in one environment,
each sorted by name. -/
abbrev Memo := Std.HashMap Name (Array Name)

/-- The axioms in the dependency closure of `root`, walked in `env`, sorted by name, and `memo`
with an entry for every constant walked. A constant's axioms are itself, if it is an axiom, and
those of the constants it depends on. Constants that depend on each other (an inductive type, its
constructors and its recursor) form a strongly connected component of the dependency graph, and
all its members have the same axioms: the components are found by Tarjan's algorithm, with an
explicit stack, and each gets its entry when it is complete, after every component it depends
on. -/
def closureAxioms (env : Environment) (memo : Memo) (root : Name) :
    Except String (Array Name × Memo) := do
  if let some axioms := memo[root]? then return (axioms, memo)
  let find (n : Name) : Except String ConstantInfo :=
    match env.find? n with
    | some ci => pure ci
    | none => throw s!"unknown constant `{n}` in the closure of `{root}`"
  let mut memo := memo
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : NameHashSet := {}
  let mut stack : Array Name := #[root]
  -- The walk: each constant being visited, with the dependencies still to visit.
  let mut calls : Array (Name × List Name) := #[(root, deps (← find root))]
  index := index.insert root 0
  low := low.insert root 0
  onStack := onStack.insert root
  let mut next := 1
  while h : 0 < calls.size do
    let (v, todo) := calls[calls.size - 1]
    match todo with
    | w :: rest =>
      calls := calls.pop.push (v, rest)
      if memo.contains w then continue
      if let some iw := index[w]? then
        -- Visited and not complete: in the component being built.
        if onStack.contains w then low := low.insert v (min low[v]! iw)
        continue
      let ci ← find w
      index := index.insert w next
      low := low.insert w next
      next := next + 1
      stack := stack.push w
      onStack := onStack.insert w
      calls := calls.push (w, deps ci)
    | [] =>
      calls := calls.pop
      if let some (u, _) := calls.back? then low := low.insert u (min low[u]! low[v]!)
      if low[v]! == index[v]! then
        -- `v` and the constants above it on `stack` are a complete component: every dependency
        -- outside it has its entry.
        let mut members := #[]
        repeat
          let w := stack.back!
          stack := stack.pop
          onStack := onStack.erase w
          members := members.push w
          if w == v then break
        let mut axioms : NameHashSet := {}
        for w in members do
          let ci ← find w
          if ci matches .axiomInfo _ then axioms := axioms.insert w
          for d in deps ci do
            for a in memo.getD d #[] do axioms := axioms.insert a
        let sorted := axioms.toArray.qsort (·.toString < ·.toString)
        for w in members do memo := memo.insert w sorted
  return (memo[root]!, memo)

structure State where
  /-- The axioms of the closures walked in the current environment (`closureAxioms`). -/
  memo : Memo := {}
  failures : Array String := #[]
  certificates : Nat := 0
  specs : Nat := 0
  theorems : Nat := 0

abbrev AuditM := StateT State IO

def failure (msg : String) : AuditM Unit := do
  IO.eprintln s!"asm_extern_audit: error: {msg}"
  modify fun s => { s with failures := s.failures.push msg }

/-- Audit the axioms of `n`. When `verbose` is set, its axioms are printed (`#print axioms`). -/
def auditAxioms (env : Environment) (what : String) (n : Name) (verbose : Bool) : AuditM Unit := do
  match closureAxioms env (← get).memo n with
  | .error e => failure e
  | .ok (axioms, memo) =>
    modify fun st => { st with memo }
    let bad := axioms.filter (!standardAxioms.contains ·)
    if verbose then
      IO.println s!"  {what} {n}: axioms {axioms.toList}"
    unless bad.isEmpty do
      failure s!"the {what} `{n}` depends on the axiom(s) {bad.toList}; only {standardAxioms} \
        are allowed"

/-- Whether `n` is a routine of the attribute's own output: every extern entry is a `standard`
entry with the reserved prefix, and the manifest `n._asm_manifest` is beside it. -/
def attributeOutput (env : Environment) (n : Name) : Bool :=
  (env.find? (n ++ `_asm_manifest)).isSome &&
  match getExternAttrData? env n with
  | some data => data.entries.all fun
    | .standard _ s => s.startsWith "asm_extern_"
    | _ => false
  | none => true

/-- Whether `@[implemented_by impl]` on `n` is one that Lean generates, not one written in source:
- `T.ctorIdx`, implemented by `T.ctorIdx._impl` (for every inductive type `T`);
- `….unsafe_impl_N`, implemented by `….unsafe_M`, from an `unsafe` term (`Lean.Elab.elabUnsafe`).
The `override` source check of `scripts/audit.sh` rules out writing either by hand. -/
def generatedOverride (n impl : Name) : Bool :=
  match n, impl with
  | .str _ "ctorIdx", _ => impl == n ++ `_impl
  | .str p s, .str q t => p == q && s.startsWith "unsafe_impl_" && t.startsWith "unsafe_" &&
      !t.startsWith "unsafe_impl_"
  | _, _ => false

/-- Audit the declarations of `mod`, in `env`, which imports it. -/
def auditModule (env : Environment) (mod : Name) (library : Bool) : AuditM Unit := do
  let some idx := env.getModuleIdx? mod | failure s!"module `{mod}` was not imported"; return
  let some data := env.header.moduleData[idx.toNat]? | failure s!"module `{mod}` has no data"; return
  let names := data.constNames.qsort (·.toString < ·.toString)
  IO.println s!"{mod}{if library then " (library)" else ""}:"
  let before ← get
  for n in names do
    if let .str p s := n then
      if s == "_asm_verified" then
        auditAxioms env "certificate" n true
        modify fun st => { st with certificates := st.certificates + 1 }
      if s == "_asm_manifest" then
        match env.find? n with
        | some (.defnInfo { value := .lit (.strVal text), .. }) =>
          match Manifest.Manifest.parse text with
          | .ok m =>
            auditAxioms env "spec" m.spec true
            modify fun st => { st with specs := st.specs + 1 }
            unless m.certificate == p ++ `_asm_verified do
              failure s!"the manifest `{n}` names the certificate `{m.certificate}`"
          | .error e => failure s!"the manifest `{n}` cannot be read: {e}"
        | _ => failure s!"the manifest `{n}` is not a string literal definition"
    if library then
      if let some (.thmInfo _) := env.find? n then
        auditAxioms env "theorem" n false
        modify fun st => { st with theorems := st.theorems + 1 }
      if isExtern env n && !attributeOutput env n then
        failure s!"the library declaration `{n}` (module `{mod}`) has `@[extern]`"
      if let some impl := Compiler.getImplementedBy? env n then
        unless generatedOverride n impl do
          failure s!"the library declaration `{n}` (module `{mod}`) has `@[implemented_by {impl}]`"
  let after ← get
  IO.println s!"  {after.certificates - before.certificates} certificate(s), \
    {after.specs - before.specs} spec(s){if library then
      s!", {after.theorems - before.theorems} theorem(s)" else ""} audited"

/-- The `.olean` parts of each module that the module parts file `file` names
(`asm_extern.module-parts`, version 1, which `lake run asm_extern_audit` writes from Lake's build
results), in the order `importModules` expects. Decoding is strict. -/
def readParts (file : System.FilePath) : IO (Array (Name × Array System.FilePath)) := do
  let text ← IO.FS.readFile file
  let r : Except String _ := do
    let f ← Manifest.fields "a module parts file" (← Json.parse text) ["schema", "version", "modules"]
    unless (← Manifest.str "schema" (f "schema")) == "asm_extern.module-parts" do
      throw "not a module parts file"
    unless (← Manifest.natField "version" (f "version")) == 1 do
      throw "the module parts file is not version 1"
    (← Manifest.arrField "modules" (f "modules")).mapM fun m => do
      let g ← Manifest.fields "a module" m ["module", "parts"]
      let parts ← (← Manifest.arrField "parts" (g "parts")).mapM fun p => do
        let h ← Manifest.fields "a part" p ["kind", "path"]
        return System.FilePath.mk (← Manifest.str "path" (h "path"))
      return (← Manifest.decName (g "module"), parts)
  IO.ofExcept (r.mapError (s!"the module parts file {file}: " ++ ·))

def usage : String :=
  "usage: asm_extern_audit --sysroot DIR --parts FILE… [--require-certificates] \
    (--library MODULE | --module MODULE)…"

def main (args : List String) : IO UInt32 := do
  let mut mods : Array (Name × Bool) := #[]
  let mut requireCerts := false
  let mut sysroot? : Option System.FilePath := none
  let mut partsFiles : Array System.FilePath := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--require-certificates" :: r => requireCerts := true; rest := r
    | "--sysroot" :: d :: r => sysroot? := some d; rest := r
    | "--parts" :: f :: r => partsFiles := partsFiles.push f; rest := r
    | "--library" :: m :: r => mods := mods.push (m.toName, true); rest := r
    | "--module" :: m :: r => mods := mods.push (m.toName, false); rest := r
    | _ => IO.eprintln usage; return 2
  let some sysroot := sysroot? | IO.eprintln usage; return 2
  if mods.isEmpty || partsFiles.isEmpty then IO.eprintln usage; return 2
  -- Every module outside the toolchain is imported from exactly the parts the files name; only
  -- the toolchain's modules are found through the search path.
  let mut parts : Std.HashMap Name (Array System.FilePath) := {}
  for f in partsFiles do
    for (m, ps) in ← readParts f do
      if let some ps' := parts[m]? then
        unless ps' == ps do
          IO.eprintln s!"asm_extern_audit: error: the module `{m}` is given with different parts \
            ({ps'.toList} and {ps.toList})"
          return 1
      parts := parts.insert m ps
  let arts : NameMap ImportArtifacts :=
    parts.fold (init := {}) fun a m ps => a.insert m (.ofArrays #[ps])
  searchPathRef.set [← getLibDir sysroot]
  -- Executable roots each declare `main`, so they cannot share an environment: each is imported
  -- on its own, and all other modules together.
  let mut alone := #[]
  let mut batch := #[]
  for (m, lib) in mods do
    let some olean := parts[m]?.bind (·[0]?)
      | IO.eprintln s!"asm_extern_audit: error: no module parts file gives the parts of `{m}`"
        return 1
    -- The region is freed at once: left mapped, it would hold the address at which the import
    -- below maps the same file, which would then read it into memory instead.
    let isRoot ← try
        let (data, region) ← readModuleData olean
        let isRoot := data.constNames.contains `main
        unsafe region.free
        pure isRoot
      catch _ => pure false
    if isRoot then alone := alone.push #[(m, lib)] else batch := batch.push (m, lib)
  let groups := (if batch.isEmpty then #[] else #[batch]) ++ alone
  -- Each environment's regions are freed when its group is audited. Otherwise every later import,
  -- which maps the same files of the toolchain, finds their addresses taken and reads them into
  -- memory: about 2 GB per group, and there is one group per executable root.
  let st ← groups.foldlM (init := ({} : State)) fun (st : State) (group : Array (Name × Bool)) => do
    try
      let env ← importModules (group.map ({ module := ·.1 })) {} (loadExts := false) (arts := arts)
      try
        -- The memo is of this environment only, and is dropped before its regions are freed.
        let ((), st) ← (group.forM fun (m, lib) => auditModule env m lib).run { st with memo := {} }
        return { st with memo := {} }
      finally unsafe env.freeRegions
    catch e =>
      let msg := s!"cannot import {group.toList.map (·.1)}: {e}"
      IO.eprintln s!"asm_extern_audit: error: {msg}"
      return { st with failures := st.failures.push msg }
  if requireCerts && st.certificates == 0 then
    IO.eprintln "asm_extern_audit: error: no certificate was found in the given modules"
    return 1
  IO.println s!"asm_extern_audit: {mods.size} module(s); {st.certificates} certificate(s), \
    {st.specs} spec(s) and {st.theorems} library theorem(s) audited; {st.failures.size} failure(s)"
  return if st.failures.isEmpty then 0 else 1

end AsmExtern.Audit

def main (args : List String) : IO UInt32 := AsmExtern.Audit.main args
