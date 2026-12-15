/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Lean.Util.Path
import Lean.Compiler.ExternAttr
import Lean.Compiler.NameMangling
import Kraken.X64.PrintATT
import AsmExtern.Manifest
import AsmExtern.Freeze
import Challenge.Contract
import Challenge.ContractReal
import ChallengeFixture

/-!
# `lake exe check`: the checker of example 3

```
lake exe check [--fixture] [--base REV] [--solution DIR] [--tier rsqrt|cbrt]
```

run in `Challenge/`, the package of example 3. It builds a fresh environment in the repository's
`.lake/check/`: the repository at the commit `REV` (default `HEAD`), as `git archive` gives it,
with the dependency checkouts of the package (those of `mathlib/.lake/packages` that the commit's
`Challenge/lake-manifest.json` pins; each must be at the pinned revision, with no tracked file
changed), and only the two solution files copied in, `Challenge/RSqrt/Fast.lean` and
`Challenge/Cbrt/Exact.lean` from `DIR` (default: this repository). With `--fixture` they are the
completed fixture of `tests/challenge/` instead, checked against its relaxed statements. Nothing
else of the working tree is used, so the library, the contracts and this checker are those of
`REV`.

With `--tier rsqrt` (or `--tier cbrt`) only that tier is checked: only its solution file is copied
in, and everything below concerns that routine alone, with the executable `challenge_main_rsqrt`
(or `challenge_main_cbrt`), which calls it only. The other setup file is left as `REV` has it and is
not built, so its `sorry`s do not matter. Without `--tier`, both tiers are checked.

In that environment it builds `challenge_main` and runs `check --inspect` (this file, built
there), which imports the solution modules and confirms that:
- each theorem states exactly its statement, over the frozen contracts of the form in use
  (`form`): `ChallengeReal.Accurate` and `ChallengeReal.ieeeCbrt` of `Challenge.ContractReal`
  over the reals, or `Challenge.Accurate` and `Challenge.ieeeCbrt` of `Challenge.Contract` in exact
  rational arithmetic; and `Challenge.Frugal` in both. The setup files state these contracts
  themselves (`Accurate`, `Frugal`, `cubeRoot`, `ieeeCbrt`; `inlineContracts`), and each that a
  statement uses must be a definition equal to its frozen copy (`checkContracts`); a solution may
  also use the frozen definitions directly;
- the theorems are about the very declaration, literal program, entry and symbol that
  `@[asm_extern]` registered: the manifest and certificate of `rsqrt` and `cbrt` name them, and
  the kernel finds `rsqrt_prog` and `cbrt_prog` equal to the certified literals;
- every theorem, spec and certificate depends only on `propext`, `Classical.choice` and
  `Quot.sound` (as `#print axioms` shows them);
- `cbrt` has no call, and at most 1 KiB of data.

It then runs the linked-image check on `challenge_main`, which calls both routines, checks that
both are in the image with at most 4 KiB of code for `cbrt`, and runs the checked image. It prints
a short report: per routine, the instruction count, the data and code bytes, and, as information,
every instruction outside the `Frugal` rule.
-/

open Lean AsmExtern

namespace Challenge.Check

/-! ## What is checked -/

/-- A routine of the challenge. -/
structure Routine where
  decl : Name
  prototype : Name
  spec : Name
  prog : Name
  entry : String

def rsqrt : Routine := ⟨`rsqrt, `rsqrt_prototype, `rsqrt_spec, `rsqrt_prog, "rsqrt"⟩
def cbrt : Routine := ⟨`cbrt, `cbrt_prototype, `cbrt_spec, `cbrt_prog, "cbrt"⟩

/-- The two tiers of the challenge, each with its own setup file. -/
inductive Tier where
  | rsqrt
  | cbrt
  deriving DecidableEq

def Tier.all : List Tier := [.rsqrt, .cbrt]

def Tier.ofString? : String → Option Tier
  | "rsqrt" => some .rsqrt
  | "cbrt" => some .cbrt
  | _ => none

def Tier.name : Tier → String
  | .rsqrt => "rsqrt"
  | .cbrt => "cbrt"

def Tier.routine : Tier → Routine
  | .rsqrt => Check.rsqrt
  | .cbrt => Check.cbrt

/-- The solution module of the tier. -/
def Tier.module : Tier → Name
  | .rsqrt => `Challenge.RSqrt.Fast
  | .cbrt => `Challenge.Cbrt.Exact

/-- The executable that calls the routines of `tiers`: `challenge_main` for both. -/
def mainExe (tiers : List Tier) : String :=
  match tiers with
  | [t] => s!"challenge_main_{t.name}"
  | _ => "challenge_main"

/-- `c a`, for constants `c` and `a`. -/
def app (c a : Name) : Expr := mkApp (mkConst c) (mkConst a)

/-- `∀ x : Float32, f x = g x`. -/
def forallEq (f g : Name) : Expr :=
  .forallE `x (mkConst ``Float32)
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Float32) (.app (mkConst f) (.bvar 0))
      (.app (mkConst g) (.bvar 0))) .default

/-- The two forms of the contracts: over the reals, and in exact rational arithmetic. -/
inductive Form where
  | real
  | rational
  deriving DecidableEq

/-- The form the setup files state, and so the one checked. The other form's setup files are kept
in `docs/example3-real/` or `docs/example3-rational/`, for comparison. -/
def form : Form := .real

/-- The directory of the fixture's solution files for each form, in `tests/challenge/`. -/
def Form.fixtureDir : Form → String
  | .real => "real"
  | .rational => "rational"

/-- The theorems a solution of the tier must prove, with their statements. -/
def statements (fixture : Bool) (tier : Tier) : List (Name × Expr) :=
  match tier, fixture, form with
  | .rsqrt, true, .real =>
    [(`rsqrt_accurate, app ``ChallengeFixture.AccurateRelaxedReal `rsqrt),
     (`rsqrt_frugal, app ``Challenge.Frugal `rsqrt_prog)]
  | .rsqrt, true, .rational =>
    [(`rsqrt_accurate, app ``ChallengeFixture.AccurateRelaxed `rsqrt),
     (`rsqrt_frugal, app ``Challenge.Frugal `rsqrt_prog)]
  | .rsqrt, false, .real =>
    [(`rsqrt_accurate, app ``ChallengeReal.Accurate `rsqrt),
     (`rsqrt_frugal, app ``Challenge.Frugal `rsqrt_prog)]
  | .rsqrt, false, .rational =>
    [(`rsqrt_accurate, app ``Challenge.Accurate `rsqrt),
     (`rsqrt_frugal, app ``Challenge.Frugal `rsqrt_prog)]
  | .cbrt, true, .real => [(`cbrt_correct, app ``ChallengeFixture.CbrtRelaxedReal `cbrt)]
  | .cbrt, true, .rational => [(`cbrt_correct, app ``ChallengeFixture.CbrtRelaxed `cbrt)]
  | .cbrt, false, .real => [(`cbrt_correct, forallEq `cbrt ``ChallengeReal.ieeeCbrt)]
  | .cbrt, false, .rational => [(`cbrt_correct, forallEq `cbrt ``Challenge.ieeeCbrt)]

/-- The contracts that a setup file states, by their names there, with the frozen definition each
must equal: those of the form in use. -/
def inlineContracts : List (Name × Name) :=
  match form with
  | .real => [(`Accurate, ``ChallengeReal.Accurate), (`Frugal, ``Challenge.Frugal),
      (`cubeRoot, ``ChallengeReal.cubeRoot), (`ieeeCbrt, ``ChallengeReal.ieeeCbrt)]
  | .rational => [(`ε, ``Challenge.ε), (`Accurate, ``Challenge.Accurate),
      (`Frugal, ``Challenge.Frugal), (`ieeeCbrt, ``Challenge.ieeeCbrt)]

/-- The solution file of the tier, and where the fixture keeps its version. -/
def Tier.files : Tier → String × String
  | .rsqrt => ("Challenge/RSqrt/Fast.lean", s!"tests/challenge/{form.fixtureDir}/RSqrt/Fast.lean")
  | .cbrt => ("Challenge/Cbrt/Exact.lean", s!"tests/challenge/{form.fixtureDir}/Cbrt/Exact.lean")

/-- The resource rules of `cbrt`. -/
def maxDataBytes : Nat := 1024
def maxCodeBytes : Nat := 4096

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-! ## The inspection, in the fresh environment -/

abbrev CheckM := ExceptT String IO

/-- The axioms in the dependency closure of `root`, as `#print axioms` gives them. -/
def axiomsOf (env : Environment) (root : Name) : CheckM (List Name) := do
  let mut todo := [root]
  let mut seen : NameHashSet := {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw s!"unknown constant `{n}` in the closure of `{root}`"
    if ci matches .axiomInfo _ then axioms := axioms.push n
    let more := match ci with
      | .inductInfo i => i.ctors ++ i.all
      | .ctorInfo c => [c.induct]
      | .recInfo r => r.all
      | _ => []
    todo := more ++ ci.getUsedConstantsAsSet.toList ++ todo
  return (axioms.qsort (·.toString < ·.toString)).toList

def checkAxioms (env : Environment) (n : Name) : CheckM Unit := do
  let axioms ← axiomsOf env n
  IO.println s!"  '{n}' depends on axioms: {axioms}"
  for a in axioms do
    unless standardAxioms.contains a do
      throw s!"`{n}` depends on the axiom `{a}`; only {standardAxioms} are allowed"

/-- `e` with each contract of `inlineContracts` named as its frozen definition. -/
def frozenNames (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (inlineContracts.lookup n).map (mkConst · us)
    | _ => none

/-- Check that the contracts of `inlineContracts` that `e` uses, as the setup file states them,
are their frozen definitions: definitions whose type and value are those of the frozen ones
(syntactically, once the contracts they use are named as theirs, which are checked in turn; or
else definitionally, by the kernel). `done` holds those already checked. -/
partial def checkContracts (env : Environment) (e : Expr) (done : NameSet := {}) :
    CheckM NameSet := do
  let mut done := done
  for n in e.getUsedConstants do
    let some frozen := inlineContracts.lookup n | continue
    if done.contains n then continue
    done := done.insert n
    let (some (.defnInfo d), some (.defnInfo f)) := (env.find? n, env.find? frozen)
      | throw s!"`{n}` must be a definition, equal to the frozen `{frozen}`"
    let same := d.levelParams == f.levelParams && frozenNames d.type == f.type &&
      frozenNames d.value == f.value
    unless same || Kernel.isDefEq env {} (mkConst n) (mkConst frozen) matches .ok true do
      throw s!"`{n}` is not the frozen `{frozen}`: the contracts must not be changed"
    done ← checkContracts env d.type done
    done ← checkContracts env d.value done
  return done

/-- What the inspection reports about a routine. -/
structure Info where
  symbol : String
  instructions : Nat
  dataBytes : Nat
  outsideFrugal : List String

/-- Check the registration of `r` and return its certified literal. -/
def checkRoutine (env : Environment) (r : Routine) : CheckM (Program × String) := do
  -- The manifest that `@[asm_extern]` stored.
  let some (.defnInfo { value := .lit (.strVal text), .. }) := env.find? (r.decl ++ `_asm_manifest)
    | throw s!"`{r.decl}` is not registered by `@[asm_extern]` (no manifest)"
  let m ← match Manifest.Manifest.parse text with
    | .ok m => pure m
    | .error e => throw s!"the manifest of `{r.decl}` cannot be read: {e}"
  let symbol := r.decl.mangle "asm_extern_"
  unless m.decl == r.decl && m.prototype == r.prototype && m.spec == r.spec &&
      m.entry == r.entry && m.symbol == symbol && m.certificate == r.decl ++ `_asm_verified &&
      m.profile == .float do
    throw s!"`@[asm_extern]` registered `{m.decl}` with prototype `{m.prototype}`, spec \
      `{m.spec}`, entry \"{m.entry}\", symbol `{m.symbol}` and profile {m.profile.name}; expected \
      `{r.decl}`, `{r.prototype}`, `{r.spec}`, \"{r.entry}\", `{symbol}` and float-v1"
  -- The extern registration that callers use.
  unless getExternNameFor env `c r.decl == some symbol do
    throw s!"`{r.decl}` is not implemented by the symbol `{symbol}`"
  -- The certificate: `CertifiedFloat lit "entry" decl stack stackArgs`.
  let some (.thmInfo cert) := env.find? m.certificate
    | throw s!"the certificate `{m.certificate}` is not a theorem"
  let args := cert.type.getAppArgs
  unless cert.type.isAppOfArity ``CertifiedFloat 7 && args[3]! == mkStrLit r.entry &&
      args[4]! == mkConst r.decl do
    throw s!"the certificate `{m.certificate}` is not about `{r.decl}` with entry \"{r.entry}\""
  let lit := args[2]!
  let program ← match unreifyProgram lit with
    | .ok p => pure p
    | .error e => throw s!"cannot read the literal of `{m.certificate}`: {e}"
  unless decide (program = m.program) do
    throw s!"the manifest of `{r.decl}` records another program than its certificate"
  -- The spec is about the program constant, the entry and the prototype.
  let some spec := env.find? r.spec | throw s!"unknown spec `{r.spec}`"
  let sargs := spec.type.getAppArgs
  unless spec.type.isAppOfArity ``ImplementsFloat 7 && sargs[2]! == mkConst r.prog &&
      sargs[3]! == mkStrLit r.entry && sargs[4]! == mkConst r.prototype do
    throw s!"`{r.spec}` does not state `ImplementsFloat {r.prog} \"{r.entry}\" {r.prototype}`"
  -- The kernel: the program constant is the certified literal.
  match Kernel.isDefEq env {} (mkConst r.prog) lit with
  | .ok true => pure ()
  | _ => throw s!"the kernel does not find `{r.prog}` equal to the literal that `@[asm_extern]` \
      certified"
  checkAxioms env r.spec
  checkAxioms env m.certificate
  return (program, symbol)

def info (program : Program) (symbol : String) : Info :=
  let instrs := instructions program
  { symbol, instructions := instrs.length, dataBytes := (dataBytes program).length
    outsideFrugal := (instrs.filter (frugalInstr · == false)).map Kraken.X64.ATT.instr }

def Info.toJson (i : Info) : Json :=
  .mkObj [("symbol", i.symbol), ("instructions", i.instructions), ("dataBytes", i.dataBytes),
    ("outsideFrugal", Lean.toJson i.outsideFrugal)]

/-- `check --inspect`: run under `lake env` in the fresh environment; writes `report.json`. -/
def inspect (fixture : Bool) (tiers : List Tier) (report : System.FilePath) : CheckM Unit := do
  initSearchPath (← findSysroot)
  -- The frozen contracts too, which a setup file need not import.
  let env ← importModules (#[`Challenge.Contract, `Challenge.ContractReal].map ({ module := · }) ++
    tiers.toArray.map ({ module := ·.module })) {} (loadExts := false)
  IO.println "check: statements"
  for (thm, type) in tiers.flatMap (statements fixture) do
    let some (.thmInfo ci) := env.find? thm | throw s!"`{thm}` is not a theorem"
    -- A contract that the setup file states (`Accurate`, …) must be the frozen one.
    discard <| checkContracts env ci.type
    unless frozenNames ci.type == type do
      throw s!"`{thm}` states\n  {ci.type}\nbut must state\n  {type}"
    checkAxioms env thm
  IO.println "check: registrations"
  let mut infos := #[]
  for r in tiers.map Tier.routine do
    let (program, symbol) ← checkRoutine env r
    infos := infos.push (info program symbol)
    if r.decl == cbrt.decl then
      if (instructions program).any (· matches .regular _ _ (.call _)) then
        throw "`cbrt` has a call"
      unless (dataBytes program).length ≤ maxDataBytes do
        throw s!"`cbrt` has {(dataBytes program).length} bytes of data; at most {maxDataBytes} \
          are allowed"
  IO.FS.writeFile report ((Json.arr (infos.map Info.toJson)).pretty ++ "\n")

/-! ## The driver -/

/-- The variables that `lake exe` sets for this process, which must not leak into the fresh
environment's own `lake` runs. -/
def lakeVars : Array String :=
  #["LAKE", "LAKE_HOME", "LAKE_OVERRIDE_LEAN", "LEAN", "LEAN_SYSROOT", "LEAN_AR", "LEAN_CC",
    "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH"]

/-- Run `cmd args` in `cwd`; on failure, show the end of its output. -/
def run (cmd : String) (args : Array String) (cwd : System.FilePath) : CheckM String := do
  let out ← IO.Process.output { cmd, args, cwd, env := lakeVars.map (·, none) }
  unless out.exitCode == 0 do
    let lines := (out.stdout ++ out.stderr).splitOn "\n"
    throw s!"`{cmd} {" ".intercalate args.toList}` failed in {cwd}:\n\
      {"\n".intercalate (lines.drop (lines.length - 60))}"
  return out.stdout

/-- Where the package of example 3 keeps its dependency checkouts, relative to the repository
(its `packagesDir`). -/
def packagesDir : System.FilePath := "mathlib" / ".lake" / "packages"

/-- The fresh environment: the commit `base`, its pinned dependencies, the solution files. -/
def prepare (repo env : System.FilePath) (base : String) (solution : System.FilePath)
    (fixture : Bool) (tiers : List Tier) : CheckM Unit := do
  if ← env.pathExists then IO.FS.removeDirAll env
  IO.FS.createDirAll env
  discard <| run "sh" #["-c", "git -C \"$1\" archive \"$2\" | tar -x -C \"$3\"", "sh",
    repo.toString, base, env.toString] repo
  -- The dependency checkouts, at the revisions the commit pins. The `path` dependencies
  -- (`asm_extern_mathlib`, `asm_extern`) are part of the archive.
  let manifestFile := env / "Challenge" / "lake-manifest.json"
  let manifest ← match Json.parse (← IO.FS.readFile manifestFile) with
    | .ok j => pure j
    | .error e => throw s!"cannot read Challenge/lake-manifest.json: {e}"
  let some (.arr pkgs) := (manifest.getObjVal? "packages").toOption
    | throw "Challenge/lake-manifest.json has no packages"
  IO.FS.createDirAll (env / packagesDir)
  for p in pkgs do
    if (p.getObjValAs? String "type").toOption == some "path" then continue
    let (.ok name, .ok rev) := (p.getObjValAs? String "name", p.getObjValAs? String "rev")
      | throw s!"bad package entry {p.compress}"
    let src := repo / packagesDir / name
    let head := (← run "git" #["-C", src.toString, "rev-parse", "HEAD"] repo).trimAscii.toString
    unless head == rev do
      throw s!"the dependency `{name}` is at {head}, but `{base}` pins {rev}"
    let changed ← run "git" #["-C", src.toString, "status", "--porcelain", "--untracked-files=no"]
      repo
    unless changed.isEmpty do throw s!"the dependency `{name}` has changed files:\n{changed}"
    -- A reflink copy where the file system supports it: Mathlib's build is several GB.
    discard <| run "cp" #["-a", "--reflink=auto", src.toString, (env / packagesDir).toString] repo
  -- Only the solution files of the tiers checked.
  for (dest, fixtureSrc) in tiers.map Tier.files do
    let src := if fixture then repo / fixtureSrc else solution / dest
    IO.FS.writeFile (env / dest) (← IO.FS.readFile src)

def driver (fixture : Bool) (base : String) (solution? : Option System.FilePath)
    (tiers : List Tier) : CheckM Unit := do
  let repo : System.FilePath :=
    (← run "git" #["rev-parse", "--show-toplevel"] ".").trimAscii.toString
  let root := repo / ".lake" / "check"
  let env := root / "Challenge"
  let solution := solution?.getD repo
  let exe := mainExe tiers
  IO.println s!"check: preparing {root} from `{base}`{if fixture then " (the fixture)" else ""}, \
    tiers: {", ".intercalate (tiers.map Tier.name)}"
  prepare repo root base solution fixture tiers
  IO.println s!"check: building (lake build {exe} check, in Challenge/)"
  discard <| run "lake" #["build", exe, "check"] env
  let report := root / "report.json"
  let out ← run "lake" (#["env", ".lake/build/bin/check", "--inspect", report.toString] ++
    (if fixture then #["--fixture"] else #[]) ++
    (tiers.toArray.flatMap fun t => #["--tier", t.name])) env
  IO.print out
  IO.println s!"check: linked-image check (lake run asm_extern_imagecheck {exe})"
  discard <| run "lake" #["run", "asm_extern_imagecheck", exe] env
  let dir := env / ".lake" / "build" / "asm_extern" / "image" / "exe" / "asm_extern_challenge" /
    exe
  let image ← match Json.parse (← IO.FS.readFile (dir / "image.json")) with
    | .ok j => pure j
    | .error e => throw s!"cannot read the image record: {e}"
  unless (image.getObjValAs? String "status").toOption == some "image-checked" do
    throw s!"the image is not image-checked: {image.getObjVal? "status" |>.toOption}"
  let some (.arr routines) := (image.getObjVal? "routines").toOption
    | throw "the image record lists no routines"
  IO.print (← run (dir / "elf" / exe).toString #[] env)
  let some (.arr infos) := (Json.parse (← IO.FS.readFile report)).toOption
    | throw "cannot read the inspection report"
  IO.println "check: report"
  for i in infos do
    let (.ok sym, .ok n, .ok data) := (i.getObjValAs? String "symbol",
        i.getObjValAs? Nat "instructions", i.getObjValAs? Nat "dataBytes")
      | throw "bad inspection report"
    let some size := routines.findSome? fun r =>
        if (r.getObjValAs? String "symbol").toOption == some sym then
          (r.getObjValAs? Nat "size").toOption
        else none
      | throw s!"`{sym}` is not in the linked image"
    let code := size - data
    if sym == cbrt.decl.mangle "asm_extern_" && code > maxCodeBytes then
      throw s!"`cbrt` has {code} bytes of code; at most {maxCodeBytes} are allowed"
    let outside := (i.getObjValAs? (List String) "outsideFrugal").toOption.getD []
    IO.println s!"  {sym}: {n} instructions, {data} data bytes, {code} code bytes"
    IO.println s!"    outside the Frugal rule: \
      {if outside.isEmpty then "none" else ", ".intercalate outside}"
  IO.println "check: passed"

def usage : String :=
  "usage: lake exe check [--fixture] [--base REV] [--solution DIR] [--tier rsqrt|cbrt]"

def main (args : List String) : IO UInt32 := do
  let mut fixture := false
  let mut base := "HEAD"
  let mut solution := none
  let mut inspectTo := none
  let mut named : List Tier := []
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--fixture" :: r => fixture := true; rest := r
    | "--base" :: b :: r => base := b; rest := r
    | "--solution" :: d :: r => solution := some (System.FilePath.mk d); rest := r
    | "--inspect" :: f :: r => inspectTo := some (System.FilePath.mk f); rest := r
    | "--tier" :: t :: r =>
      let some t := Tier.ofString? t | IO.eprintln usage; return 2
      named := named ++ [t]
      rest := r
    | _ => IO.eprintln usage; return 2
  -- Both tiers, in their order, unless `--tier` names some.
  let tiers := Tier.all.filter fun t => named.isEmpty || named.contains t
  let result ← match inspectTo with
    | some report => (inspect fixture tiers report).run
    | none => (driver fixture base solution tiers).run
  match result with
  | .ok () => return 0
  | .error e => IO.eprintln s!"check: FAILED: {e}"; return 1

end Challenge.Check

public def main (args : List String) : IO UInt32 := Challenge.Check.main args
