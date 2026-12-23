/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Lean.Util.Path
import Lean.Compiler.ExternAttr
import Lean.Compiler.NameMangling
import AsmExtern.Manifest
import AsmExtern.Freeze
public import AsmExtern
public import MathlibFloat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# `lake exe check`: the checker of example 3

```
lake exe check [--fixture] [--base REV] [--solution DIR] [--tier rsqrt|cbrt | --each-tier]
```

run in `Challenge/`, the package of example 3. It builds a fresh environment in the repository's
`.lake/check/`: the repository at the commit `REV` (default `HEAD`), as `git archive` gives it,
with the dependency checkouts of the package (those of `mathlib/.lake/packages` that the commit's
`Challenge/lake-manifest.json` pins; each must be at the pinned revision, with no tracked file
changed), and only the two solution files copied in, `Challenge/RSqrt/Fast.lean` and
`Challenge/Cbrt/Exact.lean` from `DIR` (default: this repository). With `--fixture` they are the
completed fixture of `tests/challenge/` instead, checked against its relaxed statements. Nothing
else of the working tree is used, so the library, the frozen statements and this checker are those of
`REV`.

With `--tier rsqrt` (or `--tier cbrt`) only that tier is checked: only its solution file is copied
in, and everything below concerns that routine alone, with the executable `challenge_main_rsqrt`
(or `challenge_main_cbrt`), which calls it only. The other setup file is left as `REV` has it and is
not built, so its `sorry`s do not matter. Without `--tier`, both tiers are checked. With
`--each-tier`, each tier is checked alone, and then both, one after the other, each in an
environment of its own.

What no solution file affects (the library, the contracts and this checker, with the pinned
dependencies) is built once per invocation of `lake exe check`, in an environment of `REV` with no
solution file copied in; each check environment is then prepared afresh from `REV`, with only its
solution files copied in, and takes over the build state of that environment (not of another
check, nor any left from before), so that Lake rebuilds only what the solution files change. The
environment of the last check is left in `.lake/check/`.

In that environment it builds `challenge_main` and runs `check --inspect` (this file, built
there), which imports the solution modules and this file, and confirms that:
- each theorem states exactly its frozen statement (`Statement`, below), which the setup file
  writes out in full: the expression of its type is the frozen one, instantiated with the
  routine's declaration or program, or else the kernel finds the two definitionally equal. With
  `--fixture`, the accuracy and correctness statements are the relaxed ones of the fixture;
- the theorems are about the very declaration, literal program, entry and symbol that
  `@[asm_extern]` registered: the manifest and certificate of `rsqrt` and `cbrt` name them, and
  the kernel finds `rsqrt.prog` and `cbrt.prog` equal to the certified literals;
- every theorem, spec and certificate depends only on `propext`, `Classical.choice` and
  `Quot.sound` (as `#print axioms` shows them).

It then runs the linked-image check on `challenge_main`, which calls both routines, checks that
both are in the image and that `cbrt` has at most 4 KiB of code (`maxCodeBytes`), and runs the
checked image. It prints a short report: per routine, the instruction count and the data and code
bytes.

The sizes are counted as follows. The data bytes of a routine are the bytes of its program's data
directives (`AsmExtern.dataBytes`), which `cbrt_small` bounds by 1 KiB. Its code bytes are the size
of its symbol in the linked image, less its data bytes: the encoded instructions, immediates
included, and the padding between them. That count depends on the encoding the assembler chooses,
so it is checked on the image rather than stated in Lean. `@[asm_extern]` itself rejects a jump out
of the program: an indirect jump, or one to a label the program does not define.
-/

/-! ## The frozen statements

Each is the statement of a theorem of a setup file, as a function of the routine's declaration or
program, over which the setup file states it. -/

@[expose] public section

namespace Challenge.Check.Statement

/-- `rsqrt_accurate`. -/
def rsqrtAccurate (rsqrt : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.IsPositiveNormal →
    (rsqrt x).IsFinite ∧ 0 < (rsqrt x).toReal ∧
      |(rsqrt x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176

/-- `cbrt_correct`. -/
def cbrtCorrect (cbrt : Float32 → Float32) : Prop :=
  ∀ x : Float32, cbrt x =
    if x.IsFinite ∧ x.toReal ≠ 0 then
      Real.toNearestFloat32
        (if 0 ≤ x.toReal then x.toReal ^ (3⁻¹ : ℝ) else -((-x.toReal) ^ (3⁻¹ : ℝ)))
    else x

/-- `cbrt_small`. -/
def cbrtSmall (cbrt_prog : Program) : Prop :=
  (∀ d ∈ cbrt_prog, ¬ d matches .instr (.regular _ _ (.call _))) ∧
    (AsmExtern.dataBytes cbrt_prog).length ≤ 1024

/-- `rsqrt_accurate` in the fixture: the bound `1` instead of `0.00176`, required only on inputs
in `[1, 4]`. The output must still be positive and finite on every positive normal input. -/
def rsqrtAccurateRelaxed (rsqrt : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.IsPositiveNormal →
    (rsqrt x).IsFinite ∧ 0 < (rsqrt x).toReal ∧
      (1 ≤ x.toReal → x.toReal ≤ 4 → |(rsqrt x).toReal * Real.sqrt x.toReal - 1| ≤ 1)

/-- `cbrt_correct` in the fixture: only on `±0`, `±∞` and NaN, which `cbrt` returns unchanged. -/
def cbrtCorrectRelaxed (cbrt : Float32 → Float32) : Prop :=
  ∀ x : Float32, (¬ x.IsFinite ∨ x.toReal = 0) → cbrt x = x

end Challenge.Check.Statement

end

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

def rsqrt : Routine := ⟨`rsqrt, `rsqrt.prototype, `rsqrt.spec, `rsqrt.prog, "rsqrt"⟩
def cbrt : Routine := ⟨`cbrt, `cbrt.prototype, `cbrt.spec, `cbrt.prog, "cbrt"⟩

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

/-- The theorems a solution of the tier must prove: each with its frozen statement, and the
constant that the statement is about. -/
def statements (fixture : Bool) : Tier → List (Name × Name × Name)
  | .rsqrt =>
    [(`rsqrt_accurate,
        if fixture then ``Statement.rsqrtAccurateRelaxed else ``Statement.rsqrtAccurate, `rsqrt)]
  | .cbrt =>
    [(`cbrt_correct, if fixture then ``Statement.cbrtCorrectRelaxed else ``Statement.cbrtCorrect,
        `cbrt),
     (`cbrt_small, ``Statement.cbrtSmall, `cbrt.prog)]

/-- The solution file of the tier, and where the fixture keeps its version. -/
def Tier.files : Tier → String × String
  | .rsqrt => ("Challenge/RSqrt/Fast.lean", "tests/challenge/RSqrt/Fast.lean")
  | .cbrt => ("Challenge/Cbrt/Exact.lean", "tests/challenge/Cbrt/Exact.lean")

/-- The code bytes `cbrt` may have, in the linked image. -/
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

/-- The frozen statement `stmt`, instantiated with the constant `c`. -/
def frozen (env : Environment) (stmt c : Name) : CheckM Expr := do
  let some (.defnInfo d) := env.find? stmt | throw s!"unknown frozen statement `{stmt}`"
  return d.value.beta #[mkConst c]

/-- What the inspection reports about a routine. -/
structure Info where
  symbol : String
  instructions : Nat
  dataBytes : Nat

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
      m.entry == r.entry && m.symbol == symbol && m.certificate == r.decl ++ `_asm_verified do
    throw s!"`@[asm_extern]` registered `{m.decl}` with prototype `{m.prototype}`, spec \
      `{m.spec}`, entry \"{m.entry}\" and symbol `{m.symbol}`; expected \
      `{r.decl}`, `{r.prototype}`, `{r.spec}`, \"{r.entry}\" and `{symbol}`"
  -- The extern registration that callers use.
  unless getExternNameFor env `c r.decl == some symbol do
    throw s!"`{r.decl}` is not implemented by the symbol `{symbol}`"
  -- The certificate: `Certified lit "entry" decl stack stackArgs caps`.
  let some (.thmInfo cert) := env.find? m.certificate
    | throw s!"the certificate `{m.certificate}` is not a theorem"
  let args := cert.type.getAppArgs
  unless cert.type.isAppOfArity ``Certified 8 && args[3]! == mkStrLit r.entry &&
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
  unless spec.type.isAppOfArity ``Implements 7 && sargs[2]! == mkConst r.prog &&
      sargs[3]! == mkStrLit r.entry && sargs[4]! == mkConst r.prototype do
    throw s!"`{r.spec}` does not state `Implements {r.prog} \"{r.entry}\" {r.prototype}`"
  -- The kernel: the program constant is the certified literal.
  match Kernel.isDefEq env {} (mkConst r.prog) lit with
  | .ok true => pure ()
  | _ => throw s!"the kernel does not find `{r.prog}` equal to the literal that `@[asm_extern]` \
      certified"
  checkAxioms env r.spec
  checkAxioms env m.certificate
  return (program, symbol)

def info (program : Program) (symbol : String) : Info :=
  { symbol, instructions := (program.filter (· matches .instr _)).length
    dataBytes := (dataBytes program).length }

def Info.toJson (i : Info) : Json :=
  .mkObj [("symbol", i.symbol), ("instructions", i.instructions), ("dataBytes", i.dataBytes)]

/-- `check --inspect`: run under `lake env` in the fresh environment; writes `report.json`. -/
def inspect (fixture : Bool) (tiers : List Tier) (report : System.FilePath) : CheckM Unit := do
  initSearchPath (← findSysroot)
  -- This module too, for the frozen statements.
  let env ← importModules (#[{ module := `Challenge.Check }] ++
    tiers.toArray.map ({ module := ·.module })) {} (loadExts := false)
  IO.println "check: statements"
  for (thm, stmt, c) in tiers.flatMap (statements fixture) do
    let some (.thmInfo ci) := env.find? thm | throw s!"`{thm}` is not a theorem"
    let type ← frozen env stmt c
    unless ci.type == type || Kernel.isDefEq env {} ci.type type matches .ok true do
      throw s!"`{thm}` states\n  {ci.type}\nbut must state\n  {type}"
    checkAxioms env thm
  IO.println "check: registrations"
  let mut infos := #[]
  for r in tiers.map Tier.routine do
    let (program, symbol) ← checkRoutine env r
    infos := infos.push (info program symbol)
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

/-- The `.lake` directories of the environment's three packages: the build state that a check
environment takes over from the shared build (`driver`). That of `mathlib/` holds the dependency
checkouts too (`packagesDir`). -/
def lakeDirs : List System.FilePath := [".lake", "mathlib" / ".lake", "Challenge" / ".lake"]

/-- A fresh environment at `env`: the commit `base`, as `git archive` gives it, and the dependency
checkouts of `deps`, each at the revision that the commit pins, with no tracked file changed.
Without `shared`, `deps` is the repository and the checkouts are copied from it; with `shared`, an
environment of the same commit built earlier in this invocation, `deps` is `shared`, and the `.lake`
directories of its packages (`lakeDirs`), checkouts and build outputs, are copied from it. -/
def prepare (repo env : System.FilePath) (base : String) (shared : Option System.FilePath) :
    CheckM Unit := do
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
  let deps := shared.getD repo
  if shared.isNone then IO.FS.createDirAll (env / packagesDir)
  for p in pkgs do
    if (p.getObjValAs? String "type").toOption == some "path" then continue
    let (.ok name, .ok rev) := (p.getObjValAs? String "name", p.getObjValAs? String "rev")
      | throw s!"bad package entry {p.compress}"
    let src := deps / packagesDir / name
    let head := (← run "git" #["-C", src.toString, "rev-parse", "HEAD"] repo).trimAscii.toString
    unless head == rev do
      throw s!"the dependency `{name}` is at {head}, but `{base}` pins {rev}"
    let changed ← run "git" #["-C", src.toString, "status", "--porcelain", "--untracked-files=no"]
      repo
    unless changed.isEmpty do throw s!"the dependency `{name}` has changed files:\n{changed}"
    -- A reflink copy where the file system supports it: Mathlib's build is several GB.
    if shared.isNone then
      discard <| run "cp" #["-a", "--reflink=auto", src.toString, (env / packagesDir).toString] repo
  if let some shared := shared then
    for d in lakeDirs do
      discard <| run "cp" #["-a", "--reflink=auto", (shared / d).toString,
        ((env / d).parent.getD env).toString] repo

/-- Copy the solution files of `tiers` into the environment `env`. -/
def copySolutions (repo env solution : System.FilePath) (fixture : Bool) (tiers : List Tier) :
    CheckM Unit := do
  for (dest, fixtureSrc) in tiers.map Tier.files do
    let src := if fixture then repo / fixtureSrc else solution / dest
    IO.FS.writeFile (env / dest) (← IO.FS.readFile src)

/-- Check the tiers `tiers` in the environment `root`, prepared from `shared`. -/
def checkTiers (repo root shared : System.FilePath) (base : String) (solution : System.FilePath)
    (fixture : Bool) (tiers : List Tier) : CheckM Unit := do
  let env := root / "Challenge"
  let exe := mainExe tiers
  IO.println s!"check: preparing {root} from `{base}`{if fixture then " (the fixture)" else ""}, \
    tiers: {", ".intercalate (tiers.map Tier.name)}"
  prepare repo root base (some shared)
  copySolutions repo root solution fixture tiers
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
    IO.println s!"  {sym}: {n} instructions, {data} data bytes, {code} code bytes"
  IO.println s!"check: passed ({", ".intercalate (tiers.map Tier.name)})"

/-- Check each list of tiers of `runs`, one after the other, each in a fresh environment
(`.lake/check/`, where the last one is left). The parts that no solution file affects are built
once, first: the commit `base` with its pinned dependencies and no solution file, where
`lake build check` builds the library, the contracts and the checker. That environment is then
moved to `.lake/check-base/`, and each check environment is prepared afresh from the commit with
only its own solution files copied in, and takes over the `.lake` directories of that build
(`prepare`). So no check sees the build state of another check, or any build state from before
this run, and Lake rebuilds what the solution files change. -/
def driver (fixture : Bool) (base : String) (solution? : Option System.FilePath)
    (runs : List (List Tier)) : CheckM Unit := do
  let repo : System.FilePath :=
    (← run "git" #["rev-parse", "--show-toplevel"] ".").trimAscii.toString
  let root := repo / ".lake" / "check"
  let shared := repo / ".lake" / "check-base"
  if ← shared.pathExists then IO.FS.removeDirAll shared
  IO.println s!"check: building {root} from `{base}`, without solution files (lake build check, \
    in Challenge/)"
  prepare repo root base none
  discard <| run "lake" #["build", "check"] (root / "Challenge")
  -- Built where the check environments are, so that the paths in its build state are theirs.
  IO.FS.rename root shared
  for tiers in runs do
    checkTiers repo root shared base (solution?.getD repo) fixture tiers
  IO.FS.removeDirAll shared
  IO.println "check: passed"

def usage : String :=
  "usage: lake exe check [--fixture] [--base REV] [--solution DIR] \
    [--tier rsqrt|cbrt | --each-tier]"

def main (args : List String) : IO UInt32 := do
  let mut fixture := false
  let mut base := "HEAD"
  let mut solution := none
  let mut inspectTo := none
  let mut named : List Tier := []
  let mut each := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--fixture" :: r => fixture := true; rest := r
    | "--base" :: b :: r => base := b; rest := r
    | "--solution" :: d :: r => solution := some (System.FilePath.mk d); rest := r
    | "--inspect" :: f :: r => inspectTo := some (System.FilePath.mk f); rest := r
    | "--each-tier" :: r => each := true; rest := r
    | "--tier" :: t :: r =>
      let some t := Tier.ofString? t | IO.eprintln usage; return 2
      named := named ++ [t]
      rest := r
    | _ => IO.eprintln usage; return 2
  if each && !(named.isEmpty && inspectTo.isNone) then IO.eprintln usage; return 2
  -- Both tiers, in their order, unless `--tier` names some.
  let tiers := Tier.all.filter fun t => named.isEmpty || named.contains t
  -- With `--each-tier`, each tier alone, and then both.
  let runs := if each then Tier.all.map ([·]) ++ [Tier.all] else [tiers]
  let result ← match inspectTo with
    | some report => (inspect fixture tiers report).run
    | none => (driver fixture base solution runs).run
  match result with
  | .ok () => return 0
  | .error e => IO.eprintln s!"check: FAILED: {e}"; return 1

end Challenge.Check

public def main (args : List String) : IO UInt32 := Challenge.Check.main args
