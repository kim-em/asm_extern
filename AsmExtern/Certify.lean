/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Certificate
public import AsmExtern.Freeze
public meta import AsmExtern.Certificate
public meta import AsmExtern.Emit
public meta import AsmExtern.Freeze
public meta import AsmExtern.Manifest
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Util.CollectAxioms
public meta import Lean.Meta.Eval
public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr

/-!
# The freeze, the subset check and the certificate

These are the steps of `@[asm_extern]` that produce the declarations the build stands on. For a
spec `Implements prog entry f (stack := n) (stackArgs := k)` and a declaration `foo`:

1. **Early check** (friendly, not trusted): report a constant in the computation of `prog` or
   `entry` that the kernel cannot unfold (`opaque`, `partial`, an axiom, or a body that is not
   exposed), or whose compiled code may differ from its definition (`@[implemented_by]`,
   `@[extern]`).
2. **Evaluate** `prog` and `entry` once, with compiled code.
3. **Reify** the value as the canonical literal `lit` (`AsmExtern.reifyProgram`).
4. **Kernel equality**: `foo._asm_frozen : prog = lit ∧ entry = elit`, by `Eq.refl`. The kernel
   accepts it only if `prog` unfolds to `lit`, so a wrong value (from an override, or anything else)
   fails here.
5. **Subset and layout**: `foo._asm_subset : Profile.admits lit elit [] n k = true` (no
   capability: the x86-64-v1 baseline) and `foo._asm_layout : layoutOk lit = true`, both by kernel
   evaluation.
6. **Certificate**: `foo._asm_verified : Certified lit elit foo n k`, or
   `System.Platform.numBits = 64 → Certified lit elit foo n k` for a signature with `USize` or
   `ISize`, whose encoding is only checked at 64 bits. Such a routine has no capability row.

For an in-place routine with the fallback symbol `F`, the spec is
`ImplementsInPlace prog entry F C f (stack := n) (stackArgs := k)`, where `C` must be the
capability set of the program's rows (`Profile.capsOf`), the subset theorem is
`Profile.admitsInPlace lit elit F .rdi C n k = true` (the guard on `rdi`, for a nonempty `C` the
gate, the fallback exit and the store row), and the certificate is
`CertifiedInPlace lit elit F foo n k C`.

Every declaration is added with kernel checking forced on and synchronous (`Elab.async := false`,
`debug.skipKernelTC := false`), and the attribute refuses to run when `debug.skipKernelTC` is set.
The certificate's axioms are audited. The program that is emitted is then decoded from the
certificate's type (`AsmExtern.unreifyProgram`), not taken from the evaluated value.
-/

open Lean Meta Elab

public section

namespace AsmExtern

/-- The heartbeat budget (in thousands, as `maxHeartbeats`) of each kernel check of the freeze. -/
meta register_option asm_extern.kernelHeartbeats : Nat := {
  defValue := 200000
  descr := "heartbeats (in thousands) for each kernel check made by `@[asm_extern]`"
}

/-- For tests only: skip the early check for `@[implemented_by]` and `@[extern]`, so that the
kernel's equality check is what rejects a program whose compiled code differs. -/
meta register_option asm_extern.testing.skipOverrideCheck : Bool := {
  defValue := false
  descr := "(testing) skip the early override check of `@[asm_extern]`, leaving it to the kernel"
}

/-- The most directives a program may have. -/
meta def maxDirectives : Nat := 16384

/-- Axioms a spec and a certificate may depend on. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Modules whose compiled code we trust to agree with their definitions. -/
meta def trustedRoots : List Name := [`Init, `Std, `Lean, `Kraken]

meta def isTrusted (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => trustedRoots.contains (env.header.moduleNames[idx.toNat]!).getRoot
  | none => false

/-- Require that `decl` depends only on the standard axioms. Only the axioms Lean can resolve
during elaboration are seen: the bodies of theorems imported from a `module` are not loaded, so
the axioms behind them are skipped (`onUnresolved := .ignore`). The reader audits each
certificate's whole closure on every build (`AsmExternTools/Read.lean`), and catches those. -/
meta def auditAxioms (decl : Name) : CoreM Unit := do
  let axioms ← collectAxioms decl (onUnresolved := .ignore)
  if axioms.contains ``sorryAx then
    throwError "asm_extern: `{decl}` depends on `sorry`"
  for a in axioms do
    unless standardAxioms.contains a do
      let hint := if (a.toString.splitOn "native_decide").length > 1 then
          " (no `native_decide` or `bv_decide`)" else ""
      throwError "asm_extern: `{decl}` depends on the axiom `{a}`. Specs may use only `propext`, \
        `Classical.choice` and `Quot.sound`{hint}."

/-- Fail if kernel checking is disabled in the options in scope. -/
meta def checkKernelEnabled : CoreM Unit := do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "asm_extern: kernel checking is disabled (`debug.skipKernelTC`)"

/-- Add `decl` with the kernel check forced on and synchronous, within the heartbeat budget.
`what` describes the check, for the error message. On failure, the environment is restored. -/
meta def addCheckedDecl (decl : Declaration) (what : MessageData) (onReject : MessageData) :
    CoreM Unit := do
  checkKernelEnabled
  let hb := asm_extern.kernelHeartbeats.get (← getOptions)
  let env ← getEnv
  try
    withOptions (fun o => o |>.set `Elab.async false |>.set `debug.skipKernelTC false
        |>.set `maxHeartbeats hb |>.set `maxRecDepth 65536) do
      addDecl decl
  catch e =>
    setEnv env
    let msg ← e.toMessageData.toString
    if (msg.splitOn "deterministic timeout").length > 1 || (msg.splitOn "deep recursion").length > 1
        || (msg.splitOn "heartbeat").length > 1 then
      throwError "asm_extern: the kernel could not check {what} within the budget \
        (`asm_extern.kernelHeartbeats = {hb}`)"
    -- A type mismatch is the expected form of a rejection; anything else is shown in full.
    if (msg.splitOn "type mismatch").length > 1 then
      throwError "asm_extern: the kernel rejected {what}: {onReject}"
    throwError "asm_extern: the kernel rejected {what}: {onReject}{indentD e.toMessageData}"

/-! ## The early check -/

/-- What the early check found. -/
meta inductive EarlyFinding where
  /-- The kernel cannot unfold the constant: `reason` is `opaque`, `partial`, an axiom, or a body
  that is not exposed. -/
  | noUnfold (n : Name) (reason : String) (advice : String)
  /-- The constant's compiled code may differ from its definition. -/
  | override (n : Name) (attr : MessageData)
  | notComputable (n : Name)

/-- Walk the constants reachable from `es` through definition bodies, outside the trusted modules.
Returns the first finding (overrides are skipped when `skipOverride`), and whether a general
well-founded recursion (`WellFounded.fix`) was seen. -/
meta def earlyCheck (env : Environment) (es : List Expr) (skipOverride : Bool) :
    Option EarlyFinding × Bool := Id.run do
  let mut todo : Array Name := es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  let mut seen : NameSet := {}
  let mut wf := false
  let mut found : Option EarlyFinding := none
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``WellFounded.fix then wf := true
    if isTrusted env n then continue
    if found.isSome then continue
    if isNoncomputable env n then
      found := some (.notComputable n)
      continue
    match env.find? n with
    | some (.opaqueInfo _) =>
      let partial_ := (Compiler.getImplementedBy? env n).any (·.isSuffixOf (n ++ `_unsafe_rec)) ||
        (env.find? (n ++ `_unsafe_rec)).isSome
      found := some (.noUnfold n (if partial_ then "it is `partial`" else "it is opaque")
        "Define the program with `def`.")
    | some (.axiomInfo _) =>
      let mod := match env.getModuleIdxFor? n with
        | some idx => s!" `{env.header.moduleNames[idx.toNat]!}`"
        | none => ""
      found := some <|
        match getOriginalConstKind? env n with
        | some .defn | some .opaque =>
          .noUnfold n "its body is not exposed to this module"
            s!"Mark it `@[expose]`, or `import all` its module{mod}."
        | some .thm => .noUnfold n "it is a theorem whose proof is not exposed to this module"
            s!"`import all` its module{mod}."
        | _ => .noUnfold n "it is an axiom" "Define the program with `def`."
    | some (.defnInfo d) =>
      if !skipOverride then
        if let some impl := Compiler.getImplementedBy? env n then
          found := some (.override n m!"`@[implemented_by {impl}]`")
          continue
        if isExtern env n then
          found := some (.override n m!"`@[extern]`")
          continue
      todo := todo ++ d.value.getUsedConstants
    | some (.ctorInfo _) | some (.inductInfo _) | some (.recInfo _) | some (.quotInfo _) =>
      if !skipOverride && isExtern env n then
        found := some (.override n m!"`@[extern]`")
    | _ => pure ()
  return (found, wf)

/-! ## The freeze -/

/-- The result of freezing a program. -/
meta structure Frozen where
  /-- The evaluated program. -/
  value : Program
  /-- The canonical literal. -/
  lit : Expr
  /-- The entry label, evaluated, and its string literal. -/
  entry : Option (String × Expr)

/-- Steps 1–4 of the freeze: the early check, evaluation, reification and the kernel equality
`name : prog = lit ∧ entry = elit` (or `prog = lit` when there is no entry). `prog` and `entry`
are closed terms. -/
meta def freeze (name : Name) (what : MessageData) (prog : Expr) (entry : Option Expr) :
    MetaM Frozen := do
  checkKernelEnabled
  let env ← getEnv
  let skip := asm_extern.testing.skipOverrideCheck.get (← getOptions)
  let (finding, wf) := earlyCheck env (prog :: entry.toList) skip
  match finding with
  | some (.notComputable n) =>
    throwError "asm_extern: {what} is noncomputable; it must be evaluable (`{n}` is \
      noncomputable)"
  | some (.noUnfold n reason advice) =>
    throwError "asm_extern: could not check that `{prog}` equals its evaluated value: the kernel \
      cannot unfold `{n}` ({reason}). {advice}"
  | some (.override n attr) =>
    throwError "asm_extern: {what} depends on `{n}`, whose compiled code may differ from its \
      definition ({attr})"
  | none => pure ()
  let evalHint (e : Exception) : MetaM MessageData := do
    if ((← e.toMessageData.toString).splitOn "IR of declaration").length > 1 then
      return m!"\nA program defined in another module must also be imported with `meta import`, \
        so that its compiled code is available."
    return m!""
  let v ← try unsafe evalExpr Program (mkConst ``Program) prog
    catch e => throwError "asm_extern: could not evaluate the program `{prog}`:\
      {indentD e.toMessageData}{← evalHint e}"
  let entryVal ← entry.mapM fun e => do
    try unsafe evalExpr String (mkConst ``String) e
    catch ex => throwError "asm_extern: could not evaluate the entry label `{e}`:\
      {indentD ex.toMessageData}{← evalHint ex}"
  if v.length > maxDirectives then
    throwError "asm_extern: the program has {v.length} directives; at most {maxDirectives} are \
      supported"
  let lit := reifyProgram v
  let progEq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Program) prog lit
  let progRefl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Program) lit
  let (type, value) := match entry, entryVal with
    | some e, some s =>
      let elit := mkStrLit s
      let entryEq := mkApp3 (mkConst ``Eq [1]) (mkConst ``String) e elit
      (mkApp2 (mkConst ``And) progEq entryEq,
        mkApp4 (mkConst ``And.intro) progEq entryEq progRefl
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) elit))
    | _, _ => (progEq, progRefl)
  let hint := if wf then m!" (it uses well-founded recursion, which the kernel may not be able to \
    unfold: use structural recursion or a `Nat` measure)" else m!""
  let frozenDecl : TheoremVal := { name, levelParams := [], type, value }
  addCheckedDecl (.thmDecl frozenDecl)
    m!"`{prog} = <literal>`"
    m!"compiled evaluation of the program disagrees with its definition{hint}"
  return { value := v, lit, entry := entryVal.map fun s => (s, mkStrLit s) }

/-- `#asm_extern_freeze p` runs the freeze (early check, evaluation, reification and the kernel
equality `p._asm_frozen : p = <literal>`) on the program `p` alone. For tests. -/
syntax (name := asmExternFreeze) "#asm_extern_freeze " ident : command

@[command_elab asmExternFreeze] meta def elabAsmExternFreeze : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let f ← withoutExporting <| freeze (n ++ `_asm_frozen) m!"the program `{n}`" (mkConst n) none
    logInfo m!"froze `{n}`: {f.value.length} directives"

/-! ## The certificate -/

/-- The certificate's value: `mk h`, or `fun h => mk h` when `premised`, where `h` is the
premise `System.Platform.numBits = 64`. The spec is applied to `h` when `specPremised`. -/
meta def underPremise (premised specPremised : Bool) (spec : Name)
    (mk : Expr → MetaM Expr) : MetaM Expr := do
  unless premised do return ← mk (mkConst spec)
  withLocalDeclD `h Manifest.platformPremise fun h => do
    let s := if specPremised then mkApp (mkConst spec) h else mkConst spec
    mkLambdaFVars #[h] (← mk s)

/-- Steps 4–6: freeze `prog` and `entry`, check the subset and the layout in the kernel, and add
the certificate `decl._asm_verified : Certified lit elit decl stack stackArgs`, or, with
`inPlace := some F`, `decl._asm_verified : CertifiedInPlace lit elit F decl stack stackArgs C` from
a spec `ImplementsInPlace prog entry F C decl stack stackArgs` (its `C`, `capsSpec`, must be
`Profile.capsOf` of the program). The canonical type
`α` and instance `inst` must be definitionally equal to the ones in `spec`'s type, `f` to `decl`,
and the spec's budget and stack argument count to `stack` and `stackArgs`; the kernel checks all
of this. When `premised`, the certificate is under the premise `System.Platform.numBits = 64`, and
when `specPremised` the spec is too (it is then applied to the certificate's hypothesis).
Returns the certificate's name and the evaluated program. -/
meta def certify (decl spec : Name) (α inst prog entry : Expr) (stack : Nat)
    (stackArgs : Nat := 0) (premised specPremised : Bool := false) (level : Level := 1)
    (inPlace : Option String := none) (capsSpec : Option Expr := none) :
    MetaM (Name × Program) := do
  let frozen := decl ++ `_asm_frozen
  let fz ← freeze frozen m!"the program in `{spec}`" prog (some entry)
  let some (entryStr, elit) := fz.entry | throwError "asm_extern: internal error: no entry"
  let lit := fz.lit
  -- The capability set: exactly the capabilities of the program's rows (`Profile.capsOf`). A
  -- capability row stands only in a gated in-place routine (`Profile.capsSited`), whose gate the
  -- subset check below requires; any other routine has the x86-64-v1 baseline, `[]`.
  let caps : Profile.Caps := if inPlace.isSome then Profile.capsOf fz.value else []
  if inPlace.isNone then
    for (d, idx) in fz.value.zipIdx do
      if let .instr i@(.regular _ _ o) := d then
        if let some c := Profile.Instr.cap? i then
          throwError "asm_extern: the program is outside the profile: directive {idx}: \
            `{Emit.opName o}` needs {Emit.capName c}, which is admitted only in an in-place \
            routine, behind the CPU feature gate"
  if let some cs := capsSpec then
    unless ← isDefEq cs (Manifest.capsExpr caps) do
      throwError "asm_extern: `{spec}` states the capability set{indentExpr cs}\nbut the program \
        needs {caps.map (·.name)}, the capabilities of its instructions"
  -- Subset: first in compiled code, for a located message, then in the kernel.
  let admitted := match inPlace with
    | none => Emit.admitProgram fz.value entryStr caps stack stackArgs
    | some fb => Emit.admitInPlace fz.value entryStr fb Reg64.rdi caps stack stackArgs
  if let .error msg := admitted then
    throwError "asm_extern: the program is outside the profile: {msg}"
  let rflTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let capsE := Manifest.capsExpr caps
  let admits := match inPlace with
    | none => mkApp6 (mkConst ``Profile.admits) lit elit capsE (mkRawNatLit stack)
      (mkRawNatLit stackArgs) (mkConst ``Bool.false)
    | some fb => mkApp7 (mkConst ``Profile.admitsInPlace) lit elit (mkStrLit fb)
      (mkConst ``Reg64.rdi) capsE (mkRawNatLit stack) (mkRawNatLit stackArgs)
  let subsetType := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) admits (mkConst ``Bool.true)
  let subsetName := decl ++ `_asm_subset
  let subsetDecl : TheoremVal :=
    { name := subsetName, levelParams := [], type := subsetType, value := rflTrue }
  addCheckedDecl (.thmDecl subsetDecl)
    m!"`{if inPlace.isSome then "Profile.admitsInPlace" else "Profile.admits"} <literal> \
      \"{entryStr}\" = true`"
    m!"the program is outside the profile"
  -- The layout: a Boolean the kernel evaluates (`layoutOk`).
  let layoutName := decl ++ `_asm_layout
  let layoutType := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp (mkConst ``layoutOk) lit) (mkConst ``Bool.true)
  let layoutDecl : TheoremVal :=
    { name := layoutName, levelParams := [], type := layoutType, value := rflTrue }
  addCheckedDecl (.thmDecl layoutDecl)
    m!"`layoutOk <literal> = true`"
    m!"the program has a `word` directive, repeats a label, or is too long"
  -- The certificate.
  let f := mkConst decl
  let stackE := mkRawNatLit stack
  let stackArgsE := mkRawNatLit stackArgs
  let h := mkConst frozen
  let h1 ← mkAppM ``And.left #[h]
  let h2 ← mkAppM ``And.right #[h]
  let certName := decl ++ `_asm_verified
  let motive ← withLocalDeclD `x (mkConst ``Program) fun x =>
    withLocalDeclD `y (mkConst ``String) fun y =>
      mkLambdaFVars #[x, y] <| match inPlace with
        | none => mkAppN (mkConst ``Implements [level]) #[α, inst, x, y, f, stackE, stackArgsE]
        | some fb => mkAppN (mkConst ``ImplementsInPlace [level])
          #[α, inst, x, y, mkStrLit fb, capsE, f, stackE, stackArgsE]
  let heq ← mkCongr (← mkCongrArg motive h1) h2
  let certType := match inPlace with
    | none => Manifest.certifiedTypeOf α inst lit elit decl stack stackArgs premised level
    | some fb =>
      Manifest.certifiedInPlaceTypeOf α inst lit elit fb decl caps stack stackArgs premised level
  let certValue ← underPremise premised specPremised spec fun s => do
    let impl ← mkEqMP heq s
    return match inPlace with
      | none => mkAppN (mkConst ``Certified.mk [level])
        #[α, inst, lit, elit, f, stackE, stackArgsE, impl, mkConst subsetName,
          mkConst layoutName]
      | some fb => mkAppN (mkConst ``CertifiedInPlace.mk [level])
        #[α, inst, lit, elit, mkStrLit fb, f, stackE, stackArgsE, capsE, impl,
          mkConst subsetName, mkConst layoutName]
  let certDecl : TheoremVal :=
    { name := certName, levelParams := [], type := certType, value := certValue }
  addCheckedDecl (.thmDecl certDecl)
    m!"the certificate `{certName}`" m!"the spec does not prove `Certified` for the literal"
  auditAxioms certName
  return (certName, fz.value)

/-- Read the certified literal, the entry and, for an in-place routine, the fallback symbol back
from the certificate's type, syntactically. -/
meta def readCertificate (certName : Name) : MetaM (Program × String × Option String) := do
  let some info := (← getEnv).find? certName
    | throwError "asm_extern: internal error: no certificate `{certName}`"
  let ty := Manifest.certifiedBody info.type
  let notCert : MetaM (Expr × Expr × Option String) :=
    throwError "asm_extern: the type of `{certName}` is not a `Certified` or `CertifiedInPlace` \
      statement"
  let (lit, elit, fb) ← match ty.getAppFn, ty.getAppArgs with
    | .const n [_], #[_, _, lit, elit, _, _, _] =>
      if n == ``Certified then pure (lit, elit, none) else notCert
    | .const n [_], #[_, _, lit, elit, .lit (.strVal fb), _, _, _, _] =>
      if n == ``CertifiedInPlace then pure (lit, elit, some fb) else notCert
    | _, _ => notCert
  let w ← match unreifyProgram lit with
    | .ok w => pure w
    | .error msg => throwError "asm_extern: cannot decode the literal of `{certName}`: {msg}"
  let .lit (.strVal e) := elit
    | throwError "asm_extern: the entry of `{certName}` is not a string literal"
  return (w, e, fb)

end AsmExtern
