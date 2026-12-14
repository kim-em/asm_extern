/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Attr
public meta import Lean.Elab.BuiltinEvalCommand
public meta import Lean.Elab.BuiltinCommand

/-!
# `#eval` and `#reduce` of an `@[asm_extern]` declaration

An `@[asm_extern]` declaration `foo` is `@[extern "asm_extern_<foo>"]`, and its assembly is linked
only into compiled executables. Lean's interpreter, which runs `#eval`, has no native code for it.

`#eval`, `#eval!` and `#reduce` of a term that names `foo` warn that the verified assembly is not
being run:

* `#eval t` elaborates `t` as `#eval` does, replaces each `@[asm_extern]` declaration in it by its
  prototype (recorded by the attribute in `prototypeExt`), and evaluates the result.
* `#reduce t` reduces `t` as usual, unfolding `foo` to its prototype where its definition is
  visible (in a `module`, an imported `foo` that is not exposed is left as it is).

The replacement is in the term only. If the term calls `foo` through another definition, the
interpreter would need native code for `foo`; `#eval` reports an error naming the definitions
involved, rather than evaluating it.
-/

open Lean Elab Command Term Meta

public section

namespace AsmExternal.Eval

/-- Whether `n` is an `@[asm_extern]` declaration: its C symbol is an `asm_extern_` one. -/
meta def isAsmExtern (env : Environment) (n : Name) : Bool :=
  match getExternNameFor env `c n with
  | some s => s.startsWith "asm_extern_"
  | none => false

/-- The identifiers of `stx`. -/
meta partial def identsOf (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  if stx.isIdent then acc.push stx else stx.getArgs.foldl (fun acc s => identsOf s acc) acc

/-- The `@[asm_extern]` declarations that an identifier of `stx` may name. -/
meta def asmExternIdents (stx : Syntax) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for id in identsOf stx do
    for (n, _) in ← resolveGlobalName id.getId do
      if isAsmExtern env n && !out.contains n then out := out.push n
  return out

/-- `e` with each `@[asm_extern]` declaration replaced by its prototype (`prototypeExt`). The
declaration is defined as its prototype, so the two have the same type and universe parameters. -/
meta def replaceAsmExtern (env : Environment) (e : Expr) : Expr :=
  let protos := prototypeExt.getState env
  e.replace fun
    | .const n us => if isAsmExtern env n then (protos.find? n).map (.const · us) else none
    | _ => none

/-- The `@[asm_extern]` declarations that the definitions used by `e` call, other than through `e`
itself, with a definition on the way to each. The definitions of Lean's own libraries are not
searched: they cannot call an `@[asm_extern]` declaration. -/
meta partial def indirectUses (env : Environment) (e : Expr) : Array (Name × Name) := Id.run do
  let lib (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => match env.header.moduleNames[i]?.map (·.getRoot) with
      | some `Init | some `Std | some `Lean | some `Lake => true
      | _ => false
    | none => false
  let mut seen : NameSet := {}
  let mut stack : Array (Name × Name) := e.getUsedConstants.map fun n => (n, n)
  let mut out := #[]
  while h : 0 < stack.size do
    let (n, via) := stack.back
    stack := stack.pop
    if seen.contains n || lib n then continue
    seen := seen.insert n
    if isAsmExtern env n then
      if n != via then out := out.push (via, n)
      continue
    if let some v := (env.find? n).bind (·.value?) then
      for c in v.getUsedConstants do
        unless seen.contains c do stack := stack.push (c, via)
  return out

/-- The warning for `#eval` and `#reduce` of a term that names `@[asm_extern]` declarations. -/
meta def warning (cmd : String) (ns : Array Name)
    (instead := "it uses the Lean prototype") : MessageData :=
  let names := MessageData.joinSep (ns.toList.map fun n => m!"`{.ofConstName n}`") ", "
  m!"{names} {if ns.size == 1 then "is" else "are"} implemented by verified assembly, which \
    {cmd} does not run: {instead}. Only compiled executables run the assembly."

/-- The error for a term that calls `@[asm_extern]` declarations through other definitions. -/
meta def indirectError (indirect : Array (Name × Name)) : MessageData :=
  let calls := MessageData.joinSep (indirect.toList.map fun (via, n) =>
    m!"`{.ofConstName via}` calls `{.ofConstName n}`") ", "
  m!"cannot evaluate: {calls}, which is implemented by verified assembly that the interpreter \
    cannot run. Evaluate the prototype instead, or run the definition in a compiled executable."

/-- The `@[asm_extern]` declarations that the constants named by identifiers of `stx` call. -/
meta def indirectIdents (stx : Syntax) : CommandElabM (Array (Name × Name)) := do
  let env ← getEnv
  let mut cs := #[]
  for id in identsOf stx do
    for (n, _) in ← resolveGlobalName id.getId do
      if env.contains n then cs := cs.push (Lean.mkConst n)
  return indirectUses env (mkAppN (Lean.mkConst ``Unit.unit) cs)

/-- Elaborate `t` as `#eval` does, with the hints for a monadic term. -/
meta def elabForEval (t : Syntax) : TermElabM Expr := do
  let ty ← mkFreshTypeMVar
  let e ← Term.elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsUsingDefault
  let s ← saveState
  try
    Term.synthesizeSyntheticMVarsNoPostponing
  catch ex =>
    let exS ← saveState
    let mut done := false
    for m in #[``CommandElabM, ``TermElabM, ``IO] do
      s.restore true
      try
        let mc ← mkConstWithFreshMVarLevels m
        let (args, _, _) ← forallMetaBoundedTelescope (← inferType mc) 1
        if ← isDefEq ty (mkAppN mc args) then
          Term.synthesizeSyntheticMVarsNoPostponing
          done := true
          break
      catch _ => pure ()
    unless done do
      exS.restore true
      throw ex
  instantiateMVars e

/-- The module of an imported `p` whose code is available only at run time (in a `module` without
a `meta import` of it), where `#eval` cannot run it. -/
meta def runtimeOnly? (env : Environment) (p : Name) : Option Name := do
  let i ← env.getModuleIdxFor? p
  guard (getIRPhases env p == .runtime)
  env.header.moduleNames[i]?

/-- `#eval t` (or `#eval! t`) for a term with an identifier that may name an `@[asm_extern]`
declaration. The warning is given, and the prototypes used, only if the elaborated term does use
one (an identifier in a name literal such as ``` ``foo ``` does not). -/
meta def evalAsm (bang : Bool) (stx tk t : Syntax) : CommandElabM Unit := do
  let run (s : Syntax) := if bang then elabEvalBang s else elabEval s
  withoutModifyingEnv do
    let aux ← liftMacroM <| Macro.addMacroScope `_asm_extern_eval
    let elaborated ← runTermElabM fun _ => Term.withDeclName aux do
      let some e ← observing? (elabForEval t) | return none
      let env ← getEnv
      let used := e.getUsedConstants.filter (isAsmExtern env)
      if used.isEmpty then return none
      logWarningAt tk (warning (if bang then "`#eval!`" else "`#eval`") used)
      let e := replaceAsmExtern env e
      if e.hasMVar || e.hasFVar || e.hasLevelParam then return none
      -- Proofs and types are left to `#eval`'s own errors; a proposition is decided, as there.
      if ← isProof e then return none
      let e ← if ← isProp e then mkDecide e else pure e
      if ← isType e then return none
      let indirect := indirectUses env e
      unless indirect.isEmpty do throwErrorAt t (indirectError indirect)
      for p in used.filterMap (prototypeExt.getState env).find? do
        if let some m := runtimeOnly? env p then
          throwErrorAt t "cannot evaluate: the prototype `{.ofConstName p}` is not available at \
            compile time here; add `public meta import {m}`"
      let decl := .defnDecl {
        name := aux, levelParams := [], type := ← inferType e, value := e
        hints := .opaque, safety := .unsafe }
      addDecl decl
      -- Evaluated at compile time, as `#eval`'s own definition is: its code must be available
      -- there (in a `module`, through a `meta import`).
      modifyEnv (Lean.markMeta · aux)
      compileDecl decl
      return some aux
    match elaborated with
    | some aux =>
      let cmd ← if bang then `(#eval!%$tk $(mkIdent aux)) else `(#eval%$tk $(mkIdent aux))
      withRef stx <| run cmd
    | none => run stx

@[command_elab Lean.Parser.Command.eval] meta def elabEvalAsmExtern : CommandElab
  | stx@`(#eval%$tk $t) => do
    let ns ← asmExternIdents t
    if ns.isEmpty then
      let indirect ← indirectIdents t
      if indirect.isEmpty then throwUnsupportedSyntax
      throwErrorAt t (indirectError indirect)
    evalAsm false stx tk t
  | _ => throwUnsupportedSyntax

@[command_elab Lean.Parser.Command.evalBang] meta def elabEvalBangAsmExtern : CommandElab
  | stx@`(#eval!%$tk $t) => do
    let ns ← asmExternIdents t
    if ns.isEmpty then
      let indirect ← indirectIdents t
      if indirect.isEmpty then throwUnsupportedSyntax
      throwErrorAt t (indirectError indirect)
    evalAsm true stx tk t
  | _ => throwUnsupportedSyntax

@[command_elab Lean.reduceCmd] meta def elabReduceAsmExtern : CommandElab
  | stx@`(#reduce%$tk $_cfg $t) => do
    let ns ← asmExternIdents t
    if ns.isEmpty then throwUnsupportedSyntax
    logWarningAt tk (warning "`#reduce`" ns "it reduces the Lean definition")
    elabReduce stx
  | _ => throwUnsupportedSyntax

end AsmExternal.Eval
