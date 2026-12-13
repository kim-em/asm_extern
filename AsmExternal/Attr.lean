/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Spec
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.NameMangling
public meta import Lean.Util.CollectAxioms
public meta import Lean.Meta.Eval
public meta import Lean.Elab.InfoTree.Main
public meta import Lean.Elab.Term
public meta import AsmExternal.Spec
public meta import Kraken.X64.PrintATT

/-!
# The `@[asm_extern spec]` attribute

```
theorem foo_spec : AsmExternal.Implements prog "foo" foo_prototype := ...
@[asm_extern foo_spec] def foo := foo_prototype
```

checks that `foo_spec` is a `sorry`-free theorem stating `Implements prog entry f` (or
`Implements (stack := d) prog entry f`, with `d` a numeral at most `maxStack`) for the canonical
calling-convention instance of `foo`'s type and an `f` definitionally equal to `foo`. It then marks
`foo` as `@[extern "asm_extern_<foo>"]` and records the assembly for `prog` (printed by
`Kraken.X64.toATT`, with `asm_extern_<foo>` a global alias of `entry`) in the environment, where the
Lake facet `asm_extern.o` picks it up and assembles it.
-/

open Lean Meta

public section

namespace AsmExternal

/-- Syntax for `@[asm_extern spec]`. -/
syntax (name := asm_extern) "asm_extern " ident : attr

/-- One assembled unit: the C symbol and a complete GNU assembler source defining it. -/
abbrev Entry := String × String

/-- The assembly sources recorded in a module. The Lake facet `asm_extern.o` reads these entries out
of the `.olean` by this extension's name, `AsmExternal.asmExternExt`, so keep it and `Entry` in sync
with `lakefile.lean`. -/
meta initialize asmExternExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- Axioms a spec may depend on. Anything else (for example `Lean.ofReduceBool`) is reported. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Modules whose compiled code we trust to agree with their definitions. -/
meta def trustedRoots : List Name := [`Init, `Std, `Lean, `Kraken]

meta def isTrusted (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => trustedRoots.contains (env.header.moduleNames[idx.toNat]!).getRoot
  | none => false

/-- A constant reachable from `e` (through definition bodies), outside the trusted modules, whose
compiled code may differ from its definition because of `@[implemented_by]` or `@[extern]`.

The assembly is obtained by *evaluating* `toATT prog`, so without this check
`@[implemented_by evil] def prog := good` would link `evil` while the proof is about `good`. -/
meta def findOverride? (env : Environment) (e : Expr) : Option Name := Id.run do
  let mut todo := e.getUsedConstants
  let mut seen : NameSet := {}
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n || isTrusted env n then continue
    seen := seen.insert n
    if (Compiler.getImplementedBy? env n).isSome || isExtern env n then return some n
    if let some (.defnInfo d) := env.find? n then todo := todo ++ d.value.getUsedConstants
  return none

/-- The `SysVScalar` instance for a supported Lean type. -/
meta def scalarInst? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR ty
  let table : List (Name × Name) :=
    [(``UInt8, ``instSysVScalarUInt8), (``UInt16, ``instSysVScalarUInt16),
     (``UInt32, ``instSysVScalarUInt32), (``UInt64, ``instSysVScalarUInt64),
     (``Bool, ``instSysVScalarBool)]
  return table.find? (fun (t, _) => ty.isConstOf t) |>.map (mkConst ·.2)

/-- The canonical `SysVFn` instance for `ty`, and its arity. Throws if `ty` is unsupported. -/
meta partial def canonicalFnInst (ty : Expr) : MetaM (Expr × Nat) := do
  let ty ← whnfR ty
  if let .forallE _ a b _ := ty then
    if b.hasLooseBVars then
      throwError "asm_extern: dependent function types are not supported:{indentExpr ty}"
    let some ia ← scalarInst? a
      | throwError "asm_extern: unsupported argument type{indentExpr a}\n\
          Supported: UInt8, UInt16, UInt32, UInt64, Bool."
    let (ib, n) ← canonicalFnInst b
    return (mkAppN (mkConst ``instSysVFnArg) #[a, b, ia, ib], n + 1)
  let some i ← scalarInst? ty
    | throwError "asm_extern: unsupported result type{indentExpr ty}\n\
        Supported: UInt8, UInt16, UInt32, UInt64, Bool."
  return (mkAppN (mkConst ``instSysVFnRet) #[ty, i], 0)

/-- The stack budget `e` of `spec`, which must be a raw natural-number literal `n` or exactly
`@OfNat.ofNat Nat n (instOfNatNat n)` with `n` a raw literal. Any other instance is rejected: a
different `OfNat Nat n` instance could denote a value other than `n`. -/
meta def stackBudget (spec : Name) (e : Expr) : MetaM Nat := do
  match e.consumeMData with
  | .lit (.natVal n) => return n
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat [])) (.lit (.natVal n))) inst =>
    match inst with
    | .app (.const ``instOfNatNat []) (.lit (.natVal m)) => if n == m then return n
    | _ => pure ()
    throwError "asm_extern: the stack budget in `{spec}` must be a numeral, but `{e}` is \
      elaborated with the instance{indentExpr inst}\nrather than `instOfNatNat {n}`"
  | _ => throwError "asm_extern: the stack budget in `{spec}` must be a numeral, but it is\
      {indentExpr e}"

/-- The C symbol for the assembly implementation of `decl`. -/
meta def symbolFor (decl : Name) : String := decl.mangle "asm_extern_"

/-- The assembler source for `prog`, exporting `entry` as `sym`. -/
meta def asmSource (decl : Name) (sym entry body : String) : String :=
  s!"/* Generated by @[asm_extern] for `{decl}`. */
  .text
  .p2align 4
{body}
  .globl {sym}
  .type {sym}, @function
  .set {sym}, {entry}
  .section .note.GNU-stack,\"\",@progbits
"

meta def addAsmExtern (decl spec : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.defnInfo info) := env.find? decl
    | throwError "asm_extern: `{decl}` must be a definition"
  unless info.levelParams.isEmpty do
    throwError "asm_extern: `{decl}` must not be universe polymorphic"
  -- Theorems imported from a `module` are not `thmInfo`s, so we instead check that `spec` is a proof
  -- and (below) that it is not itself an axiom.
  let some thm := env.find? spec | throwError "asm_extern: unknown constant `{spec}`"
  unless thm.levelParams.isEmpty do
    throwError "asm_extern: `{spec}` must not be universe polymorphic"
  unless ← isProp thm.type do
    throwError "asm_extern: `{spec}` must be a theorem"
  let_expr Implements α inst prog entry f stack := (← instantiateMVars thm.type).consumeMData
    | throwError "asm_extern: `{spec}` must state \
        `AsmExternal.Implements prog entry f (stack := d)`, but its type is{indentExpr thm.type}"
  let d ← stackBudget spec stack
  unless d ≤ maxStack do
    throwError "asm_extern: the stack budget in `{spec}` is {d} bytes, but at most {maxStack} \
      bytes (the red zone) are supported"
  let (canonical, arity) ← canonicalFnInst info.type
  if arity > 6 then
    throwError "asm_extern: `{decl}` takes {arity} arguments, but only 6 fit in registers"
  unless ← isDefEq α info.type do
    throwError "asm_extern: `{spec}` is about a function of type{indentExpr α}\n\
      but `{decl}` has type{indentExpr info.type}"
  unless ← isDefEq inst canonical do
    throwError "asm_extern: `{spec}` uses a non-standard calling-convention instance{indentExpr inst}"
  unless ← withTransparency .all <| isDefEq f (mkConst decl) do
    throwError "asm_extern: `{spec}` is about{indentExpr f}\n\
      which is not definitionally equal to `{decl}`"
  let axioms ← collectAxioms spec
  if axioms.contains ``sorryAx then
    throwError "asm_extern: `{spec}` depends on `sorry`"
  if axioms.contains spec then
    throwError "asm_extern: `{spec}` is an axiom"
  let extra := axioms.filter (!standardAxioms.contains ·)
  unless extra.isEmpty do
    logWarning m!"asm_extern: `{spec}` depends on the non-standard axioms {extra.toList}"
  for e in [prog, entry] do
    if let some n := findOverride? (← getEnv) e then
      throwError "asm_extern: the program in `{spec}` depends on `{n}`, whose compiled code may \
        differ from its definition (`@[implemented_by]` or `@[extern]`)"
  let entry ← unsafe evalExpr String (mkConst ``String) entry
  let body ← unsafe evalExpr String (mkConst ``String) (mkApp (mkConst ``Kraken.X64.toATT) prog)
  let sym := symbolFor decl
  let externData : ExternAttrData := { entries := [.standard `all sym] }
  match externAttr.setParam (← getEnv) decl externData with
  | .ok env => setEnv env
  | .error msg => throwError "asm_extern: {msg}"
  modifyEnv (asmExternExt.addEntry · (sym, asmSource decl sym entry body))

meta initialize registerBuiltinAttribute {
  name := `asm_extern
  ref := by exact decl_name%
  descr := "implement a definition by Kraken-verified x64 assembly"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "asm_extern: attribute must be global"
    let spec ← Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
    -- Inspect bodies even when they are not exported from a `module`.
    withoutExporting (addAsmExtern decl spec).run'
}

end AsmExternal
