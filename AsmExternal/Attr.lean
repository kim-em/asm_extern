/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Certify
public meta import AsmExternal.Certify
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.NameMangling
public meta import Lean.Elab.InfoTree.Main
public meta import Lean.Elab.Term
public meta import AsmExternal.Spec
public meta import AsmExternal.Emit
public meta import Kraken.X64.PrintATT

/-!
# The `@[asm_extern spec]` attribute

```
theorem foo_spec : AsmExternal.Implements prog "foo" foo_prototype := ...
@[asm_extern foo_spec] def foo := foo_prototype
```

checks that `foo_spec` is a theorem that depends only on the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), stating `Implements prog entry f` (or
`Implements (stack := d) prog entry f`, with `d` a numeral at most `maxStack`) for the canonical
calling-convention instance of `foo`'s type and an `f` definitionally equal to `foo`. It then
freezes the program to a literal and adds, with forced kernel checking (`AsmExternal.Certify`):
- `foo._asm_frozen : prog = <literal> ∧ entry = "<entry>"`;
- `foo._asm_subset : IntProfile.admits <literal> "<entry>" = true` (the integer profile);
- `foo._asm_layout : WellFormedLayout <literal>`;
- `foo._asm_verified : Certified <literal> "<entry>" foo d`, the certificate, whose axioms are
  audited.

Finally it marks `foo` as `@[extern "asm_extern_<foo>"]` and records assembly source for the
literal read back from the certificate's type, which the Lake facet `asm_extern.o` assembles. The
source is still printed by `Kraken.X64.toATT`, with `asm_extern_<foo>` a global alias of `entry`.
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

/-- The `SysVScalar` instance for a supported Lean type. -/
meta def scalarInst? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR ty
  let table : List (Name × Name) :=
    [(``UInt8, ``instSysVScalarUInt8), (``UInt16, ``instSysVScalarUInt16),
     (``UInt32, ``instSysVScalarUInt32), (``UInt64, ``instSysVScalarUInt64),
     (``Bool, ``instSysVScalarBool)]
  return table.find? (fun (t, _) => ty.isConstOf t) |>.map (mkConst ·.2)

/-- The canonical form of the function type `ty` (with the supported scalar types as constants),
its canonical `SysVFn` instance, and its arity. Throws if `ty` is unsupported. -/
meta partial def canonicalFnInst (ty : Expr) : MetaM (Expr × Expr × Nat) := do
  let ty ← whnfR ty
  if let .forallE n a b bi := ty then
    if b.hasLooseBVars then
      throwError "asm_extern: dependent function types are not supported:{indentExpr ty}"
    let some ia ← scalarInst? a
      | throwError "asm_extern: unsupported argument type{indentExpr a}\n\
          Supported: UInt8, UInt16, UInt32, UInt64, Bool."
    let a ← whnfR a
    let (b, ib, k) ← canonicalFnInst b
    return (.forallE n a b bi, mkAppN (mkConst ``instSysVFnArg) #[a, b, ia, ib], k + 1)
  let some i ← scalarInst? ty
    | throwError "asm_extern: unsupported result type{indentExpr ty}\n\
        Supported: UInt8, UInt16, UInt32, UInt64, Bool."
  return (ty, mkAppN (mkConst ``instSysVFnRet) #[ty, i], 0)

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

/-- `s` with every character other than ASCII letters, digits, `_` and `.` replaced by `?`, so it
cannot end the `/* … */` comment or a line. -/
meta def cCommentSafe (s : String) : String :=
  s.map fun c => if IntProfile.labelChar c || c == '.' then c else '?'

/-- The assembler source for `prog`, exporting `entry` as `sym`. -/
meta def asmSource (decl : Name) (sym entry body : String) : String :=
  s!"/* Generated by @[asm_extern] for `{cCommentSafe decl.toString}`. */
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
  -- Theorems imported from a `module` are exported as axioms, so we check that `spec` is a proof
  -- and that it was not originally declared as an axiom.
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
  checkKernelEnabled
  if thm matches .axiomInfo _ then
    unless getOriginalConstKind? env spec matches some .thm do
      throwError "asm_extern: `{spec}` is an axiom"
  auditAxioms spec
  let (canonTy, canonical, arity) ← canonicalFnInst info.type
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
  -- The freeze, the subset, the layout and the certificate, all checked by the kernel.
  let (cert, v) ← certify decl spec canonTy canonical prog entry d
  -- Emit from the literal in the certificate's type, decoded syntactically; the evaluated value
  -- is only used for a sanity check.
  let (w, entry) ← readCertificate cert
  unless decide (w = v) do
    throwError "asm_extern: internal error: the decoded literal differs from the evaluated program"
  -- The emission boundary: `toATT` copies labels into the source verbatim, so every label and
  -- the symbol must be plain identifiers (`admits` already requires this of the labels).
  if let some l := (Kraken.Program.labels w).find? (!IntProfile.labelOk ·) then
    throwError "asm_extern: the label {repr l} is not an assembler identifier"
  let sym := symbolFor decl
  unless Emit.validSymbol sym do
    throwError "asm_extern: `{sym}` is not a valid assembler symbol name"
  let body := Kraken.X64.toATT w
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
    -- On any error, drop every declaration and entry the attribute added (the certificate
    -- included), so that a rejected `foo` leaves no `foo._asm_verified` behind.
    let env ← getEnv
    try withoutExporting (addAsmExtern decl spec).run'
    catch e => setEnv env; throw e
}

end AsmExternal
