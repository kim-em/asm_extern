/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Certify
public import AsmExtern.Include
public meta import AsmExtern.Certify
public meta import AsmExtern.Include
public meta import AsmExtern.Manifest
public meta import AsmExtern.Classify
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ExportAttr
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.NameMangling
public meta import Lean.Compiler.BorrowedAnnotation
public meta import Lean.Compiler.LCNF.ToDecl
public meta import Lean.Elab.InfoTree.Main
public meta import Lean.Elab.Term
public meta import AsmExtern.Spec
public meta import AsmExtern.Emit
public meta import AsmExtern.Fallback
public meta import Lean.Compiler.Options

/-!
# The `@[asm_extern spec]` attribute

```
theorem foo.spec : AsmExtern.Implements prog "foo" foo.prototype := ...
@[asm_extern foo.spec] def foo := foo.prototype
```

It checks that:
1. `foo.spec` is a theorem (not an axiom) stating `Implements prog entry f`, with
   `(stack := d)` and `(stackArgs := k)` where they are not `0`, optionally under the premise
   `System.Platform.numBits = 64`, which is accepted only for a signature with `USize` or `ISize`;
2. the stack budget is a numeral `d ≤ maxStack`, and the number of stack argument words a
   numeral `k`, which must be the signature's (`Signature.stackWords`: the integer arguments
   after the sixth and the SSE ones after the eighth) and at most `maxStackArgs`;
3. kernel checking is not disabled;
4. `foo.spec` depends only on `propext`, `Classical.choice` and `Quot.sound`;
5. `foo` is defined as a constant `P` (the *prototype*, up to eta), whose type is supported
   (`AsmExtern.Classify`: the scalar types `UInt8`…`UInt64`, `Bool`, `USize`, `Int8`…`Int64`,
   `ISize` and `Char`, `Float32` and `Float`, enumerations, structures with one relevant field,
   erased `Prop` and type arguments, and borrowed objects; at least one argument that is not
   erased, since a nullary extern is declared as a C variable; `USize` and `ISize` only when the
   elaborating Lean reports `System.Platform.numBits = 64`); the spec's type and
   calling-convention instance are the canonical ones for `foo`'s type, and `f` is definitionally
   equal to `foo`;
6. neither `foo` nor `P` has a compiler override visible here: `@[implemented_by]`, `@[extern]`,
   `@[export]`, or a `@[csimp]` lemma whose left-hand side it is. This is hygiene, not part of the
   guarantee: a module compiled later can still add one.

It then freezes the program to a literal and adds, with forced kernel checking
(`AsmExtern.Certify`), `foo._asm_frozen`, `foo._asm_subset`, `foo._asm_layout` and the
certificate `foo._asm_verified : Certified <literal> "<entry>" foo d k`, whose axioms are
audited. For a signature with `USize` or `ISize` the certificate is
`System.Platform.numBits = 64 → Certified …`, whether or not the spec has the premise. It
checks the compiler's lowering of `foo` against the expected signature, decodes the literal back
from the certificate's type, prints it with the emitter (`AsmExtern.Emit.emit`), and stores the
manifest (`AsmExtern.Manifest`) as
`foo._asm_manifest : String`. Finally it marks `foo` as `@[extern "asm_extern_<foo>"]`.

**In-place routines.** For a signature whose first argument is an owned `ByteArray` and whose
result is a `ByteArray` (`Manifest.Signature.isInPlace`; every other object argument borrowed),
the spec must state `ImplementsInPlace prog entry F C f`, with `F` the string literal
`fallbackSymbolFor foo` (`asm_extern__fallback_` and the mangled name of `foo`) and `C` the
capability set of the program's rows (`[]`, or for a routine behind the CPU feature gate the set
its gate's flag stands for). The program is admitted by `Profile.admitsInPlace` on `rdi`, the
certificate is `foo._asm_verified : CertifiedInPlace <literal> "<entry>" F foo d k C`, and the
attribute adds the
fallback wrapper

```
set_option compiler.exportBorrowAnnotation true in
@[export F] def foo._asm_fallback (x₁ … xₙ) := P x₁ … xₙ
```

with `foo`'s type and binders, so that its C function has exactly the extern's ABI: the first
argument owned, the other object arguments borrowed, as `foo`'s type marks them (checked against
the final signature). The wrapper is compiled with the routine (`compiler.postponeCompile` is
refused), and its compiled code must not call `foo` or another routine. The routine's one jump out of the program, `jmp F`, reaches
it. The manifest records `F`, the wrapper and the owned register.

The Lake facet `asm_extern.o` does not read anything out of the `.olean` itself: the reader
(`asm_extern_read`) imports the module, checks that registrations, certificates and manifests
correspond, and hands the facet the certified literal, which the object check compares with the
assembled object.
-/

open Lean Meta

public section

namespace AsmExtern

/-- `@[asm_extern foo.spec] def foo := foo.prototype` makes the compiled code of `foo` the
assembly routine that `foo.spec` proves correct, while the kernel still sees `foo = foo.prototype`.

`foo.spec` must be a theorem `Implements prog "entry" foo.prototype` (optionally with
`(stack := d)`, and `(stackArgs := k)` when the signature passes arguments on the stack), proved
without `sorry` and using only the standard axioms. The attribute checks that the signature is
supported and that the program is in the profile, freezes `prog`, and emits its object code into
the build, where it is linked as the symbol Lean calls for `foo`.

```
def foo.prototype (x : UInt64) : UInt64 := x + x
def prog : Program := ⸨prog|
foo:
  leaq (%rdi,%rdi), %rax
  ret⸩
theorem foo.spec : Implements prog "foo" foo.prototype := by asm_exec
@[asm_extern foo.spec] def foo := foo.prototype
```

See the manual: https://kim-em.github.io/asm_extern/ -/
syntax (name := asm_extern) "asm_extern " ident : attr

/-- The names of the manifests (`foo._asm_manifest`) added in each module, for in-Lean tools. The
build does not use it: the reader finds manifests by name in the imported environment. -/
meta initialize manifestExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.flatten
  }

/-- The prototype of each `@[asm_extern]` declaration, for `#eval` (`AsmExtern.Eval`), which
runs it in place of the declaration. The build does not use it. -/
meta initialize prototypeExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (d, p) => m.insert d p
    addImportedFn := fun as => as.foldl (fun m es => es.foldl (fun m (d, p) => m.insert d p) m) {}
  }

/-! ## Testing options

Each makes the attribute record something wrong, so that a fixture can show that a later check (the
reader, the object check or the facet) catches it. -/

meta register_option asm_extern.testing.jointFault : Bool := {
  defValue := false
  descr := "(testing) change one immediate in both the manifest's program and the emitted source"
}

meta register_option asm_extern.testing.emitterFault : Bool := {
  defValue := false
  descr := "(testing) change one immediate in the emitted source only"
}

meta register_option asm_extern.testing.perturbSignature : Bool := {
  defValue := false
  descr := "(testing) record wrong borrow bits in the manifest's expected signature"
}

meta register_option asm_extern.testing.perturbPrototype : Bool := {
  defValue := false
  descr := "(testing) record a wrong C prototype in the manifest"
}

meta register_option asm_extern.testing.dropCertificate : Bool := {
  defValue := false
  descr := "(testing) keep the extern registration, but add neither the certificate nor the manifest"
}

meta register_option asm_extern.testing.skipLoweringCheck : Bool := {
  defValue := false
  descr := "(testing) skip the early lowering check (`checkLowering`)"
}

meta register_option asm_extern.testing.manifestFault : String := {
  defValue := ""
  descr := "(testing) record one wrong field, or add an incomplete or wrongly shaped triple: \
    `decl`, `module`, `certificate`, `symbol`, `inputs`, `capabilities`, `dropManifest`, \
    `dropExtern`, `manifestOnly`, `externBackend`"
}

meta register_option asm_extern.testing.skipPrototypeOverrideCheck : Bool := {
  defValue := false
  descr := "(testing) skip the check for compiler overrides on the declaration and its prototype"
}

meta register_option asm_extern.testing.assume32Bit : Bool := {
  defValue := false
  descr := "(testing) treat the elaborating platform as 32-bit, so that a `USize` signature is \
    refused. It can only make the attribute stricter"
}

meta register_option asm_extern.testing.dropPremise : Bool := {
  defValue := false
  descr := "(testing) state the certificate of a `USize` or `ISize` signature without its premise \
    `System.Platform.numBits = 64`, which the reader must reject"
}

meta register_option asm_extern.testing.recordPrototype : String := {
  defValue := ""
  descr := "(testing) record this name, rather than the definition's value, as the prototype"
}

/-! ## Types and signatures -/

/-- The platform width that the elaborating Lean reports (`System.Platform.numBits`, computed by
the runtime), or 32 under `asm_extern.testing.assume32Bit`. -/
meta def platformBits : MetaM Nat := do
  if asm_extern.testing.assume32Bit.get (← getOptions) then return 32
  return System.Platform.numBits

/-- `USize` and `ISize` are accepted only on a 64-bit platform: their
canonical encoding is the extension to 64 bits, which covers every register value only when
`System.Platform.numBits = 64` (`usize_toUInt64_surj`). -/
meta def checkUSizePlatform (decl : Name) (sig : Manifest.Signature) : MetaM Unit := do
  let some t := (sig.passed.push sig.resultParam).find? (·.ty.isPlatformWidth) | return
  let bits ← platformBits
  unless bits == 64 do
    throwError "asm_extern: `{decl}` has `{t.ty.leanName}` in its signature, but this Lean reports \
      `System.Platform.numBits = {bits}`; `{t.ty.leanName}` is supported only where it is 64 bits \
      wide"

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

/-- The number of stack argument words in `spec`'s statement: a numeral, like the budget. -/
meta def stackArgCount (spec : Name) (e : Expr) : MetaM Nat := do
  match e.consumeMData with
  | .lit (.natVal n) => return n
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat [])) (.lit (.natVal n))) inst =>
    match inst with
    | .app (.const ``instOfNatNat []) (.lit (.natVal m)) => if n == m then return n
    | _ => pure ()
    throwError "asm_extern: the number of stack arguments in `{spec}` must be a numeral, but \
      `{e}` is elaborated with the instance{indentExpr inst}\nrather than `instOfNatNat {n}`"
  | _ => throwError "asm_extern: the number of stack arguments in `{spec}` must be a numeral, \
      but it is{indentExpr e}"

/-- The C symbol for the assembly implementation of `decl`. -/
meta def symbolFor (decl : Name) : String := decl.mangle "asm_extern_"

/-- The conditions for adding the fallback wrapper of the in-place routine `decl`, checked before
the certificate: the wrapper is compiled now (`compiler.postponeCompile` is not set), its name
`decl._asm_fallback` is free, and no declaration is exported as the fallback symbol `fb`. -/
meta def checkFallbackFree (decl : Name) (fb : String) : MetaM Unit := do
  let w := Manifest.wrapperFor decl
  if Compiler.compiler.postponeCompile.get (← getOptions) then
    throwError "asm_extern: `{decl}` is an in-place routine, and its fallback wrapper must be \
      compiled with the routine, but `compiler.postponeCompile` is set"
  if (← getEnv).contains w then
    throwError "asm_extern: `{w}`, the name of the fallback wrapper of `{decl}`, is already declared"
  let others := Fallback.exportersOf (← getEnv) fb
  unless others.isEmpty do
    throwError "asm_extern: the fallback symbol `{fb}` of `{decl}` is already the export name of \
      `{others[0]!}`"

/-- Add the fallback wrapper of the in-place routine `decl` with prototype `proto` and signature
`sig`: `decl._asm_fallback`, of `decl`'s type, defined as `fun xs => proto xs` over `decl`'s own
binders, exported as `fb`, and compiled with `compiler.exportBorrowAnnotation`, so that its C
function takes the first argument owned and the other object arguments borrowed, as `decl`'s type
declares them. The wrapper is compiled now, not later (`compiler.postponeCompile` is refused), and
the reader refuses a compiler override of the prototype in the module's final environment. Its
final signature must then be `sig`, and its compiled code must not reach `decl` or any other
routine (`Fallback.reachesRoutine`, which the reader runs again on the final environment). The
`@[extern]` and `@[implemented_by]` attributes of the declarations that the prototype calls are
trusted, as for any compiled Lean code: an `@[extern "c_sym"]` added to one of them later changes
what the wrapper's C code calls. -/
meta def addFallbackWrapper (decl proto : Name) (type : Expr) (fb : String)
    (sig : Manifest.Signature) : MetaM Unit := do
  let w := Manifest.wrapperFor decl
  let value ← forallTelescope type fun xs _ => mkLambdaFVars xs (mkAppN (mkConst proto) xs)
  let d : Declaration := .defnDecl {
    name := w, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addCheckedDecl d m!"the fallback wrapper `{w}`" m!"internal error"
  match exportAttr.setParam (← getEnv) w (.mkSimple fb) with
  | .ok env => setEnv env
  | .error msg => throwError "asm_extern: {msg}"
  withOptions (fun o => o.setBool `compiler.exportBorrowAnnotation true) do
    compileDecl d
  unless ← Fallback.hasCode w do
    throwError "asm_extern: the fallback wrapper `{w}` of `{decl}` was not compiled"
  let some fs ← Compiler.LCNF.getImpureSignature? w
    | throwError "asm_extern: the fallback wrapper `{w}` of `{decl}` has no final signature"
  unless Fallback.finalMatches sig fs do
    throwError "asm_extern: the compiler passes the arguments of the fallback wrapper `{w}` of \
      `{decl}` differently from `{decl}`'s type: `{sig.text (impure := true)}` was expected"
  if let some path ← Fallback.reachesRoutine decl w then
    throwError "asm_extern: the compiled fallback wrapper `{w}` of `{decl}` calls the routine \
      `{path.back!}` ({" → ".intercalate (path.toList.map toString)}), which would jump back to \
      the fallback on every shared argument"

/-- The prototype of `decl`: its value, which must be a constant after eta-reduction. -/
meta def prototypeOf (decl : Name) (value : Expr) : MetaM Name := do
  match value.eta with
  | .const p [] =>
    if p == decl then
      throwError "asm_extern: `{decl}` must be defined as a different function, its prototype"
    return p
  | _ =>
    throwError "asm_extern: `{decl}` must be defined as its executable prototype, \
      `def {decl.getString!} := P` for a constant `P`, but its value is{indentExpr value}"

/-- A compiler override of `n` visible in `env`: the attribute or lemma, and what
compiled calls to `n` run instead. -/
meta def overrideOf (env : Environment) (n : Name) : Option (MessageData × MessageData) :=
  if let some q := Compiler.getImplementedBy? env n then
    some (m!"`@[implemented_by {q}]`", m!"`{q}`")
  else if let some e := (Compiler.CSimp.ext.getState env).map.find? n then
    some (m!"the `@[csimp]` lemma `{e.thmName} : {e.fromDeclName} = {e.toDeclName}`",
      m!"`{e.toDeclName}`")
  else if isExtern env n then
    some (m!"`@[extern]`", m!"its external implementation")
  else if let some x := getExportNameFor? env n then
    some (m!"`@[export {x}]`", m!"whatever defines the C symbol `{x}`")
  else none

/-- The lowering check: lower `decl`, with the extern
registration it is about to get, as the compiler will, and compare its parameters with the
expected pure types and borrow flags. -/
meta def checkLowering (decl : Name) (sym : String) (sig : Manifest.Signature)
    (names : Array Name) : MetaM Unit := do
  let ignoreBorrow := (← getOptions).getBool `compiler.ignoreBorrowAnnotation false
  let lowered ← withoutModifyingEnv do
    let externData : ExternAttrData := { entries := [.standard `all sym] }
    match externAttr.setParam (← getEnv) decl externData with
    | .ok env => setEnv env
    | .error msg => throwError "asm_extern: {msg}"
    Compiler.LCNF.toDecl decl |>.run
  unless lowered.params.size == sig.params.size do
    throwError "asm_extern: the compiler lowers `{decl}` with {lowered.params.size} parameters, \
      but its type has {sig.params.size}"
  for h : i in [0:sig.params.size] do
    let p := sig.params[i]
    let q := lowered.params[i]!
    let name := names[i]!
    -- The compiler's pure type: the type itself for a scalar or an enumeration, the structure
    -- applied to its (partly erased) parameters, `lcErased` for a proof, or `Type` for a type
    -- argument (erased only in the final signature).
    let ok := match p.kind with
      | .scalar => q.type.consumeMData == mkConst p.ty.leanName
      | .enum => q.type.consumeMData == mkConst p.type
      | .struct => q.type.consumeMData.getAppFn.constName? == some p.type
      | .erased => q.type.consumeMData == mkConst ``lcErased
      | .type => q.type.consumeMData == mkSort 1
      | .object => q.type.consumeMData == Manifest.objectTypeExpr p.type
    unless ok do
      throwError "asm_extern: the compiler lowers parameter `{name}` of `{decl}` to the type\
        {indentExpr q.type}\nbut its type is `{p.leanText}`"
    unless q.borrow == p.borrow do
      let how (b : Bool) := if b then "borrowed" else "owned"
      let why := if ignoreBorrow then " (`compiler.ignoreBorrowAnnotation` is set)" else ""
      throwError "asm_extern: the compiler will pass parameter `{name}` of `{decl}` as \
        {how q.borrow}{why}, but its type marks it {how p.borrow}\
        {if p.borrow then " (`@&`)" else ""}"

/-! ## Faults, for the testing options -/

/-- Add one to the first immediate operand of an `add`/`sub`/`mov` (for fault fixtures). -/
meta def perturbImm (p : Program) : Option Program := Id.run do
  let bump (c : ConstExpr) : Option ConstExpr := match c with
    | .int64 i => some (.int64 (i + 1))
    | _ => none
  let mut out : Array Directive := #[]
  let mut done := false
  for d in p do
    let d' : Directive := if done then d else match d with
      | .instr (.regular aw w (.add dst (.imm c))) =>
        (bump c).map (fun c => .instr (.regular aw w (.add dst (.imm c)))) |>.getD d
      | .instr (.regular aw w (.sub dst (.imm c))) =>
        (bump c).map (fun c => .instr (.regular aw w (.sub dst (.imm c)))) |>.getD d
      | .instr (.regular aw w (.mov dst (.imm c))) =>
        (bump c).map (fun c => .instr (.regular aw w (.mov dst (.imm c)))) |>.getD d
      | _ => d
    if !done && !(decide (d' = d)) then done := true
    out := out.push d'
  return if done then some out.toList else none

/-! ## The attribute -/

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
  let stmt := (← instantiateMVars thm.type).consumeMData
  -- An optional premise `System.Platform.numBits = 64 → …`.
  let (specPremised, stmt) ← match stmt with
    | .forallE _ a b _ =>
      if !b.hasLooseBVars && (← isDefEq a Manifest.platformPremise) then
        pure (true, b.consumeMData)
      else pure (false, stmt)
    | _ => pure (false, stmt)
  let notSpec {β} : MetaM β := throwError "asm_extern: `{spec}` must state \
    `AsmExtern.Implements prog entry f (stack := d)`, or `AsmExtern.ImplementsInPlace prog entry \
    fb [] f (stack := d)` for an in-place routine, but its type is{indentExpr thm.type}"
  let (α, inst, prog, entry, fbSpec, f, stack, stackArgs) ← match stmt.getAppFn, stmt.getAppArgs with
    | .const n [_], #[α, inst, prog, entry, f, stack, stackArgs] =>
      if n == ``Implements then pure (α, inst, prog, entry, none, f, stack, stackArgs) else notSpec
    | .const n [_], #[β, inst, prog, entry, fb, caps, f, stack, stackArgs] =>
      if n == ``ImplementsInPlace then
        pure (β, inst, prog, entry, some (fb, caps), f, stack, stackArgs)
      else notSpec
    | _, _ => notSpec
  let d ← stackBudget spec stack
  unless d ≤ maxStack do
    throwError "asm_extern: the stack budget in `{spec}` is {d} bytes, but at most {maxStack} \
      bytes (one guard page) are supported"
  checkKernelEnabled
  if thm matches .axiomInfo _ then
    unless getOriginalConstKind? env spec matches some .thm do
      throwError "asm_extern: `{spec}` is an axiom"
  auditAxioms spec
  -- The prototype and the type.
  let proto ← prototypeOf decl info.value
  let cls ← Classify.classify info.type
  let (sig, names) := (cls.sig, cls.names)
  if sig.passed.isEmpty then
    if sig.params.isEmpty then
      throwError "asm_extern: `{decl}` takes no arguments. Nullary functions are not supported: \
        Lean's C backend declares a nullary extern as a variable, not a function."
    throwError "asm_extern: `{decl}` takes only `Prop` arguments, which are erased, so its C \
      function has no parameters. Nullary functions are not supported."
  let k ← stackArgCount spec stackArgs
  if k != sig.stackWords then
    throwError "asm_extern: `{decl}` passes {sig.stackWords} argument words on the stack (the \
      integer arguments after the sixth and the `Float32` and `Float` ones after the eighth), but \
      `{spec}` states `(stackArgs := {k})`"
  unless k ≤ maxStackArgs do
    throwError "asm_extern: `{decl}` passes {k} argument words on the stack, but at most \
      {maxStackArgs} are supported"
  checkUSizePlatform decl sig
  if specPremised && !sig.hasPlatformWidth then
    throwError "asm_extern: `{spec}` is stated under `System.Platform.numBits = 64`, but the \
      signature of `{decl}` has no `USize` or `ISize`; state it without the premise"
  let some protoInfo := env.find? proto | throwError "asm_extern: unknown constant `{proto}`"
  unless ← isDefEq protoInfo.type info.type do
    throwError "asm_extern: the prototype `{proto}` of `{decl}` has type{indentExpr protoInfo.type}\n\
      but `{decl}` has type{indentExpr info.type}"
  -- An in-place signature needs an in-place spec, with the fallback symbol of `decl`.
  let fb := Manifest.fallbackSymbolFor decl
  let inPlace ← match sig.isInPlace, fbSpec with
    | false, none => pure none
    | true, some (e, _) =>
      unless e.consumeMData == mkStrLit fb do
        throwError "asm_extern: the fallback symbol in `{spec}` must be the string literal \
          \"{fb}\", the export name of the fallback wrapper of `{decl}`, but it is{indentExpr e}"
      pure (some fb)
    | true, none => throwError "asm_extern: `{decl}` takes an owned `ByteArray` and returns a \
        `ByteArray`, so it is an in-place routine, and `{spec}` must state \
        `AsmExtern.ImplementsInPlace prog entry \"{fb}\" [] f`"
    | false, some _ => throwError "asm_extern: `{spec}` states `AsmExtern.ImplementsInPlace`, but \
        `{decl}` is not an in-place routine: its first argument must be an owned `ByteArray` and \
        its result a `ByteArray`"
  let (canonTy, canonical) := cls.fn
  let fnTy ← if inPlace.isSome then mkArrow (mkConst ``ByteArray) α else pure α
  unless ← isDefEq fnTy info.type do
    throwError "asm_extern: `{spec}` is about a function of type{indentExpr fnTy}\n\
      but `{decl}` has type{indentExpr info.type}"
  unless ← isDefEq inst canonical do
    throwError "asm_extern: `{spec}` uses a non-standard calling-convention instance{indentExpr inst}"
  unless ← withTransparency .all <| isDefEq f (mkConst decl) do
    throwError "asm_extern: `{spec}` is about{indentExpr f}\n\
      which is not definitionally equal to `{decl}`"
  let opts ← getOptions
  -- Hygiene: no compiler override on `foo` or `P`.
  unless asm_extern.testing.skipPrototypeOverrideCheck.get opts do
    for (n, what) in [(proto, m!"the prototype `{proto}`"), (decl, m!"`{decl}`")] do
      if let some (attr, runs) := overrideOf env n then
        throwError "asm_extern: {what} has a compiler override ({attr}); the difftest would run \
          {runs}, not `{n}`"
  let dropPremise := asm_extern.testing.dropPremise.get opts
  if dropPremise && specPremised then
    throwError "asm_extern: (testing) `dropPremise` needs a spec without the premise"
  if let some fb := inPlace then checkFallbackFree decl fb
  let envBefore ← getEnv
  -- The freeze, the subset, the layout and the certificate, all checked by the kernel.
  let (cert, v) ← certify decl spec canonTy canonical prog entry d k
    (premised := sig.hasPlatformWidth && !dropPremise) (specPremised := specPremised)
    (level := sig.fnLevel) (inPlace := inPlace) (capsSpec := fbSpec.map (·.2))
  -- Emit from the literal in the certificate's type, decoded syntactically; the evaluated value
  -- is only used for a sanity check.
  let (w, entryStr, fbCert) ← readCertificate cert
  unless decide (w = v) && fbCert == inPlace do
    throwError "asm_extern: internal error: the decoded literal differs from the evaluated program"
  let sym := symbolFor decl
  -- Part 1 of the signature checks.
  unless asm_extern.testing.skipLoweringCheck.get opts do
    checkLowering decl sym sig names
  -- Print with the emitter (`AsmExtern.Emit`): it admits the program again and names every
  -- label `.L<sym>_<k>`, so no label text of the program reaches the assembler.
  let fault (on : Bool) : MetaM Program := do
    unless on do return w
    let some p := perturbImm w
      | throwError "asm_extern: (testing) the program has no immediate operand to change"
    return p
  let recorded ← fault (asm_extern.testing.jointFault.get opts)
  let emitted ← if asm_extern.testing.emitterFault.get opts then fault true else pure recorded
  let module := (← getEnv).mainModule
  -- The capability set: that of the certified literal (`Certify.certify` admits one only in a
  -- gated in-place routine, and checks it against the spec's).
  let caps := Profile.capsOf w
  let src ← match Emit.emit sym decl.toString module.toString emitted entryStr caps d k
      (inPlace.map (·, .rdi)) with
    | .ok src => pure src
    | .error e => throwError "asm_extern: the emitter rejects the certified program: {e}"
  let sigRecorded := if asm_extern.testing.perturbSignature.get opts then
      { sig with params := sig.params.map fun p => { p with borrow := !p.borrow } }
    else sig
  let cProto := if asm_extern.testing.perturbPrototype.get opts then
      let wrong := if sig.result == .uint32 then "uint64_t" else "uint32_t"
      s!"{wrong} {sym}({", ".intercalate (sig.passed.toList.map (·.cType))});"
    else sig.cPrototype sym
  let protoRecorded := match asm_extern.testing.recordPrototype.get opts with
    | "" => proto
    | s => s.toName
  -- The `include_asm` records of the spec's statement and of the definitions it uses.
  let inputs ← match inputsIn (← getEnv) #[← instantiateMVars thm.type] with
    | .ok i => pure i
    | .error e => throwError "asm_extern: {e}"
  -- The fallback wrapper, which the routine's jump to `fb` reaches.
  if let some fb := inPlace then
    addFallbackWrapper decl proto info.type fb sig
  let mfault := asm_extern.testing.manifestFault.get opts
  let manifest : Manifest.Manifest := {
    module := if mfault == "module" then `Other.Module else module,
    decl := if mfault == "decl" then decl ++ `other else decl,
    symbol := if mfault == "symbol" then sym ++ "_other" else sym,
    caps := if mfault == "capabilities" then (if caps.isEmpty then [.bmi2] else []) else caps,
    stack := d, entry := entryStr, program := recorded,
    signature := sigRecorded, cPrototype := cProto, prototype := protoRecorded, spec,
    certificate := if mfault == "certificate" then decl ++ `_asm_other else cert,
    inputs := if mfault == "inputs" then #[] else inputs, source := src,
    sourceSha256 := Sha256.ofString src,
    inPlace := inPlace.map fun fb =>
      { fallback := fb, wrapper := Manifest.wrapperFor decl, owned := .rdi } }
  let text ← match manifest.render with
    | .ok t => pure t
    | .error e => throwError "asm_extern: cannot encode the manifest: {e}"
  if asm_extern.testing.dropCertificate.get opts || mfault == "manifestOnly" then
    setEnv envBefore
  if mfault == "dropManifest" || asm_extern.testing.dropCertificate.get opts then
    pure ()
  else
    let manifestName := decl ++ `_asm_manifest
    addCheckedDecl (.defnDecl {
        name := manifestName, levelParams := [], type := mkConst ``String,
        value := mkStrLit text, hints := .opaque, safety := .safe })
      m!"the manifest of `{decl}`" m!"internal error"
    modifyEnv (addNoncomputable · manifestName)
    modifyEnv (manifestExt.addEntry · manifestName)
  if mfault == "dropExtern" || mfault == "manifestOnly" then return
  let externData : ExternAttrData :=
    { entries := [.standard (if mfault == "externBackend" then `c else `all) sym] }
  match externAttr.setParam (← getEnv) decl externData with
  | .ok env => setEnv env
  | .error msg => throwError "asm_extern: {msg}"
  modifyEnv (prototypeExt.addEntry · (decl, proto))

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

end AsmExtern
