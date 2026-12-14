/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Certify
public import AsmExternal.Include
public meta import AsmExternal.Certify
public meta import AsmExternal.Include
public meta import AsmExternal.Manifest
public meta import AsmExternal.Classify
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ExportAttr
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.NameMangling
public meta import Lean.Compiler.BorrowedAnnotation
public meta import Lean.Compiler.LCNF.ToDecl
public meta import Lean.Elab.InfoTree.Main
public meta import Lean.Elab.Term
public meta import AsmExternal.Spec
public meta import AsmExternal.Emit

/-!
# The `@[asm_extern spec]` attribute

```
theorem foo_spec : AsmExternal.Implements prog "foo" foo_prototype := ...
@[asm_extern foo_spec] def foo := foo_prototype
```

In the order of `docs/soundness.md` §12, it checks that:
1. `foo_spec` is a theorem (not an axiom) stating `Implements prog entry f` (or
   `Implements (stack := d) prog entry f`), for the integer profile `int-v1`, or
   `ImplementsFloat prog entry f` (with `(stack := d)` and `(stackArgs := k)`), for the float
   profile `float-v1` (`docs/floats.md`, `docs/stack.md`), optionally under the premise
   `System.Platform.numBits = 64`, which is accepted only for a signature with `USize` or `ISize`;
2. the stack budget is a numeral `d ≤ maxStack`, and the number of stack argument words a
   numeral `k`, which must be the signature's (`Signature.stackWords`: the integer arguments
   after the sixth and the SSE ones after the eighth) and at most `maxStackArgs`;
3. kernel checking is not disabled;
4. `foo_spec` depends only on `propext`, `Classical.choice` and `Quot.sound`;
5. `foo` is defined as a constant `P` (the *prototype*, up to eta), whose type is supported
   (`AsmExternal.Classify`: the scalar types `UInt8`…`UInt64`, `Bool`, `USize`, `Int8`…`Int64`,
   `ISize` and `Char`, enumerations, structures with one relevant field, erased `Prop`
   arguments, and `Float32` and `Float` in the float profile; at least one argument that is not
   erased, since a nullary extern is declared as a C variable; in the integer profile at most six
   integer arguments, which are all passed in registers; in the float profile any further
   arguments are passed on the stack; `USize` and `ISize` only when the elaborating Lean reports
   `System.Platform.numBits = 64`, `docs/soundness.md` §2.4); the spec's type and
   calling-convention instance are the canonical ones for `foo`'s type, and `f` is definitionally
   equal to `foo`;
6. neither `foo` nor `P` has a compiler override visible here: `@[implemented_by]`, `@[extern]`,
   `@[export]`, or a `@[csimp]` lemma whose left-hand side it is. This is hygiene, not part of the
   guarantee (`docs/soundness.md` §1, §12): a module compiled later can still add one.

It then freezes the program to a literal and adds, with forced kernel checking
(`AsmExternal.Certify`), `foo._asm_frozen`, `foo._asm_subset`, `foo._asm_layout` and the
certificate `foo._asm_verified : Certified <literal> "<entry>" foo d` (`CertifiedFloat` for the
float profile, whose `foo._asm_layout` is `floatLayoutOk <literal> = true`), whose axioms are
audited. For a signature with `USize` or `ISize` the certificate is
`System.Platform.numBits = 64 → Certified …`, whether or not the spec has the premise
(`docs/soundness.md` §2.4). It
checks the compiler's lowering of `foo` against the expected signature (`docs/soundness.md` §10,
part 1), decodes the literal back from the certificate's type, prints it with the emitter
(`AsmExternal.Emit.emit`), and stores the manifest (`AsmExternal.Manifest`) as
`foo._asm_manifest : String`. Finally it marks `foo` as `@[extern "asm_extern_<foo>"]`.

The Lake facet `asm_extern.o` does not read anything out of the `.olean` itself: the reader
(`asm_extern_read`) imports the module, checks that registrations, certificates and manifests
correspond, and hands the facet the certified literal, which the object check compares with the
assembled object.
-/

open Lean Meta

public section

namespace AsmExternal

/-- Syntax for `@[asm_extern spec]`. -/
syntax (name := asm_extern) "asm_extern " ident : attr

/-- The names of the manifests (`foo._asm_manifest`) added in each module, for in-Lean tools. The
build does not use it: the reader finds manifests by name in the imported environment. -/
meta initialize manifestExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.flatten
  }

/-- The prototype of each `@[asm_extern]` declaration, for `#eval` (`AsmExternal.Eval`), which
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
  descr := "(testing) skip the early lowering check (`docs/soundness.md` §10, part 1)"
}

meta register_option asm_extern.testing.manifestFault : String := {
  defValue := ""
  descr := "(testing) record one wrong field, or add an incomplete or wrongly shaped triple: \
    `decl`, `module`, `certificate`, `symbol`, `inputs`, `dropManifest`, `dropExtern`, \
    `manifestOnly`, `externBackend`"
}

meta register_option asm_extern.testing.skipPrototypeOverrideCheck : Bool := {
  defValue := false
  descr := "(testing) skip the check for compiler overrides on the declaration and its prototype \
    (`docs/soundness.md` §12, check 6)"
}

meta register_option asm_extern.testing.assume32Bit : Bool := {
  defValue := false
  descr := "(testing) treat the elaborating platform as 32-bit, so that a `USize` signature is \
    refused (`docs/soundness.md` §2.4). It can only make the attribute stricter"
}

meta register_option asm_extern.testing.dropPremise : Bool := {
  defValue := false
  descr := "(testing) state the certificate of a `USize` or `ISize` signature without its premise \
    `System.Platform.numBits = 64`, which the reader must reject (`docs/soundness.md` §2.4)"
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

/-- `USize` and `ISize` are accepted only on a 64-bit platform (`docs/soundness.md` §2.4): their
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

/-- The prototype of `decl`: its value, which must be a constant after eta-reduction (§12,
check 5). -/
meta def prototypeOf (decl : Name) (value : Expr) : MetaM Name := do
  match value.eta with
  | .const p [] =>
    if p == decl then
      throwError "asm_extern: `{decl}` must be defined as a different function, its prototype"
    return p
  | _ =>
    throwError "asm_extern: `{decl}` must be defined as its executable prototype, \
      `def {decl.getString!} := P` for a constant `P`, but its value is{indentExpr value}"

/-- A compiler override of `n` visible in `env` (§12, check 6): the attribute or lemma, and what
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

/-- Part 1 of the signature checks (`docs/soundness.md` §10): lower `decl`, with the extern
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
  -- The statement selects the profile: `Implements` is `int-v1`, `ImplementsFloat` `float-v1`.
  let stmt := (← instantiateMVars thm.type).consumeMData
  -- An optional premise `System.Platform.numBits = 64 → …` (`docs/soundness.md` §2.4).
  let (specPremised, stmt) ← match stmt with
    | .forallE _ a b _ =>
      if !b.hasLooseBVars && (← isDefEq a Manifest.platformPremise) then
        pure (true, b.consumeMData)
      else pure (false, stmt)
    | _ => pure (false, stmt)
  let (float, α, inst, prog, entry, f, stack, stackArgs?) ← match stmt.getAppFn,
      stmt.getAppArgs with
    | .const n [_], #[α, inst, prog, entry, f, stack] =>
      if n == ``Implements then pure (false, α, inst, prog, entry, f, stack, none)
      else throwError "asm_extern: `{spec}` must state \
        `AsmExternal.Implements prog entry f (stack := d)` or \
        `AsmExternal.ImplementsFloat prog entry f (stack := d)`, but its type is{indentExpr thm.type}"
    | .const n [_], #[α, inst, prog, entry, f, stack, stackArgs] =>
      if n == ``ImplementsFloat then pure (true, α, inst, prog, entry, f, stack, some stackArgs)
      else throwError "asm_extern: `{spec}` must state \
        `AsmExternal.Implements prog entry f (stack := d)` or \
        `AsmExternal.ImplementsFloat prog entry f (stack := d)`, but its type is{indentExpr thm.type}"
    | _, _ => throwError "asm_extern: `{spec}` must state \
        `AsmExternal.Implements prog entry f (stack := d)` or \
        `AsmExternal.ImplementsFloat prog entry f (stack := d)`, but its type is{indentExpr thm.type}"
  let d ← stackBudget spec stack
  unless d ≤ maxStack do
    throwError "asm_extern: the stack budget in `{spec}` is {d} bytes, but at most {maxStack} \
      bytes (the red zone) are supported"
  checkKernelEnabled
  if thm matches .axiomInfo _ then
    unless getOriginalConstKind? env spec matches some .thm do
      throwError "asm_extern: `{spec}` is an axiom"
  auditAxioms spec
  -- Check 5: the prototype and the type.
  let proto ← prototypeOf decl info.value
  let cls ← Classify.classify info.type
  let (sig, names) := (cls.sig, cls.names)
  if sig.passed.isEmpty then
    if sig.params.isEmpty then
      throwError "asm_extern: `{decl}` takes no arguments. Nullary functions are not supported: \
        Lean's C backend declares a nullary extern as a variable, not a function."
    throwError "asm_extern: `{decl}` takes only `Prop` arguments, which are erased, so its C \
      function has no parameters. Nullary functions are not supported."
  if !float && sig.hasSSE then
    throwError "asm_extern: `{decl}` has `Float32` or `Float` in its signature, which the integer \
      profile does not support: state the spec as \
      `AsmExternal.ImplementsFloat prog entry f (stack := d)`"
  if !float && sig.hasObject then
    throwError "asm_extern: `{decl}` has an object argument, which the integer profile does not \
      support: state the spec as `AsmExternal.ImplementsFloat prog entry f (stack := d)`"
  let (nInt, _) := sig.counts
  if !float && nInt > 6 then
    throwError "asm_extern: `{decl}` takes {nInt} integer arguments; the integer profile passes \
      at most 6, in registers. Further arguments are passed on the stack, which only the float \
      profile reads: state the spec as \
      `AsmExternal.ImplementsFloat prog entry f (stackArgs := {sig.stackWords})`"
  let k ← match stackArgs? with
    | some e => stackArgCount spec e
    | none => pure 0
  if float && k != sig.stackWords then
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
  let (canonTy, canonical) := cls.fn float
  unless ← isDefEq α info.type do
    throwError "asm_extern: `{spec}` is about a function of type{indentExpr α}\n\
      but `{decl}` has type{indentExpr info.type}"
  unless ← isDefEq inst canonical do
    throwError "asm_extern: `{spec}` uses a non-standard calling-convention instance{indentExpr inst}"
  unless ← withTransparency .all <| isDefEq f (mkConst decl) do
    throwError "asm_extern: `{spec}` is about{indentExpr f}\n\
      which is not definitionally equal to `{decl}`"
  let opts ← getOptions
  -- Check 6 (hygiene): no compiler override on `foo` or `P`.
  unless asm_extern.testing.skipPrototypeOverrideCheck.get opts do
    for (n, what) in [(proto, m!"the prototype `{proto}`"), (decl, m!"`{decl}`")] do
      if let some (attr, runs) := overrideOf env n then
        throwError "asm_extern: {what} has a compiler override ({attr}); the difftest would run \
          {runs}, not `{n}`"
  let dropPremise := asm_extern.testing.dropPremise.get opts
  if dropPremise && specPremised then
    throwError "asm_extern: (testing) `dropPremise` needs a spec without the premise"
  let envBefore ← getEnv
  -- The freeze, the subset, the layout and the certificate, all checked by the kernel.
  let (cert, v) ← certify decl spec canonTy canonical prog entry d (float := float) k
    (premised := sig.hasPlatformWidth && !dropPremise) (specPremised := specPremised)
    (level := sig.fnLevel)
  -- Emit from the literal in the certificate's type, decoded syntactically; the evaluated value
  -- is only used for a sanity check.
  let (w, entryStr) ← readCertificate cert
  unless decide (w = v) do
    throwError "asm_extern: internal error: the decoded literal differs from the evaluated program"
  let sym := symbolFor decl
  -- Part 1 of the signature checks.
  unless asm_extern.testing.skipLoweringCheck.get opts do
    checkLowering decl sym sig names
  -- Print with the emitter (`AsmExternal.Emit`): it admits the program again and names every
  -- label `.L<sym>_<k>`, so no label text of the program reaches the assembler.
  let fault (on : Bool) : MetaM Program := do
    unless on do return w
    let some p := perturbImm w
      | throwError "asm_extern: (testing) the program has no immediate operand to change"
    return p
  let recorded ← fault (asm_extern.testing.jointFault.get opts)
  let emitted ← if asm_extern.testing.emitterFault.get opts then fault true else pure recorded
  let module := (← getEnv).mainModule
  let src ← match Emit.emit sym decl.toString module.toString emitted entryStr d k with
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
  let mfault := asm_extern.testing.manifestFault.get opts
  let manifest : Manifest.Manifest := {
    profile := if float then .float else .int,
    module := if mfault == "module" then `Other.Module else module,
    decl := if mfault == "decl" then decl ++ `other else decl,
    symbol := if mfault == "symbol" then sym ++ "_other" else sym,
    stack := d, entry := entryStr, program := recorded,
    signature := sigRecorded, cPrototype := cProto, prototype := protoRecorded, spec,
    certificate := if mfault == "certificate" then decl ++ `_asm_other else cert,
    inputs := if mfault == "inputs" then #[] else inputs, source := src,
    sourceSha256 := Sha256.ofString src }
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

end AsmExternal
