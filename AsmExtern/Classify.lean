/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Meta.Basic
public import Lean.Meta.InferType
public import Lean.Meta.Coe
public import Lean.Structure
public import Lean.Compiler.BorrowedAnnotation
public import Lean.Compiler.LCNF.ToImpureType
public import AsmExtern.Manifest

/-!
# Classifying a declaration's type

`classify ty` walks the type of an `@[asm_extern]` declaration and decides, for each parameter
and for the result, how Lean's C backend passes it:

* a type of the scalar table (`Manifest.Scalar`): `UInt8`…`UInt64`, `Bool`, `USize`, `Int8`…
  `Int64`, `ISize`, `Char`, `Float32` and `Float`;
* an *enumeration*, an inductive type with no parameters or indices and at least two
  constructors, none of which has a relevant field: passed as its constructor index, in a
  `uint8_t` (fewer than 2^8 constructors), `uint16_t` or `uint32_t`;
* a structure with exactly one relevant field (the compiler's `hasTrivialImpureStructure?`):
  passed as that field, which must itself be classified, and not be `Float32` or `Float`;
* a `Prop` argument: erased, with no C parameter;
* a type argument `(α : Type)`: erased, with no C parameter. Later types may mention it (a
  structure `S α` with one relevant field of a scalar type, say);
* a borrowed (`@&`) argument of an object type of `Manifest.objectTypes` (`ByteArray`,
  `FloatArray`, `String`, and `Array T` for `T` one of `UInt8`, `UInt32`, `UInt64` and `Float`),
  passed as a `lean_object*` (manual, "Object layouts"). An owned one is refused, and so is an
  object result: both need the runtime (`lean_dec`, an allocator);
* the one exception, an *in-place* signature (`Signature.isInPlace`): the first parameter is an
  owned `ByteArray` and the result is a `ByteArray`. The routine returns its argument, updated in
  place, or hands the call on to the compiled prototype, so it needs neither `lean_dec` nor an
  allocator. Its other object parameters are borrowed, and the rest of the type must not depend
  on the first parameter. A borrowed first parameter is refused: the routine would update the
  caller's object in place.

It builds the canonical type and instance of each (`Manifest.Canon`): the scalar's constant and
instance; `SysVScalar.enum E w E.ctorIdx`; `SysVScalar.ofField proj` with the field's canonical
instance; the `SysVObj` instance of an object type. `Manifest.canonFn` assembles them into the function type and the `SysVFn`
instance. The attribute and the reader run this same code, on the declaration's type, so the
certificate's type is checked against the declaration, not against the manifest.

Everything else is refused, with the reason: `Unit` and other one-constructor types (boxed
`lean_object*` carrying no information), monadic types, functions (closures), `Thunk` and `Task`,
type arguments other than `(α : Type)` (`Type 1`, `Type → Type`, a universe variable), and any type Lean passes as an object (`Nat`, `Option`, a structure with two
relevant fields, …). The classification is not trusted: the reader compares the compiler's final
signature with it (`asm_extern_read`).
-/

open Lean Meta

public section

namespace AsmExtern.Classify

open Manifest

def supported : String :=
  "UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, \
  enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, \
  type arguments `(α : Type)`, \
  Float32 and Float, and borrowed `@& ByteArray`, `@& FloatArray`, \
  `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` \
  arguments"

/-- A classified declaration type: the expected signature, the binder names, and the canonical
entries (with earlier parameters as loose bound variables). -/
structure Classified where
  sig : Signature
  names : Array Name
  params : List Canon
  result : Canon

/-- The canonical function type and instance (`canonFn`). For an in-place signature, those of
the parameters after the owned `ByteArray` and of the result: the type `β` and the `SysVFn β`
instance of `ImplementsInPlace` and `CertifiedInPlace`, about `f : ByteArray → β`. `classify`
checks that they do not depend on the first parameter. -/
def Classified.fn (c : Classified) : Expr × Expr :=
  if c.sig.isInPlace then canonFn c.params.tail c.result else canonFn c.params c.result

/-- Heads of monadic types that unfold (by `whnfR`) to function types. -/
def monadHeads : List Name := [``IO, ``BaseIO, ``EIO, ``ST, ``EST]

/-- `ty` is monadic: `IO α`, `BaseIO α`, `EIO ε α`, `ST σ α`, `EST ε σ α`, or an application
`m α` of a monad `m` that is not an inductive type (`StateM σ α`, `Id α`, …). -/
def isMonadic (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty.consumeMData
  if let .const n _ := ty.getAppFn then
    if monadHeads.contains n then return true
    if (← getEnv).find? n matches some (.inductInfo _) then return false
  try isMonadApp ty catch _ => return false

/-- The constructor fields of `ctor` are all proofs. -/
def ctorNullary (ctor : Name) : MetaM Bool := do
  let info ← getConstInfoCtor ctor
  forallTelescopeReducing info.type fun xs _ =>
    xs.allM fun x => do isProp (← inferType x)

/-- The scalar row of an enumeration with `n ≥ 2` constructors (`impureTypeForEnum`). -/
def enumScalar? (n : Nat) : Option (Scalar × Nat) :=
  if n < 2 ^ 8 then some (.uint8, 8)
  else if n < 2 ^ 16 then some (.uint16, 16)
  else if n < 2 ^ 32 then some (.uint32, 32)
  else none

/-- `idx` is the constructor index of the enumeration `ty` (head `n`): it has type `ty → Nat`,
and on each constructor, applied to proofs of its fields, it is the index the compiler passes
(`ConstructorVal.cidx`). A `ctorIdx` that the user defined (with `genCtorIdx` off) and that
differs from this is refused. Every value of `ty` is a constructor, so this fixes `idx`. -/
def checkCtorIdx (ty : Expr) (n idx : Name) (lvls : List Level) (ctors : List Name) :
    MetaM Unit := do
  let f := mkConst idx lvls
  let bad : MetaM Unit :=
    throwError "asm_extern: `{idx}` is not the constructor index of the enumeration `{n}`: on each \
      constructor it must be that constructor's index"
  unless ← isDefEq (← inferType f) (← mkArrow ty (mkConst ``Nat)) do bad
  for c in ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | bad
    let ok ← forallTelescopeReducing cv.type fun xs _ =>
      withTransparency .all <| isDefEq (mkApp f (mkAppN (mkConst c lvls) xs)) (mkNatLit cv.cidx)
    unless ok do bad

/-- `projFn` is the projection of field `i` of the structure `n`: its value is `fun ps s => s.i`
(`Expr.proj`). The structure metadata that names it is not trusted on its own. -/
def checkProjFn (n projFn : Name) (i : Nat) : MetaM Unit := do
  let bad : MetaM Unit :=
    throwError "asm_extern: `{projFn}` is not the projection of field {i} of `{n}`"
  let some (.defnInfo d) := (← getEnv).find? projFn | bad
  let ok ← lambdaTelescope d.value fun xs b => do
    let some s := xs.back? | return false
    return b == .proj n i s
  unless ok do bad

/-- Classify a value type `ty` (an argument that is not a proof, or the result): its parameter
record (not borrowed), its canonical type and its canonical `SysVScalar` or `SysVSSE` instance.
`what` names it in messages. -/
partial def classifyValue (ty : Expr) (what : MessageData) : MetaM (Param × Expr × Expr) := do
  if ← isMonadic ty then
    throwError "asm_extern: {what} has the monadic type{indentExpr ty}\nA routine computes a \
      pure function: write the prototype without the monad, and lift it with `pure` where it is \
      used. (`IO` and `EIO` results are allocated objects, and a `BaseIO` or `ST` function with a \
      scalar result is a pure function with an erased world token.)"
  let ty' ← whnfR ty
  if ty'.isSort || (← isTypeFormerType ty') then
    throwError "asm_extern: {what} is a type{indentExpr ty}\nOnly an argument `(α : Type)` is \
      supported as a type argument; it cannot be a result, and its type cannot be another \
      universe or a type former."
  if ty'.isForall then
    throwError "asm_extern: {what} is a function{indentExpr ty}\nLean passes a closure as a \
      `lean_object*`, and using it needs `lean_apply_*`, a call into the runtime, which a leaf \
      routine cannot make."
  let unsupported : MetaM (Param × Expr × Expr) :=
    throwError "asm_extern: unsupported type for {what}{indentExpr ty}\nSupported: {supported}."
  let .const n lvls := ty'.getAppFn | unsupported
  let args := ty'.getAppArgs
  if args.isEmpty && lvls.isEmpty then
    if let some s := Scalar.ofLeanName? n then
      return ({ ty := s, borrow := false }, ty', mkConst s.inst)
  if let some o := objectTypeName? ty' then
    if let some (_, inst) := objectTypes.find? (·.1 == o) then
      return ({ ty := .uint64, borrow := false, kind := .object, type := o }, objectTypeExpr o,
        mkConst inst)
  if n == ``Thunk || n == ``Task then
    throwError "asm_extern: {what} has type{indentExpr ty}\nForcing a `Thunk` or waiting for a \
      `Task` is a call into the runtime, which a leaf routine cannot make."
  let env ← getEnv
  let some (.inductInfo info) := env.find? n | unsupported
  if info.numParams == 0 && info.numIndices == 0 && !info.isRec && !info.isUnsafe &&
      (← info.ctors.allM ctorNullary) then
    match info.ctors.length with
    | 0 =>
      throwError "asm_extern: {what} has the type{indentExpr ty}\nwhich has no constructors."
    | 1 =>
      throwError "asm_extern: {what} has the type{indentExpr ty}\nA type with one constructor \
        and no relevant fields, such as `Unit`, is passed as a boxed `lean_object*` \
        (`lean_box(0)`), which carries no information: drop the argument, or return a scalar."
    | k =>
      let some (s, w) := enumScalar? k
        | throwError "asm_extern: {what} is an enumeration with {k} constructors; at most \
            2^32 - 1 are passed as a scalar"
      let idx := n ++ `ctorIdx
      unless env.contains idx do
        throwError "asm_extern: internal error: the enumeration `{n}` has no `{idx}`"
      checkCtorIdx ty' n idx lvls info.ctors
      let inst := mkApp3 (mkConst ``SysVScalar.enum) ty' (mkNatLit w) (mkConst idx lvls)
      return ({ ty := s, borrow := false, kind := .enum, type := n }, ty', inst)
  let some ts ← Compiler.LCNF.hasTrivialImpureStructure? n | unsupported
  unless isStructure env n && args.size == ts.numParams do discard unsupported
  let fields := getStructureFields env n
  let some field := fields[ts.fieldIdx]? | unsupported
  let some projFn := getProjFnForField? env n field | unsupported
  let fty ← withLocalDeclD `s ty' fun s => do
    let fty ← instantiateMVars (← inferType (.proj n ts.fieldIdx s))
    if fty.containsFVar s.fvarId! then
      throwError "asm_extern: the type of the field `{field}` of `{n}` depends on other fields"
    return fty
  let (fp, fcanon, finst) ← classifyValue fty m!"the field `{field}` of `{n}` ({what})"
  if fp.ty.isSSE then
    throwError "asm_extern: {what} is a structure over `{fp.ty.leanName}`; only structures \
      over integer types are supported"
  if fp.kind == .object then
    throwError "asm_extern: {what} is a structure over the object type `{fp.leanText}`; only \
      structures over integer types are supported"
  checkProjFn n projFn ts.fieldIdx
  let proj := mkAppN (mkConst projFn lvls) args
  let inst := mkAppN (mkConst ``SysVScalar.ofField) #[ty', fcanon, finst, proj]
  return ({ ty := fp.ty, borrow := false, kind := .struct, type := n }, ty', inst)

/-- Classify the type of a declaration: every binder, then the result. -/
partial def classify (ty : Expr) : MetaM Classified := do
  let rec go (ty : Expr) (xs : Array Expr) (ps : Array (Param × Expr × Expr))
      (names : Array Name) : MetaM Classified := do
    if ← isMonadic ty then
      discard <| classifyValue ty m!"the result"
    match ← whnfR ty with
    | .forallE n a b bi =>
      let borrow := isMarkedBorrowed a
      let what := m!"argument `{n}`"
      let entry ← if ← isProp a then
          pure ({ ty := .uint8, borrow, kind := .erased }, a.consumeMData, mkConst ``Unit)
        else if (← whnfR a) == mkSort 1 then
          -- `(α : Type)`, erased; its canonical type is `Type` itself.
          pure ({ ty := .uint8, borrow, kind := .type }, mkSort 1, mkConst ``Unit)
        else
          let (p, t, i) ← classifyValue a what
          if p.kind == .object && !borrow && !(xs.isEmpty && p.type == ``ByteArray) then
            throwError "asm_extern: {what} is an owned `{p.leanText}`. An object argument must be \
              borrowed, `({n} : @& {p.leanText})`: the callee of an owned object must release it \
              (`lean_dec`), a call into the runtime, which a leaf routine cannot make. Only an \
              in-place routine owns an object: its first argument, a `ByteArray`, with a \
              `ByteArray` result."
          pure ({ p with borrow }, t, i)
      withLocalDecl n bi a fun x =>
        go (b.instantiate1 x) (xs.push x) (ps.push entry) (names.push n)
    | r =>
      if ← isProp r then
        throwError "asm_extern: the result is a proof{indentExpr r}\nwhich Lean erases."
      let (p, t, i) ← classifyValue ty m!"the result"
      let first : Option Param := ps[0]?.map (·.1)
      let ownedFirst := first.any fun q => q.kind == .object && !q.borrow
      if p.kind == .object then
        unless p.type == ``ByteArray do
          throwError "asm_extern: the result has the object type `{p.leanText}`. Returning an \
            object needs an allocation, a call into the runtime, which a leaf routine cannot \
            make. Only an in-place routine returns one: its first argument, an owned \
            `ByteArray`, updated in place."
        unless first.any fun q => q.kind == .object && q.type == ``ByteArray do
          throwError "asm_extern: the result is a `ByteArray`, which only an in-place routine \
            returns, but the first argument is not a `ByteArray`. An in-place routine takes the \
            `ByteArray` it updates as its first argument, owned."
        if first.any (·.borrow) then
          throwError "asm_extern: the first argument `{names[0]!}` of an in-place routine is \
            borrowed (`@&`). The routine writes into the object when its count is 1, and a \
            borrowed object with count 1 is still the caller's, which would see it change. \
            Declare it owned: `({names[0]!} : ByteArray)`."
      else if ownedFirst then
        throwError "asm_extern: the first argument `{names[0]!}` is an owned `ByteArray`, but the \
          result is not a `ByteArray`. An in-place routine returns the `ByteArray` it updates; \
          any other routine takes its object arguments borrowed (`@&`)."
      let params := ps.toList.zipIdx.map fun ((p, t, i), k) =>
        let ys := xs.extract 0 k
        ({ param := p, type := t.abstract ys, inst := i.abstract ys } : Canon)
      let result : Canon := { param := p, type := t.abstract xs, inst := i.abstract xs }
      let sig : Signature :=
        { params := ps.map (·.1), result := p.ty, resultKind := p.kind, resultType := p.type }
      let c : Classified := { sig, names, params, result }
      if sig.isInPlace then
        let (β, inst) := c.fn
        if β.hasLooseBVars || inst.hasLooseBVars then
          throwError "asm_extern: the type of an in-place routine depends on its first argument \
            `{names[0]!}`; the rest of the type must not mention it"
      return c
  go (← instantiateMVars ty) #[] #[] #[]

end AsmExtern.Classify
