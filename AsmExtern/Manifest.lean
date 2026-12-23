/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Expr
public import Lean.Data.Json
public import AsmExtern.Spec
public import AsmExtern.Certificate
public import AsmExtern.ABI.Object
public import AsmExtern.Emit
public import AsmExtern.ObjCheck.Json
public import AsmExtern.Sha256
public import AsmExtern.InPlace.Spec
public import Lean.Compiler.NameMangling

/-!
# The manifest

For every accepted `@[asm_extern spec] def foo`, the attribute stores one JSON document, version 2,
as the declaration `foo._asm_manifest : String`. It records the symbol, the ISA baseline and the
capability set beyond it (`capabilities`, the names of `Profile.Cap`), the literal program (as the
constructor tree of `AsmExtern.ObjCheck.Json`), the expected signature and C prototype, the
prototype, spec and certificate names, the `include_asm` inputs, and the emitted source.

The manifest is a copy for tools, not an input that the build trusts: the reader
(`asm_extern_read`) rebuilds the certificate's type from it and from `foo`'s type, and requires it
to be *equal* to the type of `foo._asm_verified` (`certifiedTypeOf`, or `certifiedInPlaceTypeOf`
for an in-place routine), and the object check takes
its literal from the certificate. The function type and its canonical `SysVFn` instance are built
by `AsmExtern.Classify` from `foo`'s type and assembled here (`canonFn`), by the same code for the
attribute and for the reader; the reader also requires the manifest's signature to be the one that
`Classify` computes.

Each parameter records its kind (`scalar`, `enum`, `struct`, `erased`, `type` or `object`), the
name of an enumeration, structure or object type, and the scalar row it is passed as.

An in-place routine (`Signature.isInPlace`: an owned `ByteArray` first, a `ByteArray` result)
also records its fallback symbol (`fallbackSymbolFor foo`), its generated wrapper
`foo._asm_fallback` (`wrapperFor foo`) and the register of the owned argument (`InPlaceInfo`).

Decoding is strict: unknown fields, a different schema or version, and malformed values are errors.
-/

open Lean

public section

namespace AsmExtern.Manifest

/-- The scalar rows: the types that Lean's C backend passes as one C scalar. `Float32`
and `Float` are passed in SSE registers. -/
inductive Scalar
  | uint8 | uint16 | uint32 | uint64 | bool | usize | float32
  | float | int8 | int16 | int32 | int64 | isize | char
  deriving DecidableEq, Repr, Inhabited

namespace Scalar

def all : List Scalar :=
  [.uint8, .uint16, .uint32, .uint64, .bool, .usize, .float32, .float, .int8, .int16, .int32,
   .int64, .isize, .char]

/-- The Lean type. -/
def leanName : Scalar → Name
  | .uint8 => ``UInt8 | .uint16 => ``UInt16 | .uint32 => ``UInt32 | .uint64 => ``UInt64
  | .bool => ``Bool | .usize => ``USize | .float32 => ``Float32 | .float => ``Float
  | .int8 => ``Int8 | .int16 => ``Int16 | .int32 => ``Int32 | .int64 => ``Int64
  | .isize => ``ISize | .char => ``Char

/-- The C type that Lean's C backend uses (`EmitC`). -/
def cType : Scalar → String
  | .uint8 | .bool | .int8 => "uint8_t"
  | .uint16 | .int16 => "uint16_t"
  | .uint32 | .int32 | .char => "uint32_t"
  | .uint64 | .int64 => "uint64_t"
  | .usize | .isize => "size_t"
  | .float32 => "float" | .float => "double"

/-- Passed in an SSE register (psABI class SSE), rather than an INTEGER one. -/
def isSSE : Scalar → Bool
  | .float32 | .float => true
  | _ => false

/-- The type in the compiler's final (impure) signature: `Bool` is passed as `UInt8`, a signed
type as the unsigned one of its width (`ISize` as `USize`), and `Char` as `UInt32`. -/
def impureName : Scalar → Name
  | .bool | .int8 => ``UInt8
  | .int16 => ``UInt16
  | .int32 | .char => ``UInt32
  | .int64 => ``UInt64
  | .isize => ``USize
  | s => s.leanName

/-- Its width depends on the platform: accepted only where `System.Platform.numBits = 64`. -/
def isPlatformWidth : Scalar → Bool
  | .usize | .isize => true
  | _ => false

/-- The canonical `SysVScalar` instance, or for `Float32` and `Float` the canonical `SysVSSE`
one. For `USize` and `ISize` it is the extension to 64 bits, so its
width is the literal `64` at both platform widths. -/
def inst : Scalar → Name
  | .uint8 => ``instSysVScalarUInt8 | .uint16 => ``instSysVScalarUInt16
  | .uint32 => ``instSysVScalarUInt32 | .uint64 => ``instSysVScalarUInt64
  | .bool => ``instSysVScalarBool | .usize => ``instSysVScalarUSize
  | .float32 => ``instSysVSSEFloat32 | .float => ``instSysVSSEFloat
  | .int8 => ``instSysVScalarInt8 | .int16 => ``instSysVScalarInt16
  | .int32 => ``instSysVScalarInt32 | .int64 => ``instSysVScalarInt64
  | .isize => ``instSysVScalarISize | .char => ``instSysVScalarChar

def ofLeanName? (n : Name) : Option Scalar := all.find? (·.leanName == n)

def ofString? (s : String) : Option Scalar := all.find? (·.leanName.toString == s)

end Scalar

/-- How a parameter or the result is passed (manual, "Supported signatures"):
* `scalar`: a type of the scalar table;
* `enum`: an enumeration, passed as its constructor index (`ty` is `uint8`, `uint16` or
  `uint32`);
* `struct`: a structure with one relevant field, passed as that field (`ty` is the field's row,
  after unwrapping nested structures);
* `erased`: a `Prop` argument, for which nothing is passed;
* `type`: a type argument `(α : Type)`, for which nothing is passed;
* `object`: a Lean object of one of the types of `objectTypes` (manual, "Object layouts"),
  passed as a `lean_object*` in an INTEGER register (`ty` is `uint64`, the pointer's class). A
  parameter is borrowed, except the first one of an in-place signature (`Signature.isInPlace`),
  which is also the only signature with an object result. -/
inductive Kind
  | scalar | enum | struct | erased | object | type
  deriving DecidableEq, Repr, Inhabited

def Kind.name : Kind → String
  | .scalar => "scalar" | .enum => "enum" | .struct => "struct" | .erased => "erased"
  | .object => "object" | .type => "type"

/-- No C argument is passed: a `Prop` or a type argument. -/
def Kind.isErased : Kind → Bool
  | .erased | .type => true
  | _ => false

def Kind.ofName? : String → Option Kind
  | "scalar" => some .scalar | "enum" => some .enum | "struct" => some .struct
  | "erased" => some .erased | "object" => some .object | "type" => some .type | _ => none

/-- The object types an `@&` parameter may have (manual, "Object layouts"), with the canonical
`SysVObj` instance of each. A type is added here only once its runtime-to-model fixtures pass. An
array type `Array T` is recorded as the name `Array.T` (`objectTypeName?`). -/
def objectTypes : List (Name × Name) :=
  [(``ByteArray, ``instSysVObjByteArray), (``FloatArray, ``instSysVObjFloatArray),
    (``String, ``instSysVObjString), (`Array.UInt8, ``instSysVObjArrayUInt8),
    (`Array.UInt32, ``instSysVObjArrayUInt32), (`Array.UInt64, ``instSysVObjArrayUInt64),
    (`Array.Float, ``instSysVObjArrayFloat)]

/-- The name an object type is recorded as: its constant for a type with no arguments, and
`Array.T` for `Array T` with `T` a constant. -/
def objectTypeName? (ty : Expr) : Option Name :=
  match ty.consumeMData with
  | .const n [] => some n
  | .app (.const ``Array [.zero]) (.const t []) => some (`Array ++ t)
  | _ => none

/-- The type an object type name stands for: `Array T` for `Array.T`, the constant otherwise. -/
def objectTypeExpr (n : Name) : Expr :=
  match n with
  | .str `Array t => mkApp (mkConst ``Array [.zero]) (mkConst (.str .anonymous t))
  | n => mkConst n

/-- An object type name as Lean source: `Array T` for `Array.T`. -/
def objectTypeText (n : Name) : String :=
  match n with
  | .str `Array t => s!"Array {t}"
  | n => toString n

/-- The C type of an object parameter (`lean_object*`, `b_lean_obj_arg` in lean.h). -/
def objectCType : String := "lean_object*"

/-- The type of an object in the compiler's final (impure) signature: a pointer to a heap object
(`ImpureType.object`). -/
def objectImpure : Name := `obj

/-- A parameter of the expected lowered signature: the scalar row it is passed as, whether it is
borrowed (`@&`), its kind, and for an enumeration, a structure or an object the name of its type.
For an erased parameter, `ty` is `uint8` and has no meaning; for an object, it is `uint64`. -/
structure Param where
  ty : Scalar
  borrow : Bool
  kind : Kind := .scalar
  type : Name := .anonymous
  deriving DecidableEq, Repr, Inhabited

/-- The Lean type of a parameter, for messages and the manifest: the type's name for an
enumeration or a structure, `Prop` for an erased parameter. -/
def Param.leanText (p : Param) : String :=
  match p.kind with
  | .scalar => toString p.ty.leanName
  | .enum | .struct => toString p.type
  | .object => objectTypeText p.type
  | .erased => "Prop"
  | .type => "Type"

/-- The C type of a parameter that is passed. -/
def Param.cType (p : Param) : String :=
  if p.kind == .object then objectCType else p.ty.cType

/-- The type of a parameter in the compiler's final signature. -/
def Param.impureName (p : Param) : Name :=
  match p.kind with
  | .erased | .type => ``lcErased
  | .object => objectImpure
  | _ => p.ty.impureName

/-- The expected signature, computed from the declaration's type alone. The result is a
parameter that is never borrowed or erased. -/
structure Signature where
  params : Array Param
  result : Scalar
  resultKind : Kind := .scalar
  resultType : Name := .anonymous
  deriving DecidableEq, Repr, Inhabited

namespace Signature

/-- The result, as a `Param`. -/
def resultParam (s : Signature) : Param :=
  { ty := s.result, borrow := false, kind := s.resultKind, type := s.resultType }

/-- The parameters for which a C argument is passed: all but the erased ones. -/
def passed (s : Signature) : Array Param := s.params.filter (!·.kind.isErased)

/-- Whether the signature has a type argument, so that its function type is in `Type 1`. -/
def hasTypeArg (s : Signature) : Bool := s.params.any (·.kind == .type)

/-- The universe level `u` of the function type, `Sort u`: `2` with a type argument, else `1`.
The certificate's constants are applied at this level. -/
def fnLevel (s : Signature) : Level := if s.hasTypeArg then 2 else 1

/-- An in-place signature: the first parameter is an owned `ByteArray` and the result is a
`ByteArray`. Every other object parameter of a classified signature is borrowed
(`AsmExtern.Classify`). -/
def isInPlace (s : Signature) : Bool :=
  s.resultKind == .object && s.resultType == ``ByteArray &&
    s.params[0]? == some { ty := .uint64, borrow := false, kind := .object, type := ``ByteArray }

/-- The object parameters are borrowed, apart from the owned first parameter of an in-place
signature, and only an in-place signature has an object result. -/
def objectsOk (s : Signature) : Bool :=
  (s.resultKind != .object || s.isInPlace) &&
    s.params.zipIdx.all fun (p, i) => p.kind != .object || p.borrow || (i == 0 && s.isInPlace)

/-- Whether the signature has a `USize` or an `ISize`. -/
def hasPlatformWidth (s : Signature) : Bool :=
  s.result.isPlatformWidth || s.passed.any (·.ty.isPlatformWidth)

/-- The number of INTEGER and of SSE parameters (psABI classes, counted independently). -/
def counts (s : Signature) : Nat × Nat :=
  ((s.passed.filter (!·.ty.isSSE)).size, (s.passed.filter (·.ty.isSSE)).size)

/-- The number of stack argument words: the INTEGER parameters after the
sixth and the SSE parameters after the eighth, each in one eight-byte word. -/
def stackWords (s : Signature) : Nat :=
  let (nInt, nSSE) := s.counts
  (nInt - 6) + (nSSE - 8)

/-- The C prototype that Lean's C backend writes for the extern symbol `sym`: erased parameters
have no C parameter. -/
def cPrototype (s : Signature) (sym : String) : String :=
  s!"{s.resultParam.cType} {sym}({", ".intercalate (s.passed.toList.map (·.cType))});"

/-- `(UInt64, borrowed) → UInt64`, for messages. `impure` prints the final signature's types
(`◾` for an erased parameter). -/
def text (s : Signature) (impure : Bool := false) : String :=
  let ty (p : Param) : String :=
    if impure then (if p.kind.isErased then "◾" else toString p.impureName)
    else p.leanText
  let ps := s.params.toList.map fun p =>
    s!"{ty p}, {if p.borrow then "borrowed" else "owned"}"
  s!"{" × ".intercalate (ps.map (s!"({·})"))} → {ty s.resultParam}"

end Signature

/-- A parameter or the result with its canonical type and instance, as `AsmExtern.Classify`
builds them from a declaration's type. In `type` and `inst`, the earlier parameters are loose
bound variables (the innermost is `#0`), as in the function type. `inst` is the `SysVScalar` or
`SysVSSE` instance of `type` (the `SysVObj` instance for an object); for an erased parameter,
`type` is the proposition and `inst` is unused. -/
structure Canon where
  param : Param
  type : Expr
  inst : Expr
  deriving Inhabited

/-- The canonical function type and calling-convention instance (`SysVFn`) of a classified
signature. An integer, SSE or object parameter on which the rest does not depend uses
`instSysVFnArgInt`, `instSysVFnArgSSE` or `instSysVFnArgObj`, one on which it does
`instSysVFnArgIntPi`, `instSysVFnArgSSEPi` or `instSysVFnArgObjPi`; an erased one uses
`instSysVFnProp`, and a type argument `instSysVFnType`. The result uses `instSysVFnRetInt` or
`instSysVFnRetSSE`, and a `ByteArray` result, which only an in-place signature has, the result
instance of `ImplementsInPlace`, `InPlace.instSysVFnRetByteArray`. -/
def canonFn (params : List Canon) (result : Canon) : Expr × Expr :=
  match params with
  | [] =>
    if result.param.kind == .object then
      (result.type, mkConst ``InPlace.instSysVFnRetByteArray)
    else
    let ret := if result.param.ty.isSSE then ``instSysVFnRetSSE else ``instSysVFnRetInt
    (result.type, mkApp2 (mkConst ret) result.type result.inst)
  | p :: ps =>
    let (bTy, bInst) := canonFn ps result
    -- The universe of the rest of the function type, at which its instances are applied.
    let u : Level := if ps.any (·.param.kind == .type) then 2 else 1
    let ty := Expr.forallE `x p.type bTy .default
    let lam (b : Expr) := Expr.lam `x p.type b .default
    if p.param.kind == .type then
      (ty, mkApp2 (mkConst ``instSysVFnType [u]) (lam bTy) (lam bInst))
    else if p.param.kind == .erased then
      (ty, mkApp3 (mkConst ``instSysVFnProp [u]) p.type (lam bTy) (lam bInst))
    else
      let sse := p.param.ty.isSSE
      let obj := p.param.kind == .object
      if bTy.hasLooseBVar 0 || bInst.hasLooseBVar 0 then
        let n := if obj then ``instSysVFnArgObjPi
          else if sse then ``instSysVFnArgSSEPi else ``instSysVFnArgIntPi
        (ty, mkApp4 (mkConst n [u]) p.type (lam bTy) p.inst (lam bInst))
      else
        let n := if obj then ``instSysVFnArgObj
          else if sse then ``instSysVFnArgSSE else ``instSysVFnArgInt
        (ty, mkApp4 (mkConst n [u]) p.type (bTy.lowerLooseBVars 1 1) p.inst
          (bInst.lowerLooseBVars 1 1))

/-- The premise of the certificate of a signature with `USize` or `ISize`:
`System.Platform.numBits = 64`, with `64` as `OfNat.ofNat` elaborates it. -/
def platformPremise : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``System.Platform.numBits) (mkNatLit 64)

/-- `System.Platform.numBits = 64 → body` when `premised`, else `body`. -/
def withPlatformPremise (premised : Bool) (body : Expr) : Expr :=
  if premised then .forallE `h platformPremise body .default else body

/-- A certificate's statement without its premise `System.Platform.numBits = 64 → …`, if it has
one (a non-dependent arrow from `platformPremise`, compared syntactically). -/
def certifiedBody (ty : Expr) : Expr :=
  match ty with
  | .forallE _ a b _ => if a == platformPremise && !b.hasLooseBVars then b else ty
  | _ => ty

/-- A capability set as a list literal of `Profile.Cap` constructors, as certificates state it. -/
def capsExpr (caps : Profile.Caps) : Expr :=
  caps.foldr (init := mkApp (mkConst ``List.nil [0]) (mkConst ``Profile.Cap)) fun c t =>
    mkApp3 (mkConst ``List.cons [0]) (mkConst ``Profile.Cap) (mkConst (capConst c)) t
where
  capConst : Profile.Cap → Name
    | .bmi2 => ``Profile.Cap.bmi2
    | .adx => ``Profile.Cap.adx

/-- The type of the certificate `decl._asm_verified`:
`@Certified α inst lit elit decl stack stackArgs caps`, with the canonical `α` and `inst`
(`canonFn`) and the capability set as a list literal (`capsExpr`). The number of stack argument words `stackArgs` is the signature's
(`Signature.stackWords`), and `level` the universe of `α` (`Signature.fnLevel`). When `premised`
(the signature has `USize` or `ISize`, `Signature.hasPlatformWidth`), the statement is under the
premise `System.Platform.numBits = 64` (`platformPremise`). The attribute, the reader and the
replay all build it here. -/
def certifiedTypeOf (α inst : Expr) (lit : Expr) (elit : Expr) (decl : Name) (caps : Profile.Caps)
    (stack : Nat) (stackArgs : Nat := 0) (premised : Bool := false) (level : Level := 1) : Expr :=
  withPlatformPremise premised <| mkAppN (mkConst ``Certified [level])
    #[α, inst, lit, elit, mkConst decl, mkRawNatLit stack, mkRawNatLit stackArgs, capsExpr caps]

/-- The type of the certificate `decl._asm_verified` of an in-place routine:
`@CertifiedInPlace β inst lit elit fb decl stack stackArgs caps`, where `β` and `inst` are the canonical
type and instance of the parameters after the owned `ByteArray` and of the result (`canonFn`),
`fb` is the fallback symbol as a string literal, and the rest is as in `certifiedTypeOf`. -/
def certifiedInPlaceTypeOf (β inst : Expr) (lit : Expr) (elit : Expr) (fb : String) (decl : Name)
    (caps : Profile.Caps) (stack : Nat) (stackArgs : Nat := 0) (premised : Bool := false)
    (level : Level := 1) : Expr :=
  withPlatformPremise premised <| mkAppN (mkConst ``CertifiedInPlace [level])
    #[β, inst, lit, elit, mkStrLit fb, mkConst decl, mkRawNatLit stack, mkRawNatLit stackArgs,
      capsExpr caps]

/-- The fallback symbol of the in-place routine `decl`: `asm_extern__fallback_` and the mangled
name. It is never a routine symbol `asm_extern_<mangled name>` (`ObjCheck.Json.fallbackPrefix`),
and distinct declarations have distinct fallback symbols, since mangling is injective. -/
def fallbackSymbolFor (decl : Name) : String := decl.mangle ObjCheck.Json.fallbackPrefix

/-- The generated fallback wrapper of the in-place routine `decl`: `decl._asm_fallback`, defined
as the prototype and exported as `fallbackSymbolFor decl`. -/
def wrapperFor (decl : Name) : Name := decl ++ `_asm_fallback

/-- The in-place part of a manifest: the fallback symbol, the generated wrapper exported as it, and
the register of the owned argument (`rdi`, the first parameter). -/
structure InPlaceInfo where
  fallback : String
  wrapper : Name
  owned : Reg64
  deriving DecidableEq, Repr

/-- An `include_asm` file that contributed to the program: the module whose source contains the
`include_asm`, the path as written there (relative to that module's source file), and the SHA-256
of the bytes that were parsed. -/
structure Input where
  module : Name
  path : String
  sha256 : String
  deriving DecidableEq, Repr, Inhabited

/-- One manifest, version 2. -/
structure Manifest where
  module : Name
  decl : Name
  symbol : String
  /-- The capability set (`Profile.Caps`) beyond the ISA baseline `isa`: exactly the capabilities
  the program's instructions need (`Profile.capsOf`). The attribute admits none yet, so it records
  `[]`. -/
  caps : Profile.Caps
  stack : Nat
  entry : String
  program : Program
  signature : Signature
  cPrototype : String
  prototype : Name
  spec : Name
  certificate : Name
  inputs : Array Input
  source : String
  sourceSha256 : String
  /-- For an in-place signature (`Signature.isInPlace`), the fallback and the owned register;
  `none` otherwise. -/
  inPlace : Option InPlaceInfo := none

def schema : String := "asm_extern.manifest"
def version : Nat := 2
def isa : String := "x86-64-v1"

/-! ## Encoding -/

/-- Names are recorded as arrays of components (strings and numbers), so that a private name
such as `_private.M.0.foo` reads back exactly. -/
def encName (n : Name) : Json :=
  .arr (n.componentsRev.reverse.toArray.map fun
    | .str _ s => Json.str s
    | .num _ k => Json.mkObj [("num", toString k)]
    | .anonymous => Json.null)

def decName (j : Json) : Except String Name := do
  let .arr cs := j | throw s!"expected a name (an array of components), got {j.compress}"
  if cs.isEmpty then throw "a name must have at least one component"
  cs.foldlM (init := Name.anonymous) fun acc c => do
    match c with
    | .str s => pure (.str acc s)
    | .obj _ => pure (.num acc (← ObjCheck.Json.decNat (← ObjCheck.Json.unleaf "num" c)))
    | _ => throw s!"bad name component {c.compress}"

/-- The fields of a parameter or the result: `kind`; `type`, the name of an enumeration, structure
or object type (`null` otherwise); `lean`, the scalar row it is passed as (`""` for an erased
parameter or an object), and `c`, its C type (`""` for an erased parameter). -/
def paramFields (p : Param) : List (String × Json) :=
  let erased := p.kind.isErased
  let object := p.kind == .object
  [("kind", p.kind.name),
   ("type", if p.kind == .enum || p.kind == .struct || object then encName p.type else Json.null),
   ("lean", if erased || object then "" else toString p.ty.leanName),
   ("c", if erased then "" else p.cType)]

def Input.toJson (i : Input) : Json :=
  .mkObj [("module", encName i.module), ("path", i.path), ("sha256", i.sha256)]

def Manifest.toJson (m : Manifest) : Except String Json := do
  return .mkObj [
    ("schema", schema), ("version", version), ("module", encName m.module),
    ("decl", encName m.decl), ("symbol", m.symbol), ("isa", isa),
    ("capabilities", .arr (m.caps.toArray.map (Json.str ·.name))),
    ("emitter", Emit.emitterVersion), ("stack", m.stack), ("entry", m.entry),
    ("program", ← ObjCheck.Json.encProgram m.program),
    ("signature", .mkObj [
      ("params", .arr (m.signature.params.map fun p =>
        .mkObj (paramFields p ++ [("borrow", Json.bool p.borrow)]))),
      ("result", .mkObj (paramFields m.signature.resultParam)),
      ("cPrototype", m.cPrototype)]),
    ("prototype", encName m.prototype), ("spec", encName m.spec),
    ("certificate", encName m.certificate),
    ("inputs", .arr (m.inputs.map Input.toJson)),
    ("source", m.source), ("sourceSha256", m.sourceSha256),
    ("inPlace", match m.inPlace with
      | none => Json.null
      | some i => .mkObj [("fallback", i.fallback), ("wrapper", encName i.wrapper),
          ("owned", ObjCheck.Json.encR64 i.owned)])]

def Manifest.render (m : Manifest) : Except String String := return (← m.toJson).compress

/-! ## Decoding -/

/-- The fields of an object, requiring exactly `keys`. -/
def fields (what : String) (j : Json) (keys : List String) : Except String (String → Json) := do
  let obj ← (j.getObj?).mapError fun _ => s!"{what} must be a JSON object"
  for (k, _) in obj.toList do
    unless keys.contains k do throw s!"unknown field `{k}` in {what}"
  for k in keys do
    unless (obj.get? k).isSome do throw s!"{what} has no field `{k}`"
  return fun k => (obj.get? k).getD .null

def str (what : String) (j : Json) : Except String String :=
  (j.getStr?).mapError fun _ => s!"{what} must be a string"

def natField (what : String) (j : Json) : Except String Nat :=
  (j.getNat?).mapError fun _ => s!"{what} must be a natural number"

def boolField (what : String) (j : Json) : Except String Bool :=
  (j.getBool?).mapError fun _ => s!"{what} must be a Boolean"

def arrField (what : String) (j : Json) : Except String (Array Json) :=
  (j.getArr?).mapError fun _ => s!"{what} must be an array"

def scalar (what : String) (lean c : Json) : Except String Scalar := do
  let l ← str what lean
  let some t := Scalar.ofString? l | throw s!"{what}: unsupported type `{l}`"
  unless (← str what c) == t.cType do throw s!"{what}: the C type of `{l}` must be `{t.cType}`"
  return t

/-- A parameter or the result, from its fields (the borrow bit is set by the caller). -/
def param (what : String) (f : String → Json) : Except String Param := do
  let k ← str what (f "kind")
  let some kind := Kind.ofName? k | throw s!"{what}: unknown kind `{k}`"
  let type ← match kind, f "type" with
    | .enum, t | .struct, t | .object, t => decName t
    | _, .null => pure .anonymous
    | _, _ => throw s!"{what}: only an enumeration, a structure or an object records a `type`"
  if kind == .object then
    unless objectTypes.any (·.1 == type) do
      throw s!"{what}: `{type}` is not a supported object type"
    unless (← str what (f "lean")) == "" && (← str what (f "c")) == objectCType do
      throw s!"{what}: an object is passed as `{objectCType}`"
    return { ty := .uint64, borrow := false, kind, type }
  if kind.isErased then
    unless (← str what (f "lean")) == "" && (← str what (f "c")) == "" do
      throw s!"{what}: an erased parameter has no type to pass"
    return { ty := .uint8, borrow := false, kind, type }
  return { ty := ← scalar what (f "lean") (f "c"), borrow := false, kind, type }

def Input.fromJson (j : Json) : Except String Input := do
  let f ← fields "an input" j ["module", "path", "sha256"]
  return { module := ← decName (f "module"), path := ← str "path" (f "path"),
           sha256 := ← str "sha256" (f "sha256") }

def Manifest.fromJson (j : Json) : Except String Manifest := do
  let f ← fields "the manifest" j ["schema", "version", "module", "decl", "symbol", "isa",
    "capabilities", "emitter", "stack", "entry", "program", "signature", "prototype", "spec",
    "certificate", "inputs", "source", "sourceSha256", "inPlace"]
  unless (← str "schema" (f "schema")) == schema do throw s!"the schema is not `{schema}`"
  unless (← natField "version" (f "version")) == version do
    throw s!"unsupported manifest version (this reader knows version {version})"
  unless (← str "isa" (f "isa")) == isa do throw s!"the ISA baseline is not `{isa}`"
  unless (← natField "emitter" (f "emitter")) == Emit.emitterVersion do
    throw s!"the emitter version is not {Emit.emitterVersion}"
  let program ← ObjCheck.Json.decProgram (f "program")
  let caps ← ObjCheck.Json.decCaps (f "capabilities")
  let s ← fields "the signature" (f "signature") ["params", "result", "cPrototype"]
  let params ← (← arrField "params" (s "params")).mapM fun p => do
    let pf ← fields "a parameter" p ["kind", "type", "lean", "c", "borrow"]
    let q ← param "a parameter" pf
    return { q with borrow := ← boolField "borrow" (pf "borrow") }
  let r ← param "the result" (← fields "the result" (s "result") ["kind", "type", "lean", "c"])
  if r.kind.isErased then throw "the result cannot be erased"
  let sig : Signature := { params, result := r.ty, resultKind := r.kind, resultType := r.type }
  unless sig.objectsOk do
    throw "an object parameter must be borrowed, and only an in-place signature (an owned \
      `ByteArray` first, a `ByteArray` result) may own one or return one"
  let inPlace ← match f "inPlace" with
    | .null => pure none
    | j => do
      let g ← fields "the in-place record" j ["fallback", "wrapper", "owned"]
      pure (some { fallback := ← str "fallback" (g "fallback"), wrapper := ← decName (g "wrapper"),
                   owned := ← ObjCheck.Json.decR64 (g "owned") })
  unless inPlace.isSome == sig.isInPlace do
    throw "the manifest records an in-place part exactly for an in-place signature"
  let inputs ← (← arrField "inputs" (f "inputs")).mapM Input.fromJson
  return {
    module := ← decName (f "module"), decl := ← decName (f "decl"),
    symbol := ← str "symbol" (f "symbol"), caps, stack := ← natField "stack" (f "stack"),
    entry := ← str "entry" (f "entry"), program,
    signature := sig, cPrototype := ← str "cPrototype" (s "cPrototype"),
    prototype := ← decName (f "prototype"), spec := ← decName (f "spec"),
    certificate := ← decName (f "certificate"), inputs,
    source := ← str "source" (f "source"), sourceSha256 := ← str "sourceSha256" (f "sourceSha256"),
    inPlace }

def Manifest.parse (text : String) : Except String Manifest := do
  Manifest.fromJson (← Json.parse text)

end AsmExtern.Manifest
