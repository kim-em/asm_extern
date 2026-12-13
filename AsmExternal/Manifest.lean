/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Expr
public import Lean.Data.Json
public import AsmExternal.Spec
public import AsmExternal.Certificate
public import AsmExternal.CertifiedFloat
public import AsmExternal.Emit
public import AsmExternal.ObjCheck.Json
public import AsmExternal.Sha256

/-!
# The manifest (`docs/soundness.md` §8.1)

For every accepted `@[asm_extern spec] def foo`, the attribute stores one JSON document, version 1,
as the declaration `foo._asm_manifest : String`. It records the symbol, the literal program (as the
constructor tree of `AsmExternal.ObjCheck.Json`), the expected signature and C prototype, the
prototype, spec and certificate names, the `include_asm` inputs, and the emitted source.

The manifest is a copy for tools, not an input that the build trusts: the reader
(`asm_extern_read`) rebuilds the certificate's type from it and requires it to be *equal* to the
type of `foo._asm_verified` (`certifiedType`), and the object check takes its literal from the
certificate. The function type and its canonical `SysVFn` instance are built here, from the
signature, by the same code for the attribute and for the reader.

Decoding is strict: unknown fields, a different schema or version, and malformed values are errors.
-/

open Lean

public section

namespace AsmExternal.Manifest

/-- The scalar types: those of the integer profile (`docs/soundness.md` §10), and `Float32`,
which only the float profile admits (`docs/floats.md` §7). -/
inductive Scalar
  | uint8 | uint16 | uint32 | uint64 | bool | usize | float32
  deriving DecidableEq, Repr, Inhabited

namespace Scalar

def all : List Scalar := [.uint8, .uint16, .uint32, .uint64, .bool, .usize, .float32]

/-- The Lean type. -/
def leanName : Scalar → Name
  | .uint8 => ``UInt8 | .uint16 => ``UInt16 | .uint32 => ``UInt32 | .uint64 => ``UInt64
  | .bool => ``Bool | .usize => ``USize | .float32 => ``Float32

/-- The C type that Lean's C backend uses (`EmitC`). -/
def cType : Scalar → String
  | .uint8 => "uint8_t" | .uint16 => "uint16_t" | .uint32 => "uint32_t"
  | .uint64 => "uint64_t" | .bool => "uint8_t" | .usize => "size_t" | .float32 => "float"

/-- Passed in an SSE register (psABI class SSE), rather than an INTEGER one. -/
def isSSE : Scalar → Bool
  | .float32 => true
  | _ => false

/-- The type in the compiler's final (impure) signature: `Bool` is passed as `UInt8`. -/
def impureName : Scalar → Name
  | .bool => ``UInt8
  | s => s.leanName

/-- The canonical `SysVScalar` instance, or for `Float32` the canonical `SysVSSE` one. For `USize`
it is the zero extension to 64 bits (`docs/soundness.md` §2.4), so its width is the literal `64`
at both platform widths. -/
def inst : Scalar → Name
  | .uint8 => ``instSysVScalarUInt8 | .uint16 => ``instSysVScalarUInt16
  | .uint32 => ``instSysVScalarUInt32 | .uint64 => ``instSysVScalarUInt64
  | .bool => ``instSysVScalarBool | .usize => ``instSysVScalarUSize
  | .float32 => ``instSysVSSEFloat32

def ofLeanName? (n : Name) : Option Scalar := all.find? (·.leanName == n)

def ofString? (s : String) : Option Scalar := all.find? (·.leanName.toString == s)

end Scalar

/-- A parameter of the expected lowered signature: its type and whether it is borrowed (`@&`). -/
structure Param where
  ty : Scalar
  borrow : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The expected signature, computed from the declaration's type alone. -/
structure Signature where
  params : Array Param
  result : Scalar
  deriving DecidableEq, Repr, Inhabited

namespace Signature

/-- The function type `T₁ → … → Tₙ → R`, with the scalar types as constants. -/
def fnType (s : Signature) : Expr :=
  s.params.foldr (fun p acc => .forallE `x (mkConst p.ty.leanName) acc .default)
    (mkConst s.result.leanName)

/-- The canonical `SysVFn` instance for `fnType`: `instSysVFnArg` per parameter, around
`instSysVFnRet`. -/
def fnInst (s : Signature) : Expr := go s.params.toList
where
  go : List Param → Expr
    | [] => mkApp2 (mkConst ``instSysVFnRet) (mkConst s.result.leanName) (mkConst s.result.inst)
    | p :: ps =>
      let rest : Signature := { params := ps.toArray, result := s.result }
      mkAppN (mkConst ``instSysVFnArg)
        #[mkConst p.ty.leanName, rest.fnType, mkConst p.ty.inst, go ps]

/-- Whether the signature has a `Float32`, so that only the float profile admits it. -/
def hasSSE (s : Signature) : Bool := s.result.isSSE || s.params.any (·.ty.isSSE)

/-- The number of INTEGER and of SSE parameters (psABI classes, counted independently). -/
def counts (s : Signature) : Nat × Nat :=
  ((s.params.filter (!·.ty.isSSE)).size, (s.params.filter (·.ty.isSSE)).size)

/-- The canonical `SysVFnF` instance for `fnType` (`docs/floats.md` §2.2): `instSysVFnFArgInt` or
`instSysVFnFArgSSE` per parameter, around `instSysVFnFRetInt` or `instSysVFnFRetSSE`. -/
def fnInstF (s : Signature) : Expr := go s.params.toList
where
  go : List Param → Expr
    | [] =>
      mkApp2 (mkConst (if s.result.isSSE then ``instSysVFnFRetSSE else ``instSysVFnFRetInt))
        (mkConst s.result.leanName) (mkConst s.result.inst)
    | p :: ps =>
      let rest : Signature := { params := ps.toArray, result := s.result }
      mkAppN (mkConst (if p.ty.isSSE then ``instSysVFnFArgSSE else ``instSysVFnFArgInt))
        #[mkConst p.ty.leanName, rest.fnType, mkConst p.ty.inst, go ps]

/-- The C prototype that Lean's C backend writes for the extern symbol `sym`. -/
def cPrototype (s : Signature) (sym : String) : String :=
  s!"{s.result.cType} {sym}({", ".intercalate (s.params.toList.map (·.ty.cType))});"

/-- `(UInt64, borrowed) → UInt64`, for messages. `impure` prints the final signature's types. -/
def text (s : Signature) (impure : Bool := false) : String :=
  let ty (t : Scalar) := toString (if impure then t.impureName else t.leanName)
  let ps := s.params.toList.map fun p =>
    s!"{ty p.ty}, {if p.borrow then "borrowed" else "owned"}"
  s!"{" × ".intercalate (ps.map (s!"({·})"))} → {ty s.result}"

end Signature

/-- The profile of a routine: chosen by its spec's statement (`Implements` or `ImplementsFloat`). -/
inductive Profile
  | int | float
  deriving DecidableEq, Repr, Inhabited

def Profile.name : Profile → String
  | .int => "int-v1" | .float => "float-v1"

def Profile.ofName? : String → Option Profile
  | "int-v1" => some .int | "float-v1" => some .float | _ => none

/-- The certificate structure of a profile. -/
def Profile.certified : Profile → Name
  | .int => ``Certified | .float => ``CertifiedFloat

/-- The canonical calling-convention instance of a profile, built from the signature. -/
def Profile.fnInst (p : Profile) (sig : Signature) : Expr :=
  match p with
  | .int => sig.fnInst | .float => sig.fnInstF

/-- The type of the certificate `decl._asm_verified`: `@Certified α inst lit elit decl stack` for
`int-v1`, `@CertifiedFloat α inst lit elit decl stack` for `float-v1`, with `α` and `inst` built
from the signature. -/
def certifiedType (sig : Signature) (lit : Expr) (entry : String) (decl : Name) (stack : Nat)
    (profile : Profile := .int) : Expr :=
  mkAppN (mkConst profile.certified)
    #[sig.fnType, profile.fnInst sig, lit, mkStrLit entry, mkConst decl, mkRawNatLit stack]

/-- An `include_asm` file that contributed to the program: the module whose source contains the
`include_asm`, the path as written there (relative to that module's source file), and the SHA-256
of the bytes that were parsed. -/
structure Input where
  module : Name
  path : String
  sha256 : String
  deriving DecidableEq, Repr, Inhabited

/-- One manifest, version 1. -/
structure Manifest where
  profile : Profile := .int
  module : Name
  decl : Name
  symbol : String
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

def schema : String := "asm_extern.manifest"
def version : Nat := 1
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

def Input.toJson (i : Input) : Json :=
  .mkObj [("module", encName i.module), ("path", i.path), ("sha256", i.sha256)]

def Manifest.toJson (m : Manifest) : Except String Json := do
  return .mkObj [
    ("schema", schema), ("version", version), ("module", encName m.module),
    ("decl", encName m.decl), ("symbol", m.symbol), ("profile", m.profile.name), ("isa", isa),
    ("emitter", Emit.emitterVersion), ("stack", m.stack), ("entry", m.entry),
    ("program", ← ObjCheck.Json.encProgram m.program), ("constants", Json.arr #[]),
    ("signature", .mkObj [
      ("params", .arr (m.signature.params.map fun p =>
        .mkObj [("lean", toString p.ty.leanName), ("c", p.ty.cType), ("borrow", p.borrow)])),
      ("result", .mkObj [("lean", toString m.signature.result.leanName),
        ("c", m.signature.result.cType)]),
      ("cPrototype", m.cPrototype)]),
    ("prototype", encName m.prototype), ("spec", encName m.spec),
    ("certificate", encName m.certificate),
    ("inputs", .arr (m.inputs.map Input.toJson)),
    ("source", m.source), ("sourceSha256", m.sourceSha256)]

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

def Input.fromJson (j : Json) : Except String Input := do
  let f ← fields "an input" j ["module", "path", "sha256"]
  return { module := ← decName (f "module"), path := ← str "path" (f "path"),
           sha256 := ← str "sha256" (f "sha256") }

def Manifest.fromJson (j : Json) : Except String Manifest := do
  let f ← fields "the manifest" j ["schema", "version", "module", "decl", "symbol", "profile",
    "isa", "emitter", "stack", "entry", "program", "constants", "signature", "prototype", "spec",
    "certificate", "inputs", "source", "sourceSha256"]
  unless (← str "schema" (f "schema")) == schema do throw s!"the schema is not `{schema}`"
  unless (← natField "version" (f "version")) == version do
    throw s!"unsupported manifest version (this reader knows version {version})"
  let pname ← str "profile" (f "profile")
  let some profile := Profile.ofName? pname
    | throw s!"the profile `{pname}` is not `int-v1` or `float-v1`"
  unless (← str "isa" (f "isa")) == isa do throw s!"the ISA baseline is not `{isa}`"
  unless (← natField "emitter" (f "emitter")) == Emit.emitterVersion do
    throw s!"the emitter version is not {Emit.emitterVersion}"
  unless (← arrField "constants" (f "constants")).isEmpty do
    throw "`constants` must be empty in version 1"
  let program ← ObjCheck.Json.decProgram (f "program")
  let s ← fields "the signature" (f "signature") ["params", "result", "cPrototype"]
  let params ← (← arrField "params" (s "params")).mapM fun p => do
    let pf ← fields "a parameter" p ["lean", "c", "borrow"]
    return ({ ty := ← scalar "a parameter" (pf "lean") (pf "c"),
              borrow := ← boolField "borrow" (pf "borrow") } : Param)
  let r ← fields "the result" (s "result") ["lean", "c"]
  let result ← scalar "the result" (r "lean") (r "c")
  if profile == .int && ({ params, result } : Signature).hasSSE then
    throw "a signature with `Float32` requires the profile `float-v1`"
  let inputs ← (← arrField "inputs" (f "inputs")).mapM Input.fromJson
  return {
    profile, module := ← decName (f "module"), decl := ← decName (f "decl"),
    symbol := ← str "symbol" (f "symbol"), stack := ← natField "stack" (f "stack"),
    entry := ← str "entry" (f "entry"), program,
    signature := { params, result }, cPrototype := ← str "cPrototype" (s "cPrototype"),
    prototype := ← decName (f "prototype"), spec := ← decName (f "spec"),
    certificate := ← decName (f "certificate"), inputs,
    source := ← str "source" (f "source"), sourceSha256 := ← str "sourceSha256" (f "sourceSha256") }

def Manifest.parse (text : String) : Except String Manifest := do
  Manifest.fromJson (← Json.parse text)

end AsmExternal.Manifest
