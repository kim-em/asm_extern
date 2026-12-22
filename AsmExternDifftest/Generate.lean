/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lean.Elab.Command
import AsmExtern.Attr
import AsmExtern.Info
import AsmExtern.Classify
import AsmExternDifftest.Runtime

/-!
# `asm_extern_difftest_main`

The command `asm_extern_difftest_main` defines `main` as the difftest (`AsmExtern.Difftest.run`)
over every `@[asm_extern]` routine of the environment: the routines of every module that the
file imports. For each manifest (`AsmExtern.manifestExt`, read as `#asm_extern_info` reads it)
it adds

* `addr_k : Unit → USize`, the address of the manifest's symbol, as a C expression
  (`@[extern c inline]`) that names the symbol through an assembler label, so that it does not
  clash with a declaration of the routine in the same C file;
* `ref_k : Array Arg → Option UInt64`, compiled like any other definition of the file: it decodes
  each passed argument at the routine's parameter type (`AsmExtern.Classify.classifyValue`),
  decides each erased hypothesis and each proof field of a structure argument (`none` if one
  fails), applies the prototype, with `Unit` for a type argument, and encodes the result with its
  canonical instance.

The routines are described by their declaration's type, as the attribute classifies it; the
manifest gives the symbol and the prototype. In-place routines (`Manifest.Manifest.inPlace`) are
not tested here: the trampoline passes every object borrowed, and an in-place routine consumes its
first argument. `asm_extern_demo` runs them on exclusive and shared arguments. A routine whose hypotheses have no `Decidable`
instance, or whose prototype has no compiled code, is an error.
-/

open Lean Meta Elab Command
open AsmExtern.Manifest (Scalar Kind)

namespace AsmExtern.Difftest.Generate

/-- The decoder, the domain and the width of a scalar row. -/
def scalarInfo : Scalar → Name × Domain × Nat
  | .uint8 => (``Arg.uint8?, .bits 8, 8)
  | .uint16 => (``Arg.uint16?, .bits 16, 16)
  | .uint32 => (``Arg.uint32?, .bits 32, 32)
  | .uint64 => (``Arg.uint64?, .bits 64, 64)
  | .usize => (``Arg.usize?, .bits 64, 64)
  | .int8 => (``Arg.int8?, .bits 8, 8)
  | .int16 => (``Arg.int16?, .bits 16, 16)
  | .int32 => (``Arg.int32?, .bits 32, 32)
  | .int64 => (``Arg.int64?, .bits 64, 64)
  | .isize => (``Arg.isize?, .bits 64, 64)
  | .bool => (``Arg.bool?, .bool, 8)
  | .char => (``Arg.char?, .char, 32)
  | .float32 => (``Arg.float32?, .float32, 32)
  | .float => (``Arg.float?, .float, 64)

/-- The width of the low bits that hold a value of the row. -/
def scalarWidth (s : Scalar) : Nat := (scalarInfo s).2.2

/-- The decoder and the domain of an object type (`Manifest.objectTypes`). -/
def objectInfo? : Name → Option (Name × ObjType)
  | ``ByteArray => some (``Arg.byteArray?, .byteArray)
  | ``FloatArray => some (``Arg.floatArray?, .floatArray)
  | ``String => some (``Arg.string?, .string)
  | `Array.UInt8 => some (``Arg.arrayUInt8?, .arrayUInt8)
  | `Array.UInt32 => some (``Arg.arrayUInt32?, .arrayUInt32)
  | `Array.UInt64 => some (``Arg.arrayUInt64?, .arrayUInt64)
  | `Array.Float => some (``Arg.arrayFloat?, .arrayFloat)
  | _ => none

def mkNone (α : Expr) : Expr := mkApp (mkConst ``Option.none [0]) α
def mkSome (α e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) α e

/-- `if h : p then k h else none`, of type `Option α`. -/
def mkGuard (p α : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let inst ← try synthInstance (mkApp (mkConst ``Decidable) p) catch _ =>
    throwError "asm_extern_difftest: the hypothesis{indentExpr p}\nhas no `Decidable` instance, \
      so the difftest cannot choose the inputs that satisfy it"
  let t ← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (← k h)
  let e ← withLocalDeclD `h (mkNot p) fun h => mkLambdaFVars #[h] (mkNone α)
  return mkApp5 (mkConst ``dite [1]) (mkApp (mkConst ``Option [0]) α) p inst t e

/-- Apply `e`, of type `t`, to the remaining constructor fields of a structure whose relevant
field `idx` is `v`: a proof field is decided, a type field is `Unit`. Of type `Option α`. -/
partial def mkFields (α e t : Expr) (j idx : Nat) (v : Expr) : MetaM Expr := do
  match ← whnf t with
  | .forallE _ d b _ =>
    if j == idx then
      mkFields α (mkApp e v) (b.instantiate1 v) (j + 1) idx v
    else if ← isProp d then
      mkGuard d α fun h => mkFields α (mkApp e h) (b.instantiate1 h) (j + 1) idx v
    else if (← whnf d) == mkSort 1 then
      let u := mkConst ``Unit
      mkFields α (mkApp e u) (b.instantiate1 u) (j + 1) idx v
    else
      throwError "asm_extern_difftest: the structure{indentExpr α}\nhas a field of type{indentExpr d}\n\
        which the difftest cannot construct"
  | _ => return mkSome α e

/-- The decoder of the argument `a` at the value type `ty` (`Option ty`), the parameter's domain,
and the width of its value. -/
partial def decoder (ty a : Expr) : MetaM (Expr × Domain × Nat) := do
  let (p, _, _) ← Classify.classifyValue ty m!"a parameter"
  let ty ← whnfR ty
  match p.kind with
  | .scalar =>
    let (dec, dom, w) := scalarInfo p.ty
    return (mkApp (mkConst dec) a, dom, w)
  | .object =>
    let some (dec, t) := objectInfo? p.type
      | throwError "asm_extern_difftest: no inputs for the object type `{p.type}`"
    return (mkApp (mkConst dec) a, .obj t, 64)
  | .enum =>
    let .const n lvls := ty.getAppFn | throwError "asm_extern_difftest: internal error: enumeration"
    let info ← getConstInfoInduct n
    let cs ← info.ctors.mapM fun c => do
      let cv ← getConstInfoCtor c
      unless cv.numFields == 0 do
        throwError "asm_extern_difftest: the constructor `{c}` has proof fields, which the difftest \
          does not construct"
      return mkConst c lvls
    let arr ← mkArrayLit ty cs
    return (mkAppN (mkConst ``Arg.pick) #[ty, arr, a], .enum cs.length, scalarWidth p.ty)
  | .struct =>
    let .const n lvls := ty.getAppFn | throwError "asm_extern_difftest: internal error: structure"
    let params := ty.getAppArgs
    let some ts ← Compiler.LCNF.hasTrivialImpureStructure? n
      | throwError "asm_extern_difftest: internal error: structure `{n}`"
    let ctor := getStructureCtor (← getEnv) n
    let fty ← withLocalDeclD `s ty fun s => do
      instantiateMVars (← inferType (.proj n ts.fieldIdx s))
    let (dec, dom, w) ← decoder fty a
    let ctorTy ← instantiateForall (← instantiateTypeLevelParams ctor.toConstantVal lvls) params
    let body ← withLocalDeclD `v fty fun v => do
      mkLambdaFVars #[v] (← mkFields ty (mkAppN (mkConst ctor.name lvls) params) ctorTy 0
        ts.fieldIdx v)
    return (← mkAppM ``Option.bind #[dec, body], dom, w)
  | .erased | .type => throwError "asm_extern_difftest: internal error: an erased value"

/-- The body of the reference, `Option UInt64`: decode the arguments of `f`'s remaining type
`ty` from `args`, starting at passed parameter `i`, apply `f`, encode the result. Records each
passed parameter, and returns the result's description. -/
partial def walk (args f ty : Expr) (i : Nat) (ps : IO.Ref (Array Param))
    (res : IO.Ref Result) : MetaM Expr := do
  match ← whnfR ty with
  | .forallE n d b _ =>
    if ← isProp d then
      mkGuard d (mkConst ``UInt64) fun h => walk args (mkApp f h) (b.instantiate1 h) i ps res
    else if (← whnfR d) == mkSort 1 then
      let u := mkConst ``Unit
      walk args (mkApp f u) (b.instantiate1 u) i ps res
    else
      let (dec, dom, w) ← decoder d (mkApp2 (mkConst ``argAt) args (mkRawNatLit i))
      let sse := dom matches .float32 | .float
      ps.modify (·.push { name := n.eraseMacroScopes.toString, type := toString (← ppExpr d)
                          domain := dom, sse, width := w })
      let k ← withLocalDeclD n d fun x => do
        mkLambdaFVars #[x] (← walk args (mkApp f x) (b.instantiate1 x) (i + 1) ps res)
      mkAppM ``Option.bind #[dec, k]
  | r =>
    let (p, _, inst) ← Classify.classifyValue r m!"the result"
    res.set (match p.ty with
      | .float32 => .float32
      | .float => .float
      | s => .int (scalarWidth s))
    let enc := mkAppN (mkConst (if p.ty.isSSE then ``encSSE else ``encScalar)) #[r, inst, f]
    return mkSome (mkConst ``UInt64) enc

/-- The C expression for the address of `sym`: a block-scope declaration with an assembler label,
so that its C name is not the routine's. -/
def addressPattern (k : Nat) (sym : String) : String :=
  s!"(\{ extern char difftest_addr_{k}[] __asm__(\"{sym}\"); \
    (size_t)difftest_addr_{k}; })"

/-- Add `ref`, the reference of the routine `decl` with prototype `proto`; returns the passed
parameters and the result. -/
def addRef (ref decl proto : Name) : MetaM (Array Param × Result) := do
  let declInfo ← getConstInfo decl
  let protoInfo ← getConstInfo proto
  let f := mkConst proto (protoInfo.levelParams.map fun _ => Level.zero)
  let ty ← instantiateTypeLevelParams declInfo.toConstantVal
    (declInfo.levelParams.map fun _ => Level.zero)
  let ps ← IO.mkRef #[]
  let res ← IO.mkRef (Result.int 64)
  let argsTy := mkApp (mkConst ``Array [0]) (mkConst ``Arg)
  let value ← withLocalDeclD `args argsTy fun args => do
    mkLambdaFVars #[args] (← walk args f ty 0 ps res)
  let value ← instantiateMVars value
  let type ← mkArrow argsTy (mkApp (mkConst ``Option [0]) (mkConst ``UInt64))
  addAndCompile <| .defnDecl {
    name := ref, levelParams := [], type, value, hints := .opaque, safety := .safe }
  return (← ps.get, ← res.get)

syntax (name := difftestMain) "asm_extern_difftest_main" : command

@[command_elab difftestMain] def elabDifftestMain : CommandElab := fun _ => do
  let env ← getEnv
  let manifests := (AsmExtern.manifestExt.getState env).qsort (·.toString < ·.toString)
  let gen := `AsmExternDifftest.Generated
  let mut routines := #[]
  for h : k in [0:manifests.size] do
    let decl := manifests[k].getPrefix
    let text ← liftCoreM <| AsmExtern.Info.manifestText decl
    let m ← match AsmExtern.Manifest.Manifest.parse text with
      | .ok m => pure m
      | .error e => throwError "asm_extern_difftest: the manifest of `{decl}`: {e}"
    if m.inPlace.isSome then continue
    let addr := gen ++ .mkSimple s!"addr_{k}"
    let ref := gen ++ .mkSimple s!"ref_{k}"
    elabCommand (← `(command|
      @[extern $(mkIdent `c):ident inline $(Syntax.mkStrLit (addressPattern k m.symbol)):str]
      opaque $(mkIdent addr):ident : Unit → USize))
    let (ps, res) ← liftTermElabM do
      try addRef ref m.decl m.prototype
      catch e => throwError "asm_extern_difftest: cannot test `{m.decl}`: {e.toMessageData}"
    routines := routines.push <| mkAppN (mkConst ``Routine.mk) #[
      toExpr m.decl.toString, toExpr m.symbol, toExpr m.prototype.toString,
      mkApp (mkConst addr) (mkConst ``Unit.unit), toExpr ps, toExpr res, mkConst ref]
  let table := gen ++ `routines
  liftTermElabM do
    let value ← mkArrayLit (mkConst ``Routine) routines.toList
    addAndCompile <| .defnDecl {
      name := table, levelParams := [], type := mkApp (mkConst ``Array [0]) (mkConst ``Routine),
      value, hints := .opaque, safety := .safe }
  elabCommand (← `(command|
    def $(mkIdent `main):ident (args : List String) : IO UInt32 :=
      AsmExtern.Difftest.run $(mkIdent table) args))

end AsmExtern.Difftest.Generate
