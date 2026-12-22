/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Compiler.LCNF.PhaseExt
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ExportAttr
public import Lean.Compiler.ModPkgExt
public import Lean.Compiler.NameMangling
public import Lean.Compiler.LCNF.Basic
public import AsmExtern.Manifest

/-!
# The compiled fallback wrapper

Checks of the compiled code of the fallback wrapper `X._asm_fallback` of an in-place routine `X`,
shared by the attribute (right after it compiles the wrapper) and by the reader (in the final
environment of the module):

* `finalMatches`: the wrapper's final signature is the extern's, so that its C function has the
  ABI that the routine's jump to it assumes;
* `reachesRoutine`: the wrapper's compiled code (final in this module, `mono` when imported)
  never calls `X` or any other `asm_extern` routine,
  directly or through the declarations its code calls (the compiler's auxiliary declarations and
  everything else with compiled code). A wrapper that called the routine (for instance through a
  `@[csimp]` lemma or `@[implemented_by]` on a helper of the prototype) would jump back into the
  routine on every shared argument, which does not terminate.
-/

open Lean

public section

namespace AsmExtern.Fallback

/-- Whether `n` is registered as an external symbol with the reserved prefix `asm_extern_`: an
`asm_extern` routine. -/
def isRoutine (env : Environment) (n : Name) : Bool :=
  match getExternAttrData? env n with
  | some d => d.entries.any fun
    | .standard _ s => s.startsWith "asm_extern_"
    | _ => false
  | none => false

/-- The declarations of `env` exported as the C symbol `sym` (`@[export sym]`), in this module and
in the imported ones. -/
def exportersOf (env : Environment) (sym : String) : Array Name := Id.run do
  let n := Name.mkSimple sym
  let mut out := #[]
  for (d, x) in (exportAttr.ext.getState env).2 do
    if x == n then out := out.push d
  for i in [0:env.header.moduleNames.size] do
    for (d, x) in exportAttr.ext.getModuleEntries env i do
      if x == n then out := out.push d
  return out

/-- The Lean declarations whose compiled C function is the symbol `sym`: those exported as `sym`,
and the declaration whose symbol stem (`l_` or `lp_<package>_` and its mangled name,
`getSymbolStem`) is `sym`, or whose boxed variant `n._boxed` is. A symbol that no Lean
declaration defines is foreign C. -/
def symbolDecls (env : Environment) (sym : String) : Array Name := Id.run do
  let mut out := exportersOf env sym
  -- The mangled name follows `l_`, or `lp_`, the mangled package name and `_`.
  let mut rests : Array String := #[]
  if sym.startsWith "l_" then rests := rests.push (sym.drop 2).toString
  if sym.startsWith "lp_" then
    let cs := sym.toList.toArray
    for h : k in [3:cs.size] do
      if cs[k] == '_' then rests := rests.push (String.ofList (cs.extract (k + 1) cs.size).toList)
  for r in rests do
    let some n := Name.demangle? r | continue
    let (n, stem) := match n with
      | .str p "_boxed" => (p, fun s => mkMangledBoxedName s)
      | n => (n, id)
    if env.contains n && stem (getSymbolStem env n) == sym && !out.contains n then
      out := out.push n
  return out

/-- The C identifiers in the inline pattern `p` of an `@[extern]` entry. -/
def patternIdents (p : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  for c in p.toList ++ [' '] do
    if c.isAlphanum || c == '_' then cur := cur.push c
    else
      if !cur.isEmpty && !(cur.front.isDigit) then out := out.push cur
      cur := ""
  return out

/-- The Lean declarations that the C code of the `@[extern]` declaration `n` calls by name: each
symbol of its standard entries, and each identifier of its inline patterns, that a Lean
declaration defines (`symbolDecls`). Without an extern entry, none. -/
def externDecls (env : Environment) (n : Name) : Array Name := Id.run do
  let some d := getExternAttrData? env n | return #[]
  let mut out := #[]
  for e in d.entries do
    let syms := match e with
      | .standard _ s => #[s]
      | .inline _ p => patternIdents p
      | _ => #[]
    for s in syms do
      for m in symbolDecls env s do
        unless m == n || out.contains m do out := out.push m
  return out

/-- The declarations that the compiled code of `c` calls (`const`, `fap` and `pap` values). -/
def callees (c : Compiler.LCNF.Code pu) : Array Name :=
  let visit : Compiler.LCNF.Code pu → StateM (Array Name) Unit
    | .let decl _ => match decl.value with
      | .const n .. | .fap n .. | .pap n .. => modify (·.push n)
      | _ => pure ()
    | _ => pure ()
  ((c.forM visit).run #[]).2

/-- The declarations that the compiled code of `n` calls: from its final (impure) code if it was
compiled in this module, otherwise from its `mono` code, which imported modules keep. For an
`@[extern]` declaration, the Lean declarations that define the C symbols it names (`externDecls`):
an external symbol can be a Lean function's C name. A declaration without code and without such
symbols (foreign C, or one the compiler never saw) calls nothing. -/
def calleesOf (n : Name) : CoreM (Array Name) := do
  let ext := externDecls (← getEnv) n
  unless ext.isEmpty do return ext
  if let some d ← Compiler.LCNF.getLocalImpureDecl? n then
    if let .code c := d.value then return callees c
    return #[]
  if let some d ← Compiler.LCNF.getMonoDecl? n then
    if let .code c := d.value then return callees c
  return #[]

/-- The first call chain, from `w`, through the compiled code of the declarations it calls
(`calleesOf`), to `decl` or to an `asm_extern` routine, if there is one: `w`, the declarations in
between, and the one reached. -/
def reachesRoutine (decl w : Name) : CoreM (Option (Array Name)) := do
  let env ← getEnv
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert w
  let mut queue : Array Name := #[w]
  let mut i := 0
  -- Each name enters the queue once.
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    for c in ← calleesOf n do
      if seen.contains c then continue
      parent := parent.insert c n
      if c == decl || isRoutine env c then
        let mut path := #[c]
        let mut k := c
        while let some p := parent.find? k do
          path := path.push p
          k := p
        return some path.reverse
      seen := seen.insert c
      queue := queue.push c
  return none

/-- Whether `w` has compiled code: a final (impure) declaration in this module, or a `mono`
declaration in an imported one. -/
def hasCode (w : Name) : CoreM Bool := do
  return (← Compiler.LCNF.getLocalImpureDecl? w).isSome || (← Compiler.LCNF.getMonoDecl? w).isSome

/-- Whether the final signature `fs` is the one that the manifest's signature `sig` gives:
the parameters' impure types and borrow flags, and the result's impure type. -/
def finalMatches (sig : Manifest.Signature) (fs : Compiler.LCNF.Signature .impure) : Bool :=
  let impure (p : Manifest.Param) : Expr := mkConst p.impureName
  fs.params.size == sig.params.size &&
    (fs.params.zip sig.params).all (fun (q, p) =>
      q.type.consumeMData == impure p && q.borrow == p.borrow) &&
    fs.type == mkConst sig.resultParam.impureName

end AsmExtern.Fallback
