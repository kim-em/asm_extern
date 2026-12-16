/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Syntax
public import Lean.Expr

/-!
# The reification grammar of the freeze

`reifyProgram v` is the canonical closed term for the Kraken program `v`, and `unreifyProgram`
decodes such a term back into a program, failing on anything outside the grammar. The attribute
evaluates the program once, reifies the value, has the kernel check `prog = reifyProgram v`, and then
emits code from `unreifyProgram (reifyProgram v)`: from the literal the kernel checked, read back
syntactically, rather than from the evaluated value.

The grammar is:
- every constructor is applied to *all* of its arguments, including the parameters and indices of
  the inductive families (`@Operation.mov W d s`, `@RegOrMem.reg W r`,
  `@Kraken.Directive.label Instr ConstExpr s`), with universe level `0` on `List`, `Option` and
  `Array`;
- an `Int64` is `Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat 64 n))` and a `UInt8` is
  `UInt8.ofBitVec (BitVec.ofNat 8 n)`, with `n` a raw literal in range, so each value has exactly
  one representation;
- strings and natural numbers are raw literals.

Kraken's derived `ToExpr` instances are not used: they produce `OfNat` and `Neg` instance terms, with
two shapes per integer type. The functions below have one clause (or one test) per constructor.
The clauses for `Operation` and `AvxOperation` were generated mechanically from Kraken's
`Kraken/X64/Syntax.lean`. A constructor added to Kraken makes the reifier fail to compile (its
matches have no wildcard), and the round-trip tests in `tests/AsmExternTests/RoundTrip.lean` cover
every constructor of the decoder.
-/

open Lean

@[expose] public section

namespace AsmExtern.Freeze

/-- The head constant (with no universe levels) and the arguments of an application. -/
def app (e : Expr) : Except String (Name × Array Expr) :=
  match e.getAppFn with
  | .const c [] => pure (c, e.getAppArgs)
  | f => throw s!"expected a constructor application, found {f}"

/-- The head constant, its universe levels and the arguments of an application. -/
def appL (e : Expr) : Except String (Name × List Level × Array Expr) :=
  match e.getAppFn with
  | .const c us => pure (c, us, e.getAppArgs)
  | f => throw s!"expected a constructor application, found {f}"

def arity {α : Type} (c : Name) (n : Nat) : Except String α :=
  throw s!"`{c}` applied to {n} arguments"

def checkEq (e expected : Expr) (what : String) : Except String Unit :=
  unless e == expected do
    throw s!"{what}: expected the argument {expected}, found {e}"

def checkLevels (c : Name) (us : List Level) : Except String Unit :=
  unless us == [Level.zero] do throw s!"`{c}` must be used at universe level 0"

/-! ## Literals -/

def rNat (n : Nat) : Expr := mkRawNatLit n

def uNat : Expr → Except String Nat
  | .lit (.natVal n) => pure n
  | e => throw s!"expected a raw natural-number literal, found {e}"

def rLabel (s : String) : Expr := .lit (.strVal s)

def uLabel : Expr → Except String String
  | .lit (.strVal s) => pure s
  | e => throw s!"expected a raw string literal, found {e}"

def rBool : Bool → Expr
  | true => mkConst ``Bool.true
  | false => mkConst ``Bool.false

def uBool (e : Expr) : Except String Bool := do
  let .const c [] := e | throw s!"expected a `Bool` constructor, found {e}"
  if c == ``Bool.true then return true
  if c == ``Bool.false then return false
  throw s!"expected a `Bool` constructor, found `{c}`"

/-- `BitVec.ofNat bits n`, with `n < 2 ^ bits` raw. -/
def rBitVec (bits n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit bits) (mkRawNatLit n)

def uBitVec (bits : Nat) (e : Expr) : Except String Nat := do
  let (c, args) ← app e
  unless c == ``BitVec.ofNat do throw s!"expected `BitVec.ofNat`, found `{c}`"
  let #[eb, en] := args | arity c args.size
  checkEq eb (mkRawNatLit bits) "BitVec.ofNat"
  let n ← uNat en
  unless n < 2 ^ bits do throw s!"`BitVec.ofNat {bits} {n}` is out of range"
  return n

/-- `Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat 64 n))`, with `0 ≤ n < 2^64`. -/
def rInt64 (i : Int64) : Expr :=
  mkApp (mkConst ``Int64.ofUInt64) <| mkApp (mkConst ``UInt64.ofBitVec) <|
    rBitVec 64 i.toUInt64.toNat

def uInt64 (e : Expr) : Except String Int64 := do
  let (c, args) ← app e
  unless c == ``Int64.ofUInt64 do throw s!"expected `Int64.ofUInt64`, found `{c}`"
  let #[e1] := args | arity c args.size
  let (c, args) ← app e1
  unless c == ``UInt64.ofBitVec do throw s!"expected `UInt64.ofBitVec`, found `{c}`"
  let #[e2] := args | arity c args.size
  let n ← uBitVec 64 e2
  return Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat 64 n))

/-- `UInt8.ofBitVec (BitVec.ofNat 8 n)`, with `0 ≤ n < 256`. -/
def rUInt8 (b : UInt8) : Expr :=
  mkApp (mkConst ``UInt8.ofBitVec) (rBitVec 8 b.toNat)

def uUInt8 (e : Expr) : Except String UInt8 := do
  let (c, args) ← app e
  unless c == ``UInt8.ofBitVec do throw s!"expected `UInt8.ofBitVec`, found `{c}`"
  let #[e1] := args | arity c args.size
  let n ← uBitVec 8 e1
  return UInt8.ofBitVec (BitVec.ofNat 8 n)

/-- `@Option.none ty` or `@Option.some ty x`. -/
def rOption {α : Type} (ty : Expr) (f : α → Expr) : Option α → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | some x => mkApp2 (mkConst ``Option.some [Level.zero]) ty (f x)

def uOption {α : Type} (ty : Expr) (f : Expr → Except String α) (e : Expr) :
    Except String (Option α) := do
  let (c, us, args) ← appL e
  checkLevels c us
  if c == ``Option.none then
    let #[t] := args | arity c args.size
    checkEq t ty "Option.none"
    return none
  if c == ``Option.some then
    let #[t, x] := args | arity c args.size
    checkEq t ty "Option.some"
    return some (← f x)
  throw s!"expected an `Option` constructor, found `{c}`"

/-- A list of `UInt8`, as a `List.cons`/`List.nil` chain. -/
def rBytes (l : List UInt8) : Expr :=
  let ty := mkConst ``UInt8
  l.foldr (fun b acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty (rUInt8 b) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

def uBytes (e : Expr) : Except String (List UInt8) := do
  let ty := mkConst ``UInt8
  let mut e := e
  let mut acc : Array UInt8 := #[]
  repeat
    let (c, us, args) ← appL e
    checkLevels c us
    if c == ``List.nil then
      let #[t] := args | arity c args.size
      checkEq t ty "List.nil"
      return acc.toList
    unless c == ``List.cons do throw s!"expected a `List UInt8` constructor, found `{c}`"
    let #[t, x, rest] := args | arity c args.size
    checkEq t ty "List.cons"
    acc := acc.push (← uUInt8 x)
    e := rest
  throw "unreachable"

/-- `ByteArray.mk (@Array.mk UInt8 l)`. -/
def rByteArray (b : ByteArray) : Expr :=
  mkApp (mkConst ``ByteArray.mk) <|
    mkApp2 (mkConst ``Array.mk [Level.zero]) (mkConst ``UInt8) (rBytes b.data.toList)

def uByteArray (e : Expr) : Except String ByteArray := do
  let (c, args) ← app e
  unless c == ``ByteArray.mk do throw s!"expected `ByteArray.mk`, found `{c}`"
  let #[e1] := args | arity c args.size
  let (c, us, args) ← appL e1
  checkLevels c us
  unless c == ``Array.mk do throw s!"expected `Array.mk`, found `{c}`"
  let #[t, l] := args | arity c args.size
  checkEq t (mkConst ``UInt8) "Array.mk"
  return ByteArray.mk (← uBytes l).toArray

/-! ## Enumerations -/

/-- Reify a `Width`. -/
def rWidth : Width → Expr
  | .W8 => mkConst ``Width.W8
  | .W16 => mkConst ``Width.W16
  | .W32 => mkConst ``Width.W32
  | .W64 => mkConst ``Width.W64

/-- Decode a `Width`. -/
def uWidth (e : Expr) : Except String Width := do
  let .const c [] := e | throw s!"expected a `Width` constructor, found {e}"
  if c == ``Width.W8 then return .W8
  if c == ``Width.W16 then return .W16
  if c == ``Width.W32 then return .W32
  if c == ``Width.W64 then return .W64
  throw s!"expected a `Width` constructor, found `{c}`"

/-- Reify a `AvxWidth`. -/
def rAvxWidth : AvxWidth → Expr
  | .W128 => mkConst ``AvxWidth.W128
  | .W256 => mkConst ``AvxWidth.W256
  | .W512 => mkConst ``AvxWidth.W512

/-- Decode a `AvxWidth`. -/
def uAvxWidth (e : Expr) : Except String AvxWidth := do
  let .const c [] := e | throw s!"expected a `AvxWidth` constructor, found {e}"
  if c == ``AvxWidth.W128 then return .W128
  if c == ``AvxWidth.W256 then return .W256
  if c == ``AvxWidth.W512 then return .W512
  throw s!"expected a `AvxWidth` constructor, found `{c}`"

/-- Reify a `FloatWidth`. -/
def rFloatWidth : FloatWidth → Expr
  | .W32 => mkConst ``FloatWidth.W32
  | .W64 => mkConst ``FloatWidth.W64

/-- Decode a `FloatWidth`. -/
def uFloatWidth (e : Expr) : Except String FloatWidth := do
  let .const c [] := e | throw s!"expected a `FloatWidth` constructor, found {e}"
  if c == ``FloatWidth.W32 then return .W32
  if c == ``FloatWidth.W64 then return .W64
  throw s!"expected a `FloatWidth` constructor, found `{c}`"

/-- Reify a `RegMm`. -/
def rRegMm : RegMm → Expr
  | .mm0 => mkConst ``RegMm.mm0
  | .mm1 => mkConst ``RegMm.mm1
  | .mm2 => mkConst ``RegMm.mm2
  | .mm3 => mkConst ``RegMm.mm3
  | .mm4 => mkConst ``RegMm.mm4
  | .mm5 => mkConst ``RegMm.mm5
  | .mm6 => mkConst ``RegMm.mm6
  | .mm7 => mkConst ``RegMm.mm7
  | .mm8 => mkConst ``RegMm.mm8
  | .mm9 => mkConst ``RegMm.mm9
  | .mm10 => mkConst ``RegMm.mm10
  | .mm11 => mkConst ``RegMm.mm11
  | .mm12 => mkConst ``RegMm.mm12
  | .mm13 => mkConst ``RegMm.mm13
  | .mm14 => mkConst ``RegMm.mm14
  | .mm15 => mkConst ``RegMm.mm15
  | .mm16 => mkConst ``RegMm.mm16
  | .mm17 => mkConst ``RegMm.mm17
  | .mm18 => mkConst ``RegMm.mm18
  | .mm19 => mkConst ``RegMm.mm19
  | .mm20 => mkConst ``RegMm.mm20
  | .mm21 => mkConst ``RegMm.mm21
  | .mm22 => mkConst ``RegMm.mm22
  | .mm23 => mkConst ``RegMm.mm23
  | .mm24 => mkConst ``RegMm.mm24
  | .mm25 => mkConst ``RegMm.mm25
  | .mm26 => mkConst ``RegMm.mm26
  | .mm27 => mkConst ``RegMm.mm27
  | .mm28 => mkConst ``RegMm.mm28
  | .mm29 => mkConst ``RegMm.mm29
  | .mm30 => mkConst ``RegMm.mm30
  | .mm31 => mkConst ``RegMm.mm31

/-- Decode a `RegMm`. -/
def uRegMm (e : Expr) : Except String RegMm := do
  let .const c [] := e | throw s!"expected a `RegMm` constructor, found {e}"
  if c == ``RegMm.mm0 then return .mm0
  if c == ``RegMm.mm1 then return .mm1
  if c == ``RegMm.mm2 then return .mm2
  if c == ``RegMm.mm3 then return .mm3
  if c == ``RegMm.mm4 then return .mm4
  if c == ``RegMm.mm5 then return .mm5
  if c == ``RegMm.mm6 then return .mm6
  if c == ``RegMm.mm7 then return .mm7
  if c == ``RegMm.mm8 then return .mm8
  if c == ``RegMm.mm9 then return .mm9
  if c == ``RegMm.mm10 then return .mm10
  if c == ``RegMm.mm11 then return .mm11
  if c == ``RegMm.mm12 then return .mm12
  if c == ``RegMm.mm13 then return .mm13
  if c == ``RegMm.mm14 then return .mm14
  if c == ``RegMm.mm15 then return .mm15
  if c == ``RegMm.mm16 then return .mm16
  if c == ``RegMm.mm17 then return .mm17
  if c == ``RegMm.mm18 then return .mm18
  if c == ``RegMm.mm19 then return .mm19
  if c == ``RegMm.mm20 then return .mm20
  if c == ``RegMm.mm21 then return .mm21
  if c == ``RegMm.mm22 then return .mm22
  if c == ``RegMm.mm23 then return .mm23
  if c == ``RegMm.mm24 then return .mm24
  if c == ``RegMm.mm25 then return .mm25
  if c == ``RegMm.mm26 then return .mm26
  if c == ``RegMm.mm27 then return .mm27
  if c == ``RegMm.mm28 then return .mm28
  if c == ``RegMm.mm29 then return .mm29
  if c == ``RegMm.mm30 then return .mm30
  if c == ``RegMm.mm31 then return .mm31
  throw s!"expected a `RegMm` constructor, found `{c}`"

/-- Reify a `Reg64`. -/
def rReg64 : Reg64 → Expr
  | .rax => mkConst ``Reg64.rax
  | .rbx => mkConst ``Reg64.rbx
  | .rcx => mkConst ``Reg64.rcx
  | .rdx => mkConst ``Reg64.rdx
  | .rsi => mkConst ``Reg64.rsi
  | .rdi => mkConst ``Reg64.rdi
  | .rsp => mkConst ``Reg64.rsp
  | .rbp => mkConst ``Reg64.rbp
  | .r8 => mkConst ``Reg64.r8
  | .r9 => mkConst ``Reg64.r9
  | .r10 => mkConst ``Reg64.r10
  | .r11 => mkConst ``Reg64.r11
  | .r12 => mkConst ``Reg64.r12
  | .r13 => mkConst ``Reg64.r13
  | .r14 => mkConst ``Reg64.r14
  | .r15 => mkConst ``Reg64.r15

/-- Decode a `Reg64`. -/
def uReg64 (e : Expr) : Except String Reg64 := do
  let .const c [] := e | throw s!"expected a `Reg64` constructor, found {e}"
  if c == ``Reg64.rax then return .rax
  if c == ``Reg64.rbx then return .rbx
  if c == ``Reg64.rcx then return .rcx
  if c == ``Reg64.rdx then return .rdx
  if c == ``Reg64.rsi then return .rsi
  if c == ``Reg64.rdi then return .rdi
  if c == ``Reg64.rsp then return .rsp
  if c == ``Reg64.rbp then return .rbp
  if c == ``Reg64.r8 then return .r8
  if c == ``Reg64.r9 then return .r9
  if c == ``Reg64.r10 then return .r10
  if c == ``Reg64.r11 then return .r11
  if c == ``Reg64.r12 then return .r12
  if c == ``Reg64.r13 then return .r13
  if c == ``Reg64.r14 then return .r14
  if c == ``Reg64.r15 then return .r15
  throw s!"expected a `Reg64` constructor, found `{c}`"

/-- Reify a `CondCode`. -/
def rCondCode : CondCode → Expr
  | .o => mkConst ``CondCode.o
  | .no => mkConst ``CondCode.no
  | .c => mkConst ``CondCode.c
  | .nc => mkConst ``CondCode.nc
  | .z => mkConst ``CondCode.z
  | .nz => mkConst ``CondCode.nz
  | .be => mkConst ``CondCode.be
  | .a => mkConst ``CondCode.a
  | .s => mkConst ``CondCode.s
  | .ns => mkConst ``CondCode.ns
  | .p => mkConst ``CondCode.p
  | .np => mkConst ``CondCode.np
  | .l => mkConst ``CondCode.l
  | .ge => mkConst ``CondCode.ge
  | .le => mkConst ``CondCode.le
  | .g => mkConst ``CondCode.g

/-- Decode a `CondCode`. -/
def uCondCode (e : Expr) : Except String CondCode := do
  let .const c [] := e | throw s!"expected a `CondCode` constructor, found {e}"
  if c == ``CondCode.o then return .o
  if c == ``CondCode.no then return .no
  if c == ``CondCode.c then return .c
  if c == ``CondCode.nc then return .nc
  if c == ``CondCode.z then return .z
  if c == ``CondCode.nz then return .nz
  if c == ``CondCode.be then return .be
  if c == ``CondCode.a then return .a
  if c == ``CondCode.s then return .s
  if c == ``CondCode.ns then return .ns
  if c == ``CondCode.p then return .p
  if c == ``CondCode.np then return .np
  if c == ``CondCode.l then return .l
  if c == ``CondCode.ge then return .ge
  if c == ``CondCode.le then return .le
  if c == ``CondCode.g then return .g
  throw s!"expected a `CondCode` constructor, found `{c}`"

/-- Reify a `PrefetchLevel`. -/
def rPrefetchLevel : PrefetchLevel → Expr
  | .t0 => mkConst ``PrefetchLevel.t0
  | .t1 => mkConst ``PrefetchLevel.t1
  | .t2 => mkConst ``PrefetchLevel.t2
  | .nta => mkConst ``PrefetchLevel.nta

/-- Decode a `PrefetchLevel`. -/
def uPrefetchLevel (e : Expr) : Except String PrefetchLevel := do
  let .const c [] := e | throw s!"expected a `PrefetchLevel` constructor, found {e}"
  if c == ``PrefetchLevel.t0 then return .t0
  if c == ``PrefetchLevel.t1 then return .t1
  if c == ``PrefetchLevel.t2 then return .t2
  if c == ``PrefetchLevel.nta then return .nta
  throw s!"expected a `PrefetchLevel` constructor, found `{c}`"

/-! ## Registers, constants and operands -/

def rReg {w : Width} : Reg w → Expr
  | .low r w => mkApp2 (mkConst ``Reg.low) (rReg64 r) (rWidth w)
  | .ah => mkConst ``Reg.ah
  | .bh => mkConst ``Reg.bh
  | .ch => mkConst ``Reg.ch
  | .dh => mkConst ``Reg.dh

def uReg (w : Width) (e : Expr) : Except String (Reg w) := do
  let (c, args) ← app e
  if c == ``Reg.low then
    let #[er, ew] := args | arity c args.size
    let r ← uReg64 er
    checkEq ew (rWidth w) "Reg.low"
    return .low r w
  let high (r : Reg .W8) : Except String (Reg w) := match w with
    | .W8 => do
      let #[] := args | arity c args.size
      return r
    | _ => throw s!"`{c}` is an 8-bit register, used at width {w}"
  if c == ``Reg.ah then return ← high .ah
  if c == ``Reg.bh then return ← high .bh
  if c == ``Reg.ch then return ← high .ch
  if c == ``Reg.dh then return ← high .dh
  throw s!"expected a `Reg` constructor, found `{c}`"

def rAvxReg {w : AvxWidth} : AvxReg w → Expr
  | .xmm r => mkApp (mkConst ``AvxReg.xmm) (rRegMm r)
  | .ymm r => mkApp (mkConst ``AvxReg.ymm) (rRegMm r)
  | .zmm r => mkApp (mkConst ``AvxReg.zmm) (rRegMm r)

/-- The `AvxReg w` of kind `k` (`0` for `xmm`, `1` for `ymm`, `2` for `zmm`), if `k` fits `w`. -/
def avxRegAt : (w : AvxWidth) → Nat → RegMm → Option (AvxReg w)
  | .W128, 0, r => some (.xmm r)
  | .W256, 1, r => some (.ymm r)
  | .W512, 2, r => some (.zmm r)
  | _, _, _ => none

def uAvxReg (w : AvxWidth) (e : Expr) : Except String (AvxReg w) := do
  let (c, args) ← app e
  let #[er] := args | arity c args.size
  let r ← uRegMm er
  let k ← if c == ``AvxReg.xmm then pure 0 else if c == ``AvxReg.ymm then pure 1
    else if c == ``AvxReg.zmm then pure 2
    else throw s!"expected an `AvxReg` constructor, found `{c}`"
  let some x := avxRegAt w k r | throw s!"`{c}` used at width {w}"
  return x

def rConstExpr : ConstExpr → Expr
  | .label l => mkApp (mkConst ``ConstExpr.label) (rLabel l)
  | .int64 i => mkApp (mkConst ``ConstExpr.int64) (rInt64 i)
  | .before_current_instruction => mkConst ``ConstExpr.before_current_instruction
  | .after_current_instruction => mkConst ``ConstExpr.after_current_instruction
  | .add a b => mkApp2 (mkConst ``ConstExpr.add) (rConstExpr a) (rConstExpr b)
  | .sub a b => mkApp2 (mkConst ``ConstExpr.sub) (rConstExpr a) (rConstExpr b)

partial def uConstExpr (e : Expr) : Except String ConstExpr := do
  let (c, args) ← app e
  if c == ``ConstExpr.label then
    let #[x] := args | arity c args.size
    return .label (← uLabel x)
  if c == ``ConstExpr.int64 then
    let #[x] := args | arity c args.size
    return .int64 (← uInt64 x)
  if c == ``ConstExpr.before_current_instruction then
    let #[] := args | arity c args.size
    return .before_current_instruction
  if c == ``ConstExpr.after_current_instruction then
    let #[] := args | arity c args.size
    return .after_current_instruction
  if c == ``ConstExpr.add then
    let #[a, b] := args | arity c args.size
    return .add (← uConstExpr a) (← uConstExpr b)
  if c == ``ConstExpr.sub then
    let #[a, b] := args | arity c args.size
    return .sub (← uConstExpr a) (← uConstExpr b)
  throw s!"expected a `ConstExpr` constructor, found `{c}`"

def rRegOrRip : RegOrRip → Expr
  | .reg r => mkApp (mkConst ``RegOrRip.reg) (rReg64 r)
  | .rip => mkConst ``RegOrRip.rip

def uRegOrRip (e : Expr) : Except String RegOrRip := do
  let (c, args) ← app e
  if c == ``RegOrRip.reg then
    let #[x] := args | arity c args.size
    return .reg (← uReg64 x)
  if c == ``RegOrRip.rip then
    let #[] := args | arity c args.size
    return .rip
  throw s!"expected a `RegOrRip` constructor, found `{c}`"

def rAddrIndex : AddrIndex → Expr
  | ⟨r, s⟩ => mkApp2 (mkConst ``AddrIndex.mk) (rReg64 r) (rWidth s)

def uAddrIndex (e : Expr) : Except String AddrIndex := do
  let (c, args) ← app e
  unless c == ``AddrIndex.mk do throw s!"expected `AddrIndex.mk`, found `{c}`"
  let #[r, s] := args | arity c args.size
  return ⟨← uReg64 r, ← uWidth s⟩

def rAddrExpr : AddrExpr → Expr
  | ⟨b, i, d⟩ => mkApp3 (mkConst ``AddrExpr.mk) (rOption (mkConst ``RegOrRip) rRegOrRip b)
      (rOption (mkConst ``AddrIndex) rAddrIndex i) (rConstExpr d)

def uAddrExpr (e : Expr) : Except String AddrExpr := do
  let (c, args) ← app e
  unless c == ``AddrExpr.mk do throw s!"expected `AddrExpr.mk`, found `{c}`"
  let #[b, i, d] := args | arity c args.size
  return ⟨← uOption (mkConst ``RegOrRip) uRegOrRip b, ← uOption (mkConst ``AddrIndex) uAddrIndex i,
    ← uConstExpr d⟩

def rRegOrMem {w : Width} : RegOrMem w → Expr
  | .reg r => mkApp2 (mkConst ``RegOrMem.reg) (rWidth w) (rReg r)
  | .mem a => mkApp2 (mkConst ``RegOrMem.mem) (rWidth w) (rAddrExpr a)

def uRegOrMem (w : Width) (e : Expr) : Except String (RegOrMem w) := do
  let (c, args) ← app e
  let #[ew, x] := args | arity c args.size
  checkEq ew (rWidth w) s!"{c}"
  if c == ``RegOrMem.reg then return .reg (← uReg w x)
  if c == ``RegOrMem.mem then return .mem (← uAddrExpr x)
  throw s!"expected a `RegOrMem` constructor, found `{c}`"

def rAvxRegOrMem {w : AvxWidth} : AvxRegOrMem w → Expr
  | .avx r => mkApp2 (mkConst ``AvxRegOrMem.avx) (rAvxWidth w) (rAvxReg r)
  | .mem a => mkApp2 (mkConst ``AvxRegOrMem.mem) (rAvxWidth w) (rAddrExpr a)

def uAvxRegOrMem (w : AvxWidth) (e : Expr) : Except String (AvxRegOrMem w) := do
  let (c, args) ← app e
  let #[ew, x] := args | arity c args.size
  checkEq ew (rAvxWidth w) s!"{c}"
  if c == ``AvxRegOrMem.avx then return .avx (← uAvxReg w x)
  if c == ``AvxRegOrMem.mem then return .mem (← uAddrExpr x)
  throw s!"expected an `AvxRegOrMem` constructor, found `{c}`"

def rAvxShiftCount : AvxShiftCount → Expr
  | .regOrMem x => mkApp (mkConst ``AvxShiftCount.regOrMem) (rAvxRegOrMem x)
  | .imm8 v => mkApp (mkConst ``AvxShiftCount.imm8) (rConstExpr v)

def uAvxShiftCount (e : Expr) : Except String AvxShiftCount := do
  let (c, args) ← app e
  if c == ``AvxShiftCount.regOrMem then
    let #[x] := args | arity c args.size
    return .regOrMem (← uAvxRegOrMem .W128 x)
  if c == ``AvxShiftCount.imm8 then
    let #[v] := args | arity c args.size
    return .imm8 (← uConstExpr v)
  throw s!"expected an `AvxShiftCount` constructor, found `{c}`"

def rOperand {w : Width} : Operand w → Expr
  | .regOrMem m => mkApp2 (mkConst ``Operand.regOrMem) (rWidth w) (rRegOrMem m)
  | .imm c => mkApp2 (mkConst ``Operand.imm) (rWidth w) (rConstExpr c)

def uOperand (w : Width) (e : Expr) : Except String (Operand w) := do
  let (c, args) ← app e
  let #[ew, x] := args | arity c args.size
  checkEq ew (rWidth w) s!"{c}"
  if c == ``Operand.regOrMem then return .regOrMem (← uRegOrMem w x)
  if c == ``Operand.imm then return .imm (← uConstExpr x)
  throw s!"expected an `Operand` constructor, found `{c}`"

def rShiftCountExpr : ShiftCountExpr → Expr
  | .cl => mkConst ``ShiftCountExpr.cl
  | .imm8 c => mkApp (mkConst ``ShiftCountExpr.imm8) (rConstExpr c)

def uShiftCountExpr (e : Expr) : Except String ShiftCountExpr := do
  let (c, args) ← app e
  if c == ``ShiftCountExpr.cl then
    let #[] := args | arity c args.size
    return .cl
  if c == ``ShiftCountExpr.imm8 then
    let #[x] := args | arity c args.size
    return .imm8 (← uConstExpr x)
  throw s!"expected a `ShiftCountExpr` constructor, found `{c}`"

def rRelRegOrMem : RelRegOrMem → Expr
  | .rel c => mkApp (mkConst ``RelRegOrMem.rel) (rConstExpr c)
  | .reg r => mkApp (mkConst ``RelRegOrMem.reg) (rReg r)
  | .mem a => mkApp (mkConst ``RelRegOrMem.mem) (rAddrExpr a)

def uRelRegOrMem (e : Expr) : Except String RelRegOrMem := do
  let (c, args) ← app e
  let #[x] := args | arity c args.size
  if c == ``RelRegOrMem.rel then return .rel (← uConstExpr x)
  if c == ``RelRegOrMem.reg then return .reg (← uReg .W64 x)
  if c == ``RelRegOrMem.mem then return .mem (← uAddrExpr x)
  throw s!"expected a `RelRegOrMem` constructor, found `{c}`"

/-! ## Operations

Generated from the constructors of `Operation` and `AvxOperation` in `Kraken/X64/Syntax.lean`. -/

/-- Reify an `Operation`, with every argument explicit. -/
def rOperation {w : Width} : Operation w → Expr
  | .mov a1 a2 => mkAppN (mkConst ``Operation.mov) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .movsx (w' := wp) a2 a3 => mkAppN (mkConst ``Operation.movsx) #[(rWidth w), (rWidth wp), (rRegOrMem a2), (rRegOrMem a3)]
  | .movzx (w' := wp) a2 a3 => mkAppN (mkConst ``Operation.movzx) #[(rWidth w), (rWidth wp), (rRegOrMem a2), (rRegOrMem a3)]
  | .push a1 => mkAppN (mkConst ``Operation.push) #[(rWidth w), (rOperand a1)]
  | .pop a1 => mkAppN (mkConst ``Operation.pop) #[(rWidth w), (rRegOrMem a1)]
  | .setcc a1 a2 => mkAppN (mkConst ``Operation.setcc) #[(rWidth w), (rCondCode a1), (rRegOrMem a2)]
  | .cmovcc a1 a2 a3 => mkAppN (mkConst ``Operation.cmovcc) #[(rWidth w), (rCondCode a1), (rReg a2), (rRegOrMem a3)]
  | .movs a1 => mkAppN (mkConst ``Operation.movs) #[(rWidth w), (rBool a1)]
  | .stos a1 => mkAppN (mkConst ``Operation.stos) #[(rWidth w), (rBool a1)]
  | .lea a1 a2 => mkAppN (mkConst ``Operation.lea) #[(rWidth w), (rReg a1), (rAddrExpr a2)]
  | .add a1 a2 => mkAppN (mkConst ``Operation.add) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .adc a1 a2 => mkAppN (mkConst ``Operation.adc) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .adcx a1 a2 => mkAppN (mkConst ``Operation.adcx) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .adox a1 a2 => mkAppN (mkConst ``Operation.adox) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .inc a1 => mkAppN (mkConst ``Operation.inc) #[(rWidth w), (rRegOrMem a1)]
  | .dec a1 => mkAppN (mkConst ``Operation.dec) #[(rWidth w), (rRegOrMem a1)]
  | .neg a1 => mkAppN (mkConst ``Operation.neg) #[(rWidth w), (rRegOrMem a1)]
  | .sub a1 a2 => mkAppN (mkConst ``Operation.sub) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .sbb a1 a2 => mkAppN (mkConst ``Operation.sbb) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .cmp a1 a2 => mkAppN (mkConst ``Operation.cmp) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .mul a1 => mkAppN (mkConst ``Operation.mul) #[(rWidth w), (rRegOrMem a1)]
  | .mulx a1 a2 a3 => mkAppN (mkConst ``Operation.mulx) #[(rWidth w), (rReg a1), (rReg a2), (rRegOrMem a3)]
  | .imul1 a1 => mkAppN (mkConst ``Operation.imul1) #[(rWidth w), (rRegOrMem a1)]
  | .imul a1 a2 a3 => mkAppN (mkConst ``Operation.imul) #[(rWidth w), (rOption (mkApp (mkConst ``RegOrMem) (rWidth w)) rRegOrMem a1), (rRegOrMem a2), (rOperand a3)]
  | .div a1 => mkAppN (mkConst ``Operation.div) #[(rWidth w), (rRegOrMem a1)]
  | .idiv a1 => mkAppN (mkConst ``Operation.idiv) #[(rWidth w), (rRegOrMem a1)]
  | .test a1 a2 => mkAppN (mkConst ``Operation.test) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .and a1 a2 => mkAppN (mkConst ``Operation.and) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .not a1 => mkAppN (mkConst ``Operation.not) #[(rWidth w), (rRegOrMem a1)]
  | .or a1 a2 => mkAppN (mkConst ``Operation.or) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .xor a1 a2 => mkAppN (mkConst ``Operation.xor) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .shl a1 a2 => mkAppN (mkConst ``Operation.shl) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .shr a1 a2 => mkAppN (mkConst ``Operation.shr) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .sar a1 a2 => mkAppN (mkConst ``Operation.sar) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .shld a1 a2 a3 => mkAppN (mkConst ``Operation.shld) #[(rWidth w), (rRegOrMem a1), (rReg a2), (rShiftCountExpr a3)]
  | .shrd a1 a2 a3 => mkAppN (mkConst ``Operation.shrd) #[(rWidth w), (rRegOrMem a1), (rReg a2), (rShiftCountExpr a3)]
  | .rol a1 a2 => mkAppN (mkConst ``Operation.rol) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .ror a1 a2 => mkAppN (mkConst ``Operation.ror) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .rcl a1 a2 => mkAppN (mkConst ``Operation.rcl) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .rcr a1 a2 => mkAppN (mkConst ``Operation.rcr) #[(rWidth w), (rRegOrMem a1), (rShiftCountExpr a2)]
  | .bswap a1 => mkAppN (mkConst ``Operation.bswap) #[(rWidth w), (rReg a1)]
  | .tzcnt a1 a2 => mkAppN (mkConst ``Operation.tzcnt) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .lzcnt a1 a2 => mkAppN (mkConst ``Operation.lzcnt) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .bsf a1 a2 => mkAppN (mkConst ``Operation.bsf) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .bsr a1 a2 => mkAppN (mkConst ``Operation.bsr) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .popcnt a1 a2 => mkAppN (mkConst ``Operation.popcnt) #[(rWidth w), (rReg a1), (rRegOrMem a2)]
  | .btc a1 a2 => mkAppN (mkConst ``Operation.btc) #[(rWidth w), (rRegOrMem a1), (rOperand a2)]
  | .xchg a1 a2 => mkAppN (mkConst ``Operation.xchg) #[(rWidth w), (rRegOrMem a1), (rReg a2)]
  | .rorx a1 a2 a3 => mkAppN (mkConst ``Operation.rorx) #[(rWidth w), (rReg a1), (rRegOrMem a2), (rConstExpr a3)]
  | .shlx a1 a2 a3 => mkAppN (mkConst ``Operation.shlx) #[(rWidth w), (rReg a1), (rRegOrMem a2), (rReg a3)]
  | .shrx a1 a2 a3 => mkAppN (mkConst ``Operation.shrx) #[(rWidth w), (rReg a1), (rRegOrMem a2), (rReg a3)]
  | .sarx a1 a2 a3 => mkAppN (mkConst ``Operation.sarx) #[(rWidth w), (rReg a1), (rRegOrMem a2), (rReg a3)]
  | .cld => mkAppN (mkConst ``Operation.cld) #[(rWidth w)]
  | .std => mkAppN (mkConst ``Operation.std) #[(rWidth w)]
  | .jcc a1 a2 => mkAppN (mkConst ``Operation.jcc) #[(rWidth w), (rCondCode a1), (rLabel a2)]
  | .jrcxz a1 => mkAppN (mkConst ``Operation.jrcxz) #[(rWidth w), (rLabel a1)]
  | .jmp a1 => mkAppN (mkConst ``Operation.jmp) #[(rWidth w), (rRelRegOrMem a1)]
  | .call a1 => mkAppN (mkConst ``Operation.call) #[(rWidth w), (rRelRegOrMem a1)]
  | .ret => mkAppN (mkConst ``Operation.ret) #[(rWidth w)]
  | .nop a1 => mkAppN (mkConst ``Operation.nop) #[(rWidth w), (rNat a1)]
  | .nopalign a1 a2 => mkAppN (mkConst ``Operation.nopalign) #[(rWidth w), (rNat a1), (rOption (mkConst ``Nat) rNat a2)]
  | .prefetch a1 a2 => mkAppN (mkConst ``Operation.prefetch) #[(rWidth w), (rPrefetchLevel a1), (rAddrExpr a2)]

/-- Decode an `Operation w`, the inverse of `rOperation`. -/
def uOperation (w : Width) (e : Expr) : Except String (Operation w) := do
  let (c, args) ← app e
  if c == ``Operation.mov then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.mov"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .mov a1 a2
  if c == ``Operation.movsx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.movsx"
    let wp ← uWidth e0
    let a2 ← uRegOrMem w e1
    let a3 ← uRegOrMem wp e2
    return .movsx (w' := wp) a2 a3
  if c == ``Operation.movzx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.movzx"
    let wp ← uWidth e0
    let a2 ← uRegOrMem w e1
    let a3 ← uRegOrMem wp e2
    return .movzx (w' := wp) a2 a3
  if c == ``Operation.push then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.push"
    let a1 ← uOperand w e0
    return .push a1
  if c == ``Operation.pop then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.pop"
    let a1 ← uRegOrMem w e0
    return .pop a1
  if c == ``Operation.setcc then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.setcc"
    let a1 ← uCondCode e0
    let a2 ← uRegOrMem w e1
    return .setcc a1 a2
  if c == ``Operation.cmovcc then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.cmovcc"
    let a1 ← uCondCode e0
    let a2 ← uReg w e1
    let a3 ← uRegOrMem w e2
    return .cmovcc a1 a2 a3
  if c == ``Operation.movs then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.movs"
    let a1 ← uBool e0
    return .movs a1
  if c == ``Operation.stos then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.stos"
    let a1 ← uBool e0
    return .stos a1
  if c == ``Operation.lea then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.lea"
    let a1 ← uReg w e0
    let a2 ← uAddrExpr e1
    return .lea a1 a2
  if c == ``Operation.add then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.add"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .add a1 a2
  if c == ``Operation.adc then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.adc"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .adc a1 a2
  if c == ``Operation.adcx then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.adcx"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .adcx a1 a2
  if c == ``Operation.adox then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.adox"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .adox a1 a2
  if c == ``Operation.inc then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.inc"
    let a1 ← uRegOrMem w e0
    return .inc a1
  if c == ``Operation.dec then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.dec"
    let a1 ← uRegOrMem w e0
    return .dec a1
  if c == ``Operation.neg then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.neg"
    let a1 ← uRegOrMem w e0
    return .neg a1
  if c == ``Operation.sub then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.sub"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .sub a1 a2
  if c == ``Operation.sbb then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.sbb"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .sbb a1 a2
  if c == ``Operation.cmp then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.cmp"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .cmp a1 a2
  if c == ``Operation.mul then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.mul"
    let a1 ← uRegOrMem w e0
    return .mul a1
  if c == ``Operation.mulx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.mulx"
    let a1 ← uReg w e0
    let a2 ← uReg w e1
    let a3 ← uRegOrMem w e2
    return .mulx a1 a2 a3
  if c == ``Operation.imul1 then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.imul1"
    let a1 ← uRegOrMem w e0
    return .imul1 a1
  if c == ``Operation.imul then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.imul"
    let a1 ← uOption (mkApp (mkConst ``RegOrMem) (rWidth w)) (uRegOrMem w) e0
    let a2 ← uRegOrMem w e1
    let a3 ← uOperand w e2
    return .imul a1 a2 a3
  if c == ``Operation.div then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.div"
    let a1 ← uRegOrMem w e0
    return .div a1
  if c == ``Operation.idiv then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.idiv"
    let a1 ← uRegOrMem w e0
    return .idiv a1
  if c == ``Operation.test then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.test"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .test a1 a2
  if c == ``Operation.and then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.and"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .and a1 a2
  if c == ``Operation.not then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.not"
    let a1 ← uRegOrMem w e0
    return .not a1
  if c == ``Operation.or then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.or"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .or a1 a2
  if c == ``Operation.xor then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.xor"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .xor a1 a2
  if c == ``Operation.shl then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.shl"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .shl a1 a2
  if c == ``Operation.shr then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.shr"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .shr a1 a2
  if c == ``Operation.sar then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.sar"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .sar a1 a2
  if c == ``Operation.shld then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.shld"
    let a1 ← uRegOrMem w e0
    let a2 ← uReg w e1
    let a3 ← uShiftCountExpr e2
    return .shld a1 a2 a3
  if c == ``Operation.shrd then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.shrd"
    let a1 ← uRegOrMem w e0
    let a2 ← uReg w e1
    let a3 ← uShiftCountExpr e2
    return .shrd a1 a2 a3
  if c == ``Operation.rol then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.rol"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .rol a1 a2
  if c == ``Operation.ror then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.ror"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .ror a1 a2
  if c == ``Operation.rcl then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.rcl"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .rcl a1 a2
  if c == ``Operation.rcr then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.rcr"
    let a1 ← uRegOrMem w e0
    let a2 ← uShiftCountExpr e1
    return .rcr a1 a2
  if c == ``Operation.bswap then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.bswap"
    let a1 ← uReg w e0
    return .bswap a1
  if c == ``Operation.tzcnt then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.tzcnt"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .tzcnt a1 a2
  if c == ``Operation.lzcnt then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.lzcnt"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .lzcnt a1 a2
  if c == ``Operation.bsf then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.bsf"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .bsf a1 a2
  if c == ``Operation.bsr then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.bsr"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .bsr a1 a2
  if c == ``Operation.popcnt then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.popcnt"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    return .popcnt a1 a2
  if c == ``Operation.btc then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.btc"
    let a1 ← uRegOrMem w e0
    let a2 ← uOperand w e1
    return .btc a1 a2
  if c == ``Operation.xchg then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.xchg"
    let a1 ← uRegOrMem w e0
    let a2 ← uReg w e1
    return .xchg a1 a2
  if c == ``Operation.rorx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.rorx"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    let a3 ← uConstExpr e2
    return .rorx a1 a2 a3
  if c == ``Operation.shlx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.shlx"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    let a3 ← uReg w e2
    return .shlx a1 a2 a3
  if c == ``Operation.shrx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.shrx"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    let a3 ← uReg w e2
    return .shrx a1 a2 a3
  if c == ``Operation.sarx then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.sarx"
    let a1 ← uReg w e0
    let a2 ← uRegOrMem w e1
    let a3 ← uReg w e2
    return .sarx a1 a2 a3
  if c == ``Operation.cld then
    let #[ew] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.cld"
    return .cld
  if c == ``Operation.std then
    let #[ew] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.std"
    return .std
  if c == ``Operation.jcc then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.jcc"
    let a1 ← uCondCode e0
    let a2 ← uLabel e1
    return .jcc a1 a2
  if c == ``Operation.jrcxz then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.jrcxz"
    let a1 ← uLabel e0
    return .jrcxz a1
  if c == ``Operation.jmp then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.jmp"
    let a1 ← uRelRegOrMem e0
    return .jmp a1
  if c == ``Operation.call then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.call"
    let a1 ← uRelRegOrMem e0
    return .call a1
  if c == ``Operation.ret then
    let #[ew] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.ret"
    return .ret
  if c == ``Operation.nop then
    let #[ew, e0] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.nop"
    let a1 ← uNat e0
    return .nop a1
  if c == ``Operation.nopalign then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.nopalign"
    let a1 ← uNat e0
    let a2 ← uOption (mkConst ``Nat) uNat e1
    return .nopalign a1 a2
  if c == ``Operation.prefetch then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rWidth w) "Operation.prefetch"
    let a1 ← uPrefetchLevel e0
    let a2 ← uAddrExpr e1
    return .prefetch a1 a2
  throw s!"expected an `Operation` constructor, found `{c}`"

/-- Reify an `AvxOperation`, with every argument explicit. -/
def rAvxOperation {w : AvxWidth} : AvxOperation w → Expr
  | .movups a1 a2 => mkAppN (mkConst ``AvxOperation.movups) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vmovups a1 a2 => mkAppN (mkConst ``AvxOperation.vmovups) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .movaps a1 a2 => mkAppN (mkConst ``AvxOperation.movaps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vmovaps a1 a2 => mkAppN (mkConst ``AvxOperation.vmovaps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .movapd a1 a2 => mkAppN (mkConst ``AvxOperation.movapd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vmovdqa a1 a2 => mkAppN (mkConst ``AvxOperation.vmovdqa) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .subps a1 a2 => mkAppN (mkConst ``AvxOperation.subps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .addps a1 a2 => mkAppN (mkConst ``AvxOperation.addps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .andps a1 a2 => mkAppN (mkConst ``AvxOperation.andps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .andpd a1 a2 => mkAppN (mkConst ``AvxOperation.andpd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .andnps a1 a2 => mkAppN (mkConst ``AvxOperation.andnps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .andnpd a1 a2 => mkAppN (mkConst ``AvxOperation.andnpd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .orps a1 a2 => mkAppN (mkConst ``AvxOperation.orps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .orpd a1 a2 => mkAppN (mkConst ``AvxOperation.orpd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .xorps a1 a2 => mkAppN (mkConst ``AvxOperation.xorps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .xorpd a1 a2 => mkAppN (mkConst ``AvxOperation.xorpd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .movdqu a1 a2 => mkAppN (mkConst ``AvxOperation.movdqu) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .movdqa a1 a2 => mkAppN (mkConst ``AvxOperation.movdqa) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .padd a1 a2 a3 => mkAppN (mkConst ``AvxOperation.padd) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .pshufb a1 a2 => mkAppN (mkConst ``AvxOperation.pshufb) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .pand a1 a2 => mkAppN (mkConst ``AvxOperation.pand) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .pandn a1 a2 => mkAppN (mkConst ``AvxOperation.pandn) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .por a1 a2 => mkAppN (mkConst ``AvxOperation.por) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .pxor a1 a2 => mkAppN (mkConst ``AvxOperation.pxor) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .psll a1 a2 a3 => mkAppN (mkConst ``AvxOperation.psll) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxShiftCount a3)]
  | .psrl a1 a2 a3 => mkAppN (mkConst ``AvxOperation.psrl) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxShiftCount a3)]
  | .punpckl a1 a2 a3 => mkAppN (mkConst ``AvxOperation.punpckl) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .punpckh a1 a2 a3 => mkAppN (mkConst ``AvxOperation.punpckh) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .pcmpeqb a1 a2 => mkAppN (mkConst ``AvxOperation.pcmpeqb) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .pmovmskb a1 a2 a3 => mkAppN (mkConst ``AvxOperation.pmovmskb) #[(rAvxWidth w), (rWidth a1), (rReg a2), (rAvxReg a3)]
  | .pshufd a1 a2 a3 => mkAppN (mkConst ``AvxOperation.pshufd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rConstExpr a3)]
  | .palignr a1 a2 a3 => mkAppN (mkConst ``AvxOperation.palignr) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rConstExpr a3)]
  | .pblendw a1 a2 a3 => mkAppN (mkConst ``AvxOperation.pblendw) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rConstExpr a3)]
  | .movIn a1 a2 a3 => mkAppN (mkConst ``AvxOperation.movIn) #[(rAvxWidth w), (rWidth a1), (rAvxReg a2), (rRegOrMem a3)]
  | .movOut a1 a2 a3 => mkAppN (mkConst ``AvxOperation.movOut) #[(rAvxWidth w), (rWidth a1), (rRegOrMem a2), (rAvxReg a3)]
  | .movq a1 a2 => mkAppN (mkConst ``AvxOperation.movq) #[(rAvxWidth w), (rAvxReg a1), (rAvxReg a2)]
  | .movScalar a1 a2 a3 => mkAppN (mkConst ``AvxOperation.movScalar) #[(rAvxWidth w), (rFloatWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .adds a1 a2 a3 => mkAppN (mkConst ``AvxOperation.adds) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .subs a1 a2 a3 => mkAppN (mkConst ``AvxOperation.subs) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .muls a1 a2 a3 => mkAppN (mkConst ``AvxOperation.muls) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .divs a1 a2 a3 => mkAppN (mkConst ``AvxOperation.divs) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .sqrts a1 a2 a3 => mkAppN (mkConst ``AvxOperation.sqrts) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .mins a1 a2 a3 => mkAppN (mkConst ``AvxOperation.mins) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .maxs a1 a2 a3 => mkAppN (mkConst ``AvxOperation.maxs) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .cvts2s a1 a2 a3 => mkAppN (mkConst ``AvxOperation.cvts2s) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .ucomis a1 a2 a3 => mkAppN (mkConst ``AvxOperation.ucomis) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .comis a1 a2 a3 => mkAppN (mkConst ``AvxOperation.comis) #[(rAvxWidth w), (rFloatWidth a1), (rAvxReg a2), (rAvxRegOrMem a3)]
  | .cvtsi2s a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.cvtsi2s) #[(rAvxWidth w), (rFloatWidth a1), (rWidth a2), (rAvxReg a3), (rRegOrMem a4)]
  | .cvtts2si a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.cvtts2si) #[(rAvxWidth w), (rFloatWidth a1), (rWidth a2), (rReg a3), (rAvxRegOrMem a4)]
  | .vmovdqu a1 a2 => mkAppN (mkConst ``AvxOperation.vmovdqu) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vmovIn a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vmovIn) #[(rAvxWidth w), (rWidth a1), (rAvxReg a2), (rRegOrMem a3)]
  | .vmovOut a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vmovOut) #[(rAvxWidth w), (rWidth a1), (rRegOrMem a2), (rAvxReg a3)]
  | .vmovq a1 a2 => mkAppN (mkConst ``AvxOperation.vmovq) #[(rAvxWidth w), (rAvxReg a1), (rAvxReg a2)]
  | .vzeroupper => mkAppN (mkConst ``AvxOperation.vzeroupper) #[(rAvxWidth w)]
  | .sha256rnds2 a1 a2 => mkAppN (mkConst ``AvxOperation.sha256rnds2) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .sha256msg1 a1 a2 => mkAppN (mkConst ``AvxOperation.sha256msg1) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .sha256msg2 a1 a2 => mkAppN (mkConst ``AvxOperation.sha256msg2) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vmovdqu32 a1 a2 => mkAppN (mkConst ``AvxOperation.vmovdqu32) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vmovdqa32 a1 a2 => mkAppN (mkConst ``AvxOperation.vmovdqa32) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2)]
  | .vpadd a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpadd) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rAvxRegOrMem a4)]
  | .vpror a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpror) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rConstExpr a4)]
  | .vpternlogd a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpternlogd) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rConstExpr a4)]
  | .vpshufb a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vpshufb) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .vshufps a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vshufps) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rConstExpr a4)]
  | .vpermi2 a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpermi2) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rAvxRegOrMem a4)]
  | .vinserti64x4 a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vinserti64x4) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rConstExpr a4)]
  | .vpsll a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpsll) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rAvxShiftCount a4)]
  | .vpsrl a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpsrl) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rAvxShiftCount a4)]
  | .vpand a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vpand) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .vpandn a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vpandn) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .vpor a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vpor) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .vpxor a1 a2 a3 => mkAppN (mkConst ``AvxOperation.vpxor) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3)]
  | .vpunpckl a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpunpckl) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rAvxRegOrMem a4)]
  | .vpunpckh a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vpunpckh) #[(rAvxWidth w), (rWidth a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rAvxRegOrMem a4)]
  | .vperm2i128 a1 a2 a3 a4 => mkAppN (mkConst ``AvxOperation.vperm2i128) #[(rAvxWidth w), (rAvxRegOrMem a1), (rAvxRegOrMem a2), (rAvxRegOrMem a3), (rConstExpr a4)]

/-- Decode an `AvxOperation w`, the inverse of `rAvxOperation`. -/
def uAvxOperation (w : AvxWidth) (e : Expr) : Except String (AvxOperation w) := do
  let (c, args) ← app e
  if c == ``AvxOperation.movups then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movups"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .movups a1 a2
  if c == ``AvxOperation.vmovups then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovups"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .vmovups a1 a2
  if c == ``AvxOperation.movaps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movaps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .movaps a1 a2
  if c == ``AvxOperation.vmovaps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovaps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .vmovaps a1 a2
  if c == ``AvxOperation.movapd then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movapd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .movapd a1 a2
  if c == ``AvxOperation.vmovdqa then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovdqa"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .vmovdqa a1 a2
  if c == ``AvxOperation.subps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.subps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .subps a1 a2
  if c == ``AvxOperation.addps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.addps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .addps a1 a2
  if c == ``AvxOperation.andps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.andps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .andps a1 a2
  if c == ``AvxOperation.andpd then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.andpd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .andpd a1 a2
  if c == ``AvxOperation.andnps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.andnps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .andnps a1 a2
  if c == ``AvxOperation.andnpd then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.andnpd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .andnpd a1 a2
  if c == ``AvxOperation.orps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.orps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .orps a1 a2
  if c == ``AvxOperation.orpd then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.orpd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .orpd a1 a2
  if c == ``AvxOperation.xorps then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.xorps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .xorps a1 a2
  if c == ``AvxOperation.xorpd then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.xorpd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .xorpd a1 a2
  if c == ``AvxOperation.movdqu then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movdqu"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .movdqu a1 a2
  if c == ``AvxOperation.movdqa then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movdqa"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .movdqa a1 a2
  if c == ``AvxOperation.padd then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.padd"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .padd a1 a2 a3
  if c == ``AvxOperation.pshufb then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pshufb"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .pshufb a1 a2
  if c == ``AvxOperation.pand then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pand"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .pand a1 a2
  if c == ``AvxOperation.pandn then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pandn"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .pandn a1 a2
  if c == ``AvxOperation.por then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.por"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .por a1 a2
  if c == ``AvxOperation.pxor then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pxor"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .pxor a1 a2
  if c == ``AvxOperation.psll then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.psll"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxShiftCount e2
    return .psll a1 a2 a3
  if c == ``AvxOperation.psrl then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.psrl"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxShiftCount e2
    return .psrl a1 a2 a3
  if c == ``AvxOperation.punpckl then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.punpckl"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .punpckl a1 a2 a3
  if c == ``AvxOperation.punpckh then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.punpckh"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .punpckh a1 a2 a3
  if c == ``AvxOperation.pcmpeqb then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pcmpeqb"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .pcmpeqb a1 a2
  if c == ``AvxOperation.pmovmskb then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pmovmskb"
    let a1 ← uWidth e0
    let a2 ← uReg a1 e1
    let a3 ← uAvxReg w e2
    return .pmovmskb a1 a2 a3
  if c == ``AvxOperation.pshufd then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pshufd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uConstExpr e2
    return .pshufd a1 a2 a3
  if c == ``AvxOperation.palignr then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.palignr"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uConstExpr e2
    return .palignr a1 a2 a3
  if c == ``AvxOperation.pblendw then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.pblendw"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uConstExpr e2
    return .pblendw a1 a2 a3
  if c == ``AvxOperation.movIn then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movIn"
    let a1 ← uWidth e0
    let a2 ← uAvxReg w e1
    let a3 ← uRegOrMem a1 e2
    return .movIn a1 a2 a3
  if c == ``AvxOperation.movOut then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movOut"
    let a1 ← uWidth e0
    let a2 ← uRegOrMem a1 e1
    let a3 ← uAvxReg w e2
    return .movOut a1 a2 a3
  if c == ``AvxOperation.movq then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movq"
    let a1 ← uAvxReg w e0
    let a2 ← uAvxReg w e1
    return .movq a1 a2
  if c == ``AvxOperation.movScalar then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.movScalar"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxRegOrMem .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .movScalar a1 a2 a3
  if c == ``AvxOperation.adds then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.adds"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .adds a1 a2 a3
  if c == ``AvxOperation.subs then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.subs"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .subs a1 a2 a3
  if c == ``AvxOperation.muls then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.muls"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .muls a1 a2 a3
  if c == ``AvxOperation.divs then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.divs"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .divs a1 a2 a3
  if c == ``AvxOperation.sqrts then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.sqrts"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .sqrts a1 a2 a3
  if c == ``AvxOperation.mins then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.mins"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .mins a1 a2 a3
  if c == ``AvxOperation.maxs then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.maxs"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .maxs a1 a2 a3
  if c == ``AvxOperation.cvts2s then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.cvts2s"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .cvts2s a1 a2 a3
  if c == ``AvxOperation.ucomis then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.ucomis"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .ucomis a1 a2 a3
  if c == ``AvxOperation.comis then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.comis"
    let a1 ← uFloatWidth e0
    let a2 ← uAvxReg .W128 e1
    let a3 ← uAvxRegOrMem .W128 e2
    return .comis a1 a2 a3
  if c == ``AvxOperation.cvtsi2s then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.cvtsi2s"
    let a1 ← uFloatWidth e0
    let a2 ← uWidth e1
    let a3 ← uAvxReg .W128 e2
    let a4 ← uRegOrMem a2 e3
    return .cvtsi2s a1 a2 a3 a4
  if c == ``AvxOperation.cvtts2si then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.cvtts2si"
    let a1 ← uFloatWidth e0
    let a2 ← uWidth e1
    let a3 ← uReg a2 e2
    let a4 ← uAvxRegOrMem .W128 e3
    return .cvtts2si a1 a2 a3 a4
  if c == ``AvxOperation.vmovdqu then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovdqu"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .vmovdqu a1 a2
  if c == ``AvxOperation.vmovIn then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovIn"
    let a1 ← uWidth e0
    let a2 ← uAvxReg w e1
    let a3 ← uRegOrMem a1 e2
    return .vmovIn a1 a2 a3
  if c == ``AvxOperation.vmovOut then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovOut"
    let a1 ← uWidth e0
    let a2 ← uRegOrMem a1 e1
    let a3 ← uAvxReg w e2
    return .vmovOut a1 a2 a3
  if c == ``AvxOperation.vmovq then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovq"
    let a1 ← uAvxReg w e0
    let a2 ← uAvxReg w e1
    return .vmovq a1 a2
  if c == ``AvxOperation.vzeroupper then
    let #[ew] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vzeroupper"
    return .vzeroupper
  if c == ``AvxOperation.sha256rnds2 then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.sha256rnds2"
    let a1 ← uAvxRegOrMem .W128 e0
    let a2 ← uAvxRegOrMem .W128 e1
    return .sha256rnds2 a1 a2
  if c == ``AvxOperation.sha256msg1 then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.sha256msg1"
    let a1 ← uAvxRegOrMem .W128 e0
    let a2 ← uAvxRegOrMem .W128 e1
    return .sha256msg1 a1 a2
  if c == ``AvxOperation.sha256msg2 then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.sha256msg2"
    let a1 ← uAvxRegOrMem .W128 e0
    let a2 ← uAvxRegOrMem .W128 e1
    return .sha256msg2 a1 a2
  if c == ``AvxOperation.vmovdqu32 then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovdqu32"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .vmovdqu32 a1 a2
  if c == ``AvxOperation.vmovdqa32 then
    let #[ew, e0, e1] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vmovdqa32"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    return .vmovdqa32 a1 a2
  if c == ``AvxOperation.vpadd then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpadd"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uAvxRegOrMem w e3
    return .vpadd a1 a2 a3 a4
  if c == ``AvxOperation.vpror then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpror"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uConstExpr e3
    return .vpror a1 a2 a3 a4
  if c == ``AvxOperation.vpternlogd then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpternlogd"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uConstExpr e3
    return .vpternlogd a1 a2 a3 a4
  if c == ``AvxOperation.vpshufb then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpshufb"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .vpshufb a1 a2 a3
  if c == ``AvxOperation.vshufps then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vshufps"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uConstExpr e3
    return .vshufps a1 a2 a3 a4
  if c == ``AvxOperation.vpermi2 then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpermi2"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uAvxRegOrMem w e3
    return .vpermi2 a1 a2 a3 a4
  if c == ``AvxOperation.vinserti64x4 then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vinserti64x4"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem .W256 e2
    let a4 ← uConstExpr e3
    return .vinserti64x4 a1 a2 a3 a4
  if c == ``AvxOperation.vpsll then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpsll"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uAvxShiftCount e3
    return .vpsll a1 a2 a3 a4
  if c == ``AvxOperation.vpsrl then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpsrl"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uAvxShiftCount e3
    return .vpsrl a1 a2 a3 a4
  if c == ``AvxOperation.vpand then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpand"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .vpand a1 a2 a3
  if c == ``AvxOperation.vpandn then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpandn"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .vpandn a1 a2 a3
  if c == ``AvxOperation.vpor then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpor"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .vpor a1 a2 a3
  if c == ``AvxOperation.vpxor then
    let #[ew, e0, e1, e2] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpxor"
    let a1 ← uAvxRegOrMem w e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    return .vpxor a1 a2 a3
  if c == ``AvxOperation.vpunpckl then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpunpckl"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uAvxRegOrMem w e3
    return .vpunpckl a1 a2 a3 a4
  if c == ``AvxOperation.vpunpckh then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vpunpckh"
    let a1 ← uWidth e0
    let a2 ← uAvxRegOrMem w e1
    let a3 ← uAvxRegOrMem w e2
    let a4 ← uAvxRegOrMem w e3
    return .vpunpckh a1 a2 a3 a4
  if c == ``AvxOperation.vperm2i128 then
    let #[ew, e0, e1, e2, e3] := args | arity c args.size
    checkEq ew (rAvxWidth w) "AvxOperation.vperm2i128"
    let a1 ← uAvxRegOrMem .W256 e0
    let a2 ← uAvxRegOrMem .W256 e1
    let a3 ← uAvxRegOrMem .W256 e2
    let a4 ← uConstExpr e3
    return .vperm2i128 a1 a2 a3 a4
  throw s!"expected an `AvxOperation` constructor, found `{c}`"


/-! ## Instructions, directives and programs -/

def rInstr : Instr → Expr
  | .regular aw w op => mkApp3 (mkConst ``Instr.regular) (rWidth aw) (rWidth w) (rOperation op)
  | .avx aw w op => mkApp3 (mkConst ``Instr.avx) (rWidth aw) (rAvxWidth w) (rAvxOperation op)

def uInstr (e : Expr) : Except String Instr := do
  let (c, args) ← app e
  let #[ea, ew, eop] := args | arity c args.size
  if c == ``Instr.regular then
    let w ← uWidth ew
    return .regular (← uWidth ea) w (← uOperation w eop)
  if c == ``Instr.avx then
    let w ← uAvxWidth ew
    return .avx (← uWidth ea) w (← uAvxOperation w eop)
  throw s!"expected an `Instr` constructor, found `{c}`"

/-- The type arguments `Instr ConstExpr` of `Kraken.Directive`. -/
def directiveArgs : Array Expr := #[mkConst ``Instr, mkConst ``ConstExpr]

/-- The type `Kraken.Directive Instr ConstExpr`. -/
def directiveType : Expr := mkAppN (mkConst ``Kraken.Directive) directiveArgs

def rDirective : Directive → Expr
  | .instr i => mkAppN (mkConst ``Kraken.Directive.instr) (directiveArgs.push (rInstr i))
  | .label l => mkAppN (mkConst ``Kraken.Directive.label) (directiveArgs.push (rLabel l))
  | .byteArray b => mkAppN (mkConst ``Kraken.Directive.byteArray) (directiveArgs.push (rByteArray b))
  | .word n c => mkAppN (mkConst ``Kraken.Directive.word) (directiveArgs ++ #[rNat n, rConstExpr c])

def uDirective (e : Expr) : Except String Directive := do
  let (c, args) ← app e
  unless args.size ≥ 2 && args[0]! == mkConst ``Instr && args[1]! == mkConst ``ConstExpr do
    throw s!"`{c}` must be applied to the type arguments `Instr ConstExpr`"
  let args := args.extract 2
  if c == ``Kraken.Directive.instr then
    let #[x] := args | arity c (args.size + 2)
    return .instr (← uInstr x)
  if c == ``Kraken.Directive.label then
    let #[x] := args | arity c (args.size + 2)
    return .label (← uLabel x)
  if c == ``Kraken.Directive.byteArray then
    let #[x] := args | arity c (args.size + 2)
    return .byteArray (← uByteArray x)
  if c == ``Kraken.Directive.word then
    let #[n, x] := args | arity c (args.size + 2)
    return .word (← uNat n) (← uConstExpr x)
  throw s!"expected a `Kraken.Directive` constructor, found `{c}`"

end AsmExtern.Freeze

namespace AsmExtern

open Freeze

/-- The canonical literal for the program `p`: a `List.cons`/`List.nil` chain of reified
directives. -/
def reifyProgram (p : Program) : Expr :=
  p.reverse.foldl (fun acc d => mkApp3 (mkConst ``List.cons [Level.zero]) directiveType
      (rDirective d) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) directiveType)

/-- Decode a literal in the grammar of `reifyProgram`, failing on anything else. The error names
the index of the offending directive. -/
def unreifyProgram (e : Expr) : Except String Program := do
  let mut e := e
  let mut acc : Array Directive := #[]
  repeat
    let (c, us, args) ← appL e
    checkLevels c us
    if c == ``List.nil then
      let #[t] := args | arity c args.size
      checkEq t directiveType "List.nil"
      return acc.toList
    unless c == ``List.cons do throw s!"expected a `List` constructor, found `{c}`"
    let #[t, x, rest] := args | arity c args.size
    checkEq t directiveType "List.cons"
    match uDirective x with
    | .ok d => acc := acc.push d
    | .error msg => throw s!"directive {acc.size}: {msg}"
    e := rest
  throw "unreachable"

end AsmExtern
