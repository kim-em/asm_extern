/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Spec
public import AsmExternal.Layout

/-!
# The float statement: `ImplementsFloat`

`ImplementsFloat prog entry f` is the statement of the float profile `float-v1`
(`docs/floats.md`). It differs from the integer profile's `Implements` in three ways:

* **Arguments and result in xmm registers.** `Float32` is passed in the low 32 bits of an xmm
  register (C `float`), `Float` in the low 64 bits (C `double`), and nothing is assumed about the
  other bits. The INTEGER arguments
  (`rdi, rsi, rdx, rcx, r8, r9`) and the SSE arguments (`xmm0`–`xmm7`) are counted independently,
  as in the psABI. A `Float32` or `Float` result is in the low bits of `xmm0`, an integer one in `rax`.
* **NaNs.** Every bit pattern denotes a Lean value (`SysVSSE.decode`; for `Float32`, every NaN
  encoding denotes Lean's one NaN), so an argument may be any NaN. A result must be exactly the
  encoding of the value (`SysVSSE.encode`: `toBits`, so a NaN result is exactly `0x7fc00000`
  for `Float32` and `0x7ff8000000000000` for `Float`).
* **Constants.** The program may end with read-only data (`byteArray` directives after its last
  instruction). Its bytes, at their laid-out addresses, are part of the precondition
  (`Consts prog`), framed like the caller's memory: they must be unchanged on return.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

@[expose] public section

namespace AsmExternal

/-- A Lean type passed in the low `width` bits of an xmm register. `decode` gives the value every
pattern denotes (it is total, so an argument premise is never empty); `encode` gives the one
pattern a result must have. -/
class SysVSSE (α : Type) where
  width : Nat
  decode : BitVec width → α
  encode : α → BitVec width

/-- Lean passes `Float32` as C `float`: any NaN encoding denotes `Float32`'s NaN, and a result
must be `toBits`, so a NaN result is exactly `0x7fc00000`. -/
instance instSysVSSEFloat32 : SysVSSE Float32 :=
  ⟨32, fun b => Float32.ofBits (UInt32.ofBitVec b), fun x => x.toBits.toBitVec⟩

/-- Lean passes `Float` as C `double`, in the low 64 bits: any NaN encoding denotes `Float`'s
NaN, and a result must be `toBits`, so a NaN result is exactly `0x7ff8000000000000`. -/
instance instSysVSSEFloat : SysVSSE Float :=
  ⟨64, fun b => Float.ofBits (UInt64.ofBitVec b), fun x => x.toBits.toBitVec⟩

/-- The xmm register `v` (its low 128 bits) holds an argument denoting `x`. -/
def HoldsIn {α : Type} [SysVSSE α] (v : BitVec 128) (x : α) : Prop :=
  SysVSSE.decode (v.setWidth (SysVSSE.width α)) = x

/-- The xmm register `v` holds exactly the encoding of the result `x`. -/
def HoldsOut {α : Type} [SysVSSE α] (v : BitVec 128) (x : α) : Prop :=
  v.setWidth (SysVSSE.width α) = SysVSSE.encode x

/-- The argument registers at entry: the INTEGER and SSE registers not yet consumed. -/
structure ArgRegs where
  gpr : List UInt64
  xmm : List (BitVec 128)

/-- The low 128 bits of `xmm r`. -/
def xmmOf (t : MachineData) (r : RegMm) : BitVec 128 := (t.zmms.get512 r).setWidth 128

/-- The argument registers of an entry state, in psABI order. -/
def entryArgs (t : MachineData) : ArgRegs :=
  ⟨argRegs t, [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7].map (xmmOf t)⟩

/-- `Spec f args s`: given the argument registers `args`, the final state `s` holds `f` applied
to the values they denote. -/
class SysVFnF (α : Type) where
  Spec : α → ArgRegs → MachineData → Prop

instance (priority := low) instSysVFnFRetInt {α : Type} [SysVScalar α] : SysVFnF α :=
  ⟨fun v _ s => Holds s.regs.rax v⟩

instance (priority := low) instSysVFnFRetSSE {α : Type} [SysVSSE α] : SysVFnF α :=
  ⟨fun v _ s => HoldsOut (xmmOf s .mm0) v⟩

instance instSysVFnFArgInt {α β : Type} [SysVScalar α] [SysVFnF β] : SysVFnF (α → β) :=
  ⟨fun f a s => match a.gpr with
    | [] => False
    | r :: rs => ∀ x : α, Holds r x → SysVFnF.Spec (f x) { a with gpr := rs } s⟩

instance instSysVFnFArgSSE {α β : Type} [SysVSSE α] [SysVFnF β] : SysVFnF (α → β) :=
  ⟨fun f a s => match a.xmm with
    | [] => False
    | v :: vs => ∀ x : α, HoldsIn v x → SysVFnF.Spec (f x) { a with xmm := vs } s⟩

/-- An INTEGER argument on which the rest of the type depends (through a later `Prop` argument,
say): as `instSysVFnFArgInt`. -/
instance (priority := low) instSysVFnFArgIntPi {α : Type} {β : α → Type} [SysVScalar α]
    [∀ x, SysVFnF (β x)] : SysVFnF ((x : α) → β x) :=
  ⟨fun f a s => match a.gpr with
    | [] => False
    | r :: rs => ∀ x : α, Holds r x → SysVFnF.Spec (f x) { a with gpr := rs } s⟩

/-- An SSE argument on which the rest of the type depends: as `instSysVFnFArgSSE`. -/
instance (priority := low) instSysVFnFArgSSEPi {α : Type} {β : α → Type} [SysVSSE α]
    [∀ x, SysVFnF (β x)] : SysVFnF ((x : α) → β x) :=
  ⟨fun f a s => match a.xmm with
    | [] => False
    | v :: vs => ∀ x : α, HoldsIn v x → SysVFnF.Spec (f x) { a with xmm := vs } s⟩

/-- A `Prop` argument is erased and consumes no register, as for `instSysVFnProp`. -/
instance instSysVFnFProp {P : Prop} {β : P → Type} [∀ h, SysVFnF (β h)] :
    SysVFnF ((h : P) → β h) :=
  ⟨fun f a s => ∀ h : P, SysVFnF.Spec (f h) a s⟩

/-- The bytes of the program's data directives, in order. -/
def dataBytes (p : Program) : List UInt8 :=
  p.flatMap fun
    | .byteArray a => a.toList
    | _ => []

/-- The index of the first data directive (`p.length` if there is none). -/
def dataIdx (p : Program) : Nat := p.findIdx Directive.isData

/-- The routine's read-only data at its laid-out address: the data bytes, starting where the first
data directive is placed. (The profile puts all data after the last instruction, so it is one
contiguous block; with no data it is the empty memory.) -/
def Consts (p : Program) [WellFormedLayout p] : Mem 64 → Prop :=
  fun m => m = (dataBytes p).At (p.toExecutable.addrOf (dataIdx p)).toBitVec

/-- The float-profile statement with an unbounded budget `d`; the attribute accepts only
`ImplementsFloat`, which bounds it. -/
def ImplementsFloatWith {α : Type} [SysVFnF α] (d : Nat) (prog : Program) (entry : Kraken.Label)
    (f : α) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call d (Consts prog ⋆ R) ra t)
        (fun t s => SysV.Ret d (Consts prog ⋆ R) ra t s ∧ SysVFnF.Spec f (entryArgs t) s) h

/-- The procedure at `entry` in `prog` implements `f` (whose arguments and result may be
`Float32` or `Float`) under System V, using at most `stack ≤ 128` bytes below the return-address
slot. Like `Implements`, it constrains the final state only; that every step before the return
reads only the routine's own constants (and the return slot) is `CertifiedFloat.firstReturn`, for
an admitted program. -/
def ImplementsFloat {α : Type} [SysVFnF α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ ImplementsFloatWith stack prog entry f

theorem ImplementsFloat.intro {α : Type} [SysVFnF α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra (fun t => SysV.Call stack (Consts prog ⋆ R) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ R) ra t s ∧
          SysVFnF.Spec f (entryArgs t) s) h) :
    ImplementsFloat prog entry f stack :=
  ⟨hd, h, spec⟩

end AsmExternal
