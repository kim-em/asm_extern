/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import AsmExtern.Layout
import all Kraken.Separation
import all Kraken.Mem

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
* **Stack arguments** (`docs/stack.md`). An argument for which no register of its class is left
  is passed on the stack, in the eightbyte `rsp + 8 + 8i` for the `i`-th such argument, as in the
  psABI. `ImplementsFloat (stackArgs := k)` quantifies over the `k` words there (`StackArgs`),
  which are part of the precondition and, like the constants, must be unchanged on return.
* **Borrowed objects** (`docs/objects.md`). An `@&` object argument is a pointer. What the
  signature requires of the caller's memory is `SysVFnF.Pre`: for each object argument, the object
  in its readable footprint. It holds of the caller's frame `R` at entry (so the object is apart
  from the reservation, the return slot, the constants and the stack arguments), and since it does
  not separate, two object arguments may be the same object. The value of an object argument is
  read from the entry memory (`ArgRegs.mem`).
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

universe u

@[expose] public section

namespace AsmExtern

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

/-- The arguments at entry: the INTEGER and SSE registers not yet consumed, and the stack
argument words not yet consumed. An argument takes the next register of its class, or, when none
is left, the next stack word. -/
structure ArgRegs where
  gpr : List UInt64
  xmm : List (BitVec 128)
  stk : List UInt64 := []
  /-- The memory at entry, from which an object argument's value is read (`docs/objects.md`). -/
  mem : Mem 64 := ∅

/-- The low 128 bits of `xmm r`. -/
def xmmOf (t : MachineData) (r : RegMm) : BitVec 128 := (t.zmms.get512 r).setWidth 128

/-- The arguments of an entry state, in psABI order: the argument registers, and the stack
argument words `sa` (from `rsp + 8` up). -/
def entryArgs (t : MachineData) (sa : List UInt64 := []) : ArgRegs :=
  ⟨argRegs t, [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7].map (xmmOf t), sa, t.dmem⟩

/-- `Spec f args s`: given the argument registers `args`, the final state `s` holds `f` applied
to the values they denote. `Pre args m`: the caller's memory `m` holds what the arguments point
to (for each borrowed object argument, the object, `docs/objects.md`); for a signature without
object arguments it is `True`. -/
class SysVFnF (α : Sort u) where
  Spec : α → ArgRegs → MachineData → Prop
  Pre : ArgRegs → Mem 64 → Prop := fun _ _ => True

instance (priority := low) instSysVFnFRetInt {α : Type} [SysVScalar α] : SysVFnF α :=
  ⟨fun v _ s => Holds s.regs.rax v, fun _ _ => True⟩

instance (priority := low) instSysVFnFRetSSE {α : Type} [SysVSSE α] : SysVFnF α :=
  ⟨fun v _ s => HoldsOut (xmmOf s .mm0) v, fun _ _ => True⟩

/-- The stack word `w` holds an SSE argument denoting `x`: its low bits, as in a register. -/
def HoldsInW {α : Type} [SysVSSE α] (w : UInt64) (x : α) : Prop :=
  HoldsIn (w.toBitVec.setWidth 128) x

/-- An INTEGER argument: the next general-purpose argument register, or, when none is left, the
next stack word. -/
instance instSysVFnFArgInt {α : Type} {β : Sort u} [SysVScalar α] [SysVFnF β] : SysVFnF (α → β) :=
  ⟨fun f a s => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, Holds r x → SysVFnF.Spec (f x) { a with gpr := rs } s
    | [], w :: ws => ∀ x : α, Holds w x → SysVFnF.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.gpr, a.stk with
    | _ :: rs, _ => SysVFnF.Pre β { a with gpr := rs } m
    | [], _ :: ws => SysVFnF.Pre β { a with stk := ws } m
    | [], [] => True⟩

/-- An SSE argument: the next xmm argument register, or, when none is left, the next stack word
(its low 4 or 8 bytes). -/
instance instSysVFnFArgSSE {α : Type} {β : Sort u} [SysVSSE α] [SysVFnF β] : SysVFnF (α → β) :=
  ⟨fun f a s => match a.xmm, a.stk with
    | v :: vs, _ => ∀ x : α, HoldsIn v x → SysVFnF.Spec (f x) { a with xmm := vs } s
    | [], w :: ws => ∀ x : α, HoldsInW w x → SysVFnF.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.xmm, a.stk with
    | _ :: vs, _ => SysVFnF.Pre β { a with xmm := vs } m
    | [], _ :: ws => SysVFnF.Pre β { a with stk := ws } m
    | [], [] => True⟩

/-- An INTEGER argument on which the rest of the type depends (through a later `Prop` argument,
say): as `instSysVFnFArgInt`. -/
instance (priority := low) instSysVFnFArgIntPi {α : Type} {β : α → Sort u} [SysVScalar α]
    [∀ x, SysVFnF (β x)] : SysVFnF ((x : α) → β x) :=
  ⟨fun f a s => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, Holds r x → SysVFnF.Spec (f x) { a with gpr := rs } s
    | [], w :: ws => ∀ x : α, Holds w x → SysVFnF.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, Holds r x → SysVFnF.Pre (β x) { a with gpr := rs } m
    | [], w :: ws => ∀ x : α, Holds w x → SysVFnF.Pre (β x) { a with stk := ws } m
    | [], [] => True⟩

/-- An SSE argument on which the rest of the type depends: as `instSysVFnFArgSSE`. -/
instance (priority := low) instSysVFnFArgSSEPi {α : Type} {β : α → Sort u} [SysVSSE α]
    [∀ x, SysVFnF (β x)] : SysVFnF ((x : α) → β x) :=
  ⟨fun f a s => match a.xmm, a.stk with
    | v :: vs, _ => ∀ x : α, HoldsIn v x → SysVFnF.Spec (f x) { a with xmm := vs } s
    | [], w :: ws => ∀ x : α, HoldsInW w x → SysVFnF.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.xmm, a.stk with
    | v :: vs, _ => ∀ x : α, HoldsIn v x → SysVFnF.Pre (β x) { a with xmm := vs } m
    | [], w :: ws => ∀ x : α, HoldsInW w x → SysVFnF.Pre (β x) { a with stk := ws } m
    | [], [] => True⟩

/-- A `Prop` argument is erased and consumes no register, as for `instSysVFnProp`. -/
instance instSysVFnFProp {P : Prop} {β : P → Sort u} [∀ h, SysVFnF (β h)] :
    SysVFnF ((h : P) → β h) :=
  ⟨fun f a s => ∀ h : P, SysVFnF.Spec (f h) a s, fun a m => ∀ h : P, SysVFnF.Pre (β h) a m⟩

/-- A type argument is erased and consumes no register, as for `instSysVFnType`. -/
instance instSysVFnFType {β : Type → Sort u} [∀ α, SysVFnF (β α)] :
    SysVFnF ((α : Type) → β α) :=
  ⟨fun f a s => ∀ α : Type, SysVFnF.Spec (f α) a s, fun a m => ∀ α : Type, SysVFnF.Pre (β α) a m⟩

/-- The bytes of the program's data directives, in order. (`a.data.toList` is `a.toList`,
`FloatStep.dataBytes_eq_toList`; it is used here because `ByteArray.toList` is defined by
well-founded recursion, which neither `decide` nor `whnf` unfolds.) -/
def dataBytes (p : Program) : List UInt8 :=
  p.flatMap fun
    | .byteArray a => a.data.toList
    | _ => []

/-- The index of the first data directive (`p.length` if there is none). -/
def dataIdx (p : Program) : Nat := p.findIdx Directive.isData

/-- The routine's read-only data at its laid-out address: the data bytes, starting where the first
data directive is placed. (The profile puts all data after the last instruction, so it is one
contiguous block; with no data it is the empty memory.) -/
def Consts (p : Program) [WellFormedLayout p] : Mem 64 → Prop :=
  fun m => m = (dataBytes p).At (p.toExecutable.addrOf (dataIdx p)).toBitVec

/-- The bytes of the stack argument words `sa`: each word in 8 bytes, little-endian. -/
def stackBytes (sa : List UInt64) : List UInt8 :=
  sa.flatMap fun w => Int.toBytes 8 w.toBitVec.toInt

/-- The stack arguments: the words `sa` in the eightbytes `[rsp + 8, rsp + 8 + 8 * sa.length)`,
directly above the return-address slot at `rsp`. -/
def StackArgs (sa : List UInt64) (rsp : BitVec 64) : Mem 64 → Prop :=
  Eq ((stackBytes sa).At (rsp + 8))

/-- The largest number of stack argument words the statement admits (`docs/stack.md`). -/
def maxStackArgs : Nat := 16

/-- The caller's frame `R`, which also holds what the arguments require (`SysVFnF.Pre`): the
same memory satisfies both, so the requirement does not separate from the frame. -/
def WithPre (R P : Mem 64 → Prop) : Mem 64 → Prop := fun m => R m ∧ P m

/-- The float-profile statement with an unbounded budget `d` and `k` stack argument words; the
attribute accepts only `ImplementsFloat`, which bounds both. -/
def ImplementsFloatWith {α : Sort u} [SysVFnF α] (d k : Nat) (prog : Program)
    (entry : Kraken.Label) (f : α) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64), sa.length = k →
      CallSpec prog entry ra
        (fun t => SysV.Call d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
          WithPre R (SysVFnF.Pre α (entryArgs t sa)))) ra t)
        (fun t s => SysV.Ret d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFnF.Spec f (entryArgs t sa) s) h

/-- The procedure at `entry` in `prog` implements `f` (whose arguments and result may be
`Float32` or `Float`) under System V, using at most `stack ≤ 128` bytes below the return-address
slot, with `stackArgs` argument words on the stack above it (the arguments for which no register
of their class is left, `docs/stack.md`). Like `Implements`, it constrains the final state only;
that every step before the return accesses only what the profile allows is
`CertifiedFloat.firstReturn`, for an admitted program. -/
def ImplementsFloat {α : Sort u} [SysVFnF α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) (stackArgs : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ stackArgs ≤ maxStackArgs ∧ ImplementsFloatWith stack stackArgs prog entry f

@[simp] theorem stackBytes_nil : stackBytes [] = [] := rfl

@[simp] theorem stackBytes_cons (w : UInt64) (sa : List UInt64) :
    stackBytes (w :: sa) = Int.toBytes 8 w.toBitVec.toInt ++ stackBytes sa := rfl

@[simp] theorem stackBytes_length (sa : List UInt64) : (stackBytes sa).length = 8 * sa.length := by
  induction sa with
  | nil => rfl
  | cons w sa ih => simp [Int.toBytes_length, ih]; omega

/-- No stack arguments: the empty memory. -/
theorem eq_nil_At (a : BitVec 64) : Eq (([] : List UInt8).At a) = Std.ExtHashMap.emp := by
  funext m
  simp only [List.At, Std.ExtHashMap.emp, List.mapIdx_nil, Std.ExtHashMap.ofList_nil]
  exact propext ⟨fun h => h.symm, fun h => h.symm⟩

theorem stackArgs_nil (rsp : BitVec 64) : StackArgs [] rsp = Std.ExtHashMap.emp := by
  rw [StackArgs, stackBytes_nil, eq_nil_At]

/-- `ImplementsFloat`, in full: the specification for every frame `R` that also holds what the
arguments require (`SysVFnF.Pre`, the borrowed objects, `docs/objects.md`), and every list `sa`
of `k` words at `[rsp + 8, rsp + 8 + 8k)`. -/
theorem ImplementsFloat.introPre {α : Sort u} [SysVFnF α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64),
      sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
          WithPre R (SysVFnF.Pre α (entryArgs t sa)))) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFnF.Spec f (entryArgs t sa) s) h) :
    ImplementsFloat prog entry f stack stackArgs :=
  ⟨hd, hk, h, spec⟩

/-- The return condition is monotone in the frame. -/
theorem SysV.Ret.frame_mono {d : Nat} {F G : Mem 64 → Prop} (hFG : ∀ m, F m → G m) {ra : Int64}
    {t s : MachineData} (h : SysV.Ret d F ra t s) : SysV.Ret d G ra t s :=
  ⟨h.1, h.2.1, h.2.2.1, Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ => Std.ExtHashMap.sep_mono (fun _ h => h) hFG) h.2.2.2⟩

/-- `ImplementsFloat`, for `k` stack argument words: the specification for every list `sa` of `k`
words at `[rsp + 8, rsp + 8 + 8k)`, and every frame `R`. This form does not use what the
arguments require of memory, so it is the form for a signature without object arguments; it
implies the full one (`introPre`) by taking for `R` the frame together with that requirement. -/
theorem ImplementsFloat.introArgs {α : Sort u} [SysVFnF α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64),
      sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFnF.Spec f (entryArgs t sa) s) h) :
    ImplementsFloat prog entry f stack stackArgs :=
  ImplementsFloat.introPre hd hk h fun R ra sa hsa t ht =>
    eventually_weaken _ _ _ _ (fun _ hst => ⟨hst.1, SysV.Ret.frame_mono (fun _ =>
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ => Std.ExtHashMap.sep_mono (fun _ h => h)
        fun _ (h : WithPre R _ _) => h.1)) hst.2.1, hst.2.2⟩)
      (spec (WithPre R (SysVFnF.Pre α (entryArgs t sa))) ra sa hsa t ht)

/-- `ImplementsFloat`, for a routine without stack arguments: the frame is `Consts prog ⋆ R`. -/
theorem ImplementsFloat.intro {α : Sort u} [SysVFnF α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ R) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ R) ra t s ∧ SysVFnF.Spec f (entryArgs t) s) h) :
    ImplementsFloat prog entry f stack 0 :=
  ImplementsFloat.introArgs hd (Nat.zero_le _) h fun R ra sa hsa => by
    obtain rfl := List.eq_nil_of_length_eq_zero hsa
    simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
    exact spec R ra

end AsmExtern
