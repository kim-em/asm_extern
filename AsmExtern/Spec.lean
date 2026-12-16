/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
import all Kraken.Separation
import all Kraken.Mem

/-!
# What it means for a Kraken program to implement a Lean function

`Implements prog entry f` states that the procedure at label `entry` of the x64 program `prog`,
called under the System V AMD64 convention, computes the Lean function `f` (with the types Lean's
C backend uses for `@[extern]` functions). `Implements (stack := d) prog entry f` does the same
for a procedure that uses `d` bytes of stack below the return-address slot, and
`(stackArgs := k)` gives the number of argument words passed on the stack. Both are part of the
statement: the budget is at most `maxStack = 4096` (the smallest guard below a thread's stack),
and `k` at most `maxStackArgs = 16`.

The statement quantifies over every layout of `prog` in which the constants are aligned as the
program's instructions need (`ConstsAligned`; so it holds wherever the assembler and linker place
the code), every return address, and every frame `R` of memory the caller owns. Since
`R` is arbitrary, the procedure may touch only its return slot, its stack reservation, its own
read-only data and stack arguments, and the objects its arguments point to: it is a function of
its arguments. `AsmExtern.NonVacuity` shows that the precondition is satisfiable, so, for a program
with a well-formed layout, a proof of `Implements` is about at least one execution
(`Implements.exists_run`). A program with no well-formed layout, such as one that defines a label
twice, still satisfies `Implements` vacuously; the attribute rejects such programs, since its
certificate (`AsmExtern.Certified`) includes a layout check of the frozen program.

* **Integer arguments and results** (`SysVScalar`). `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool`
  and `USize`, the signed integers, `Char`, enumerations and single-field structures are passed
  in the low bits of a general-purpose register. Arguments narrower
  than 64 bits only determine the low bits of their register, and an integer result only needs to
  be in the low bits of `rax`, as in the psABI. The `@[asm_extern]` attribute accepts `USize` only
  where `System.Platform.numBits = 64`, and a spec may be stated under that premise; the
  certificate of a `USize` or `ISize` signature always is.
* **Floating-point arguments and results** (`SysVSSE`). `Float32` is passed in
  the low 32 bits of an xmm register (C `float`), `Float` in the low 64 bits (C `double`), and
  nothing is assumed about the other bits. The INTEGER arguments (`rdi, rsi, rdx, rcx, r8, r9`)
  and the SSE arguments (`xmm0`–`xmm7`) are counted independently, as in the psABI. A `Float32`
  or `Float` result is in the low bits of `xmm0`. Every bit pattern denotes a Lean value
  (`SysVSSE.decode`; for `Float32`, every NaN encoding denotes Lean's one NaN), so an argument may
  be any NaN. A result must be exactly the encoding of the value (`SysVSSE.encode`: `toBits`, so a
  NaN result is exactly `0x7fc00000` for `Float32` and `0x7ff8000000000000` for `Float`).
* **Constants.** The program may end with read-only data (`byteArray` directives after its last
  instruction). Its bytes, at their laid-out addresses, are part of the precondition
  (`Consts prog`), framed like the caller's memory: they must be unchanged on return. For a
  program without data, `Consts prog` is the empty memory (`consts_eq_emp`). The data block starts
  at a multiple of `constAlign prog`: 16 if an instruction needs a 16-byte aligned memory operand
  (`movaps`, `movapd`, `movdqa` or `pcmpeqb` from memory), and 1 otherwise (`ConstsAligned`).
* **Stack arguments**. An argument for which no register of its class is left
  is passed on the stack, in the eightbyte `rsp + 8 + 8i` for the `i`-th such argument, as in the
  psABI. `Implements (stackArgs := k)` quantifies over the `k` words there (`StackArgs`), which
  are part of the precondition and, like the constants, must be unchanged on return.
* **Borrowed objects**. An `@&` object argument is a pointer. What the
  signature requires of the caller's memory is `SysVFn.Pre`: for each object argument, the object
  in its readable footprint. It holds of the caller's frame `R` at entry (so the object is apart
  from the reservation, the return slot, the constants and the stack arguments), and since it does
  not separate, two object arguments may be the same object. The value of an object argument is
  read from the entry memory (`ArgRegs.mem`). For a signature without object arguments, `Pre` is
  `True`.

For a routine with integer arguments and result only, no data and no stack arguments, the
statement reduces to the simple form that `Implements.intro` takes: the frame is `R`, and the
spec is about the argument registers and `rax` (`spec_arg`, `spec_ret`).

Trusted: Kraken's x64 semantics, and that a real call meets `SysV.Call`, including that the
`d ≤ 4096` bytes below `rsp` are the thread's stack, usable by the callee, or reach into the guard
below it, where an access stops the process.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

universe u

@[expose] public section

namespace AsmExtern

/-- A Lean scalar type passed in the low `width` bits of a general-purpose register. -/
class SysVScalar (α : Type) where
  width : Nat
  encode : α → BitVec width

instance instSysVScalarUInt8 : SysVScalar UInt8 := ⟨8, UInt8.toBitVec⟩
instance instSysVScalarUInt16 : SysVScalar UInt16 := ⟨16, UInt16.toBitVec⟩
instance instSysVScalarUInt32 : SysVScalar UInt32 := ⟨32, UInt32.toBitVec⟩
instance instSysVScalarUInt64 : SysVScalar UInt64 := ⟨64, UInt64.toBitVec⟩
/-- Lean passes `Bool` as `uint8_t`. -/
instance instSysVScalarBool : SysVScalar Bool := ⟨8, fun b => b.toUInt8.toBitVec⟩
/-- `USize` is encoded through its zero extension to 64 bits, since `USize.toBitVec` has width
`System.Platform.numBits`, which the kernel cannot reduce. -/
instance instSysVScalarUSize : SysVScalar USize := ⟨64, fun u => u.toUInt64.toBitVec⟩

/-! ### Signed integers and `Char`

Lean passes each of these as its single field: `Int8`–`Int64` as their
two's-complement bits, `ISize` as a `size_t`, and `Char` as its scalar value, a `uint32_t`. -/

instance instSysVScalarInt8 : SysVScalar Int8 := ⟨8, Int8.toBitVec⟩
instance instSysVScalarInt16 : SysVScalar Int16 := ⟨16, Int16.toBitVec⟩
instance instSysVScalarInt32 : SysVScalar Int32 := ⟨32, Int32.toBitVec⟩
instance instSysVScalarInt64 : SysVScalar Int64 := ⟨64, Int64.toBitVec⟩
/-- `ISize` is encoded through its sign extension to 64 bits, as `USize` is through its zero
extension; at 64 bits both are the identity on the bits. -/
instance instSysVScalarISize : SysVScalar ISize := ⟨64, fun i => i.toInt64.toBitVec⟩
/-- Lean passes `Char` as `uint32_t`, its scalar value. -/
instance instSysVScalarChar : SysVScalar Char := ⟨32, fun c => c.val.toBitVec⟩

/-! ### Enumerations and single-field structures -/

/-- The encoding of an enumeration (an inductive type whose constructors have no relevant
fields): Lean passes it as the index of its constructor, in a `uint8_t`, `uint16_t` or `uint32_t`
(`w = 8`, `16` or `32`). The canonical instance uses `idx := α.ctorIdx`. An enumeration needs an
instance written out, for example `instance : SysVScalar E := .enum E 8 E.ctorIdx`. -/
abbrev SysVScalar.enum (α : Type) (w : Nat) (idx : α → Nat) : SysVScalar α :=
  ⟨w, fun e => BitVec.ofNat w (idx e)⟩

instance instSysVScalarOrdering : SysVScalar Ordering := .enum Ordering 8 Ordering.ctorIdx

/-- The encoding of a structure with exactly one relevant field (the others are proofs or
types): Lean passes it as that field. The canonical instance uses `proj` the field's projection.
A structure needs an instance written out, for example `instance : SysVScalar W := .ofField W.x`;
`Subtype` has one. -/
abbrev SysVScalar.ofField {σ τ : Type} [SysVScalar τ] (proj : σ → τ) : SysVScalar σ :=
  ⟨SysVScalar.width τ, fun s => SysVScalar.encode (proj s)⟩

instance instSysVScalarSubtype {τ : Type} {p : τ → Prop} [SysVScalar τ] :
    SysVScalar (Subtype p) :=
  .ofField Subtype.val

/-- The register `r` holds `v` in its low bits. -/
def Holds {α : Type} [SysVScalar α] (r : UInt64) (v : α) : Prop :=
  r.toBitVec.setWidth (SysVScalar.width α) = SysVScalar.encode v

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
  /-- The memory at entry, from which an object argument's value is read. -/
  mem : Mem 64 := ∅

/-- The integer argument registers, in order. -/
def argRegs (t : MachineData) : List UInt64 :=
  [t.regs.rdi, t.regs.rsi, t.regs.rdx, t.regs.rcx, t.regs.r8, t.regs.r9]

/-- The low 128 bits of `xmm r`. -/
def xmmOf (t : MachineData) (r : RegMm) : BitVec 128 := (t.zmms.get512 r).setWidth 128

/-- The arguments of an entry state, in psABI order: the argument registers, and the stack
argument words `sa` (from `rsp + 8` up). It is a `simp` lemma, so that `simp` reads an argument's
register through `spec_arg`. -/
@[simp] def entryArgs (t : MachineData) (sa : List UInt64 := []) : ArgRegs :=
  ⟨argRegs t, [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7].map (xmmOf t), sa, t.dmem⟩

/-- `Spec f args s`: given the argument registers `args`, the final state `s` holds `f` applied
to the values they denote. `Pre args m`: the caller's memory `m` holds what the arguments point
to (for each borrowed object argument, the object); for a signature without
object arguments it is `True`. -/
class SysVFn (α : Sort u) where
  Spec : α → ArgRegs → MachineData → Prop
  Pre : ArgRegs → Mem 64 → Prop := fun _ _ => True

instance (priority := low) instSysVFnRetInt {α : Type} [SysVScalar α] : SysVFn α :=
  ⟨fun v _ s => Holds s.regs.rax v, fun _ _ => True⟩

instance (priority := low) instSysVFnRetSSE {α : Type} [SysVSSE α] : SysVFn α :=
  ⟨fun v _ s => HoldsOut (xmmOf s .mm0) v, fun _ _ => True⟩

/-- The stack word `w` holds an SSE argument denoting `x`: its low bits, as in a register. -/
def HoldsInW {α : Type} [SysVSSE α] (w : UInt64) (x : α) : Prop :=
  HoldsIn (w.toBitVec.setWidth 128) x

/-- An INTEGER argument: the next general-purpose argument register, or, when none is left, the
next stack word. -/
instance instSysVFnArgInt {α : Type} {β : Sort u} [SysVScalar α] [SysVFn β] : SysVFn (α → β) :=
  ⟨fun f a s => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, Holds r x → SysVFn.Spec (f x) { a with gpr := rs } s
    | [], w :: ws => ∀ x : α, Holds w x → SysVFn.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.gpr, a.stk with
    | _ :: rs, _ => SysVFn.Pre β { a with gpr := rs } m
    | [], _ :: ws => SysVFn.Pre β { a with stk := ws } m
    | [], [] => True⟩

/-- An SSE argument: the next xmm argument register, or, when none is left, the next stack word
(its low 4 or 8 bytes). -/
instance instSysVFnArgSSE {α : Type} {β : Sort u} [SysVSSE α] [SysVFn β] : SysVFn (α → β) :=
  ⟨fun f a s => match a.xmm, a.stk with
    | v :: vs, _ => ∀ x : α, HoldsIn v x → SysVFn.Spec (f x) { a with xmm := vs } s
    | [], w :: ws => ∀ x : α, HoldsInW w x → SysVFn.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.xmm, a.stk with
    | _ :: vs, _ => SysVFn.Pre β { a with xmm := vs } m
    | [], _ :: ws => SysVFn.Pre β { a with stk := ws } m
    | [], [] => True⟩

/-- An INTEGER argument on which the rest of the type depends (through a later `Prop` argument,
say): as `instSysVFnArgInt`. -/
instance (priority := low) instSysVFnArgIntPi {α : Type} {β : α → Sort u} [SysVScalar α]
    [∀ x, SysVFn (β x)] : SysVFn ((x : α) → β x) :=
  ⟨fun f a s => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, Holds r x → SysVFn.Spec (f x) { a with gpr := rs } s
    | [], w :: ws => ∀ x : α, Holds w x → SysVFn.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, Holds r x → SysVFn.Pre (β x) { a with gpr := rs } m
    | [], w :: ws => ∀ x : α, Holds w x → SysVFn.Pre (β x) { a with stk := ws } m
    | [], [] => True⟩

/-- An SSE argument on which the rest of the type depends: as `instSysVFnArgSSE`. -/
instance (priority := low) instSysVFnArgSSEPi {α : Type} {β : α → Sort u} [SysVSSE α]
    [∀ x, SysVFn (β x)] : SysVFn ((x : α) → β x) :=
  ⟨fun f a s => match a.xmm, a.stk with
    | v :: vs, _ => ∀ x : α, HoldsIn v x → SysVFn.Spec (f x) { a with xmm := vs } s
    | [], w :: ws => ∀ x : α, HoldsInW w x → SysVFn.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.xmm, a.stk with
    | v :: vs, _ => ∀ x : α, HoldsIn v x → SysVFn.Pre (β x) { a with xmm := vs } m
    | [], w :: ws => ∀ x : α, HoldsInW w x → SysVFn.Pre (β x) { a with stk := ws } m
    | [], [] => True⟩

/-- A `Prop` argument is erased and consumes no register, as for `instSysVFnProp`. -/
instance instSysVFnProp {P : Prop} {β : P → Sort u} [∀ h, SysVFn (β h)] :
    SysVFn ((h : P) → β h) :=
  ⟨fun f a s => ∀ h : P, SysVFn.Spec (f h) a s, fun a m => ∀ h : P, SysVFn.Pre (β h) a m⟩

/-- A type argument is erased and consumes no register, as for `instSysVFnType`. -/
instance instSysVFnType {β : Type → Sort u} [∀ α, SysVFn (β α)] :
    SysVFn ((α : Type) → β α) :=
  ⟨fun f a s => ∀ α : Type, SysVFn.Spec (f α) a s, fun a m => ∀ α : Type, SysVFn.Pre (β α) a m⟩

/-- The bytes of the program's data directives, in order. (`a.data.toList` is `a.toList`,
`FloatStep.dataBytes_eq_toList`; it is used here because `ByteArray.toList` is defined by
well-founded recursion, which neither `decide` nor `whnf` unfolds.) -/
def dataBytes (p : Program) : List UInt8 :=
  p.flatMap fun
    | .byteArray a => a.data.toList
    | _ => []

/-- Directives that occupy bytes without being instructions. -/
def Directive.isData : Directive → Bool
  | .byteArray _ | .word _ _ => true
  | _ => false

/-- The index of the first data directive (`p.length` if there is none). -/
def dataIdx (p : Program) : Nat := p.findIdx Directive.isData

/-- The routine's read-only data at its laid-out address: the data bytes, starting where the first
data directive is placed. (The profile puts all data after the last instruction, so it is one
contiguous block; with no data it is the empty memory.) -/
def Consts (p : Program) [WellFormedLayout p] : Mem 64 → Prop :=
  fun m => m = (dataBytes p).At (p.toExecutable.addrOf (dataIdx p)).toBitVec

/-- The alignment that an instruction needs of the address of its memory operand: 16 for the
memory forms of `movaps`, `movapd`, `movdqa` and `pcmpeqb`, which fault on any other address,
and 1 for every other instruction. -/
def instrAlign : Instr → Nat
  | .avx _ .W128 (.movaps _ (.mem _)) | .avx _ .W128 (.movapd _ (.mem _))
  | .avx _ .W128 (.movdqa _ (.mem _)) | .avx _ .W128 (.pcmpeqb _ (.mem _)) => 16
  | _ => 1

/-- The alignment of the constants: the largest alignment that an instruction of `p` needs
(`instrAlign`), and 1 if none needs any. It is a power of two that divides 16
(`constAlign_dvd`). -/
def constAlign (p : Program) : Nat :=
  p.foldr (fun d a => match d with | .instr i => max (instrAlign i) a | _ => a) 1

/-- In the layout, the constants start at a multiple of `constAlign p`. For a program with
`constAlign p = 1` this holds in every layout. -/
def ConstsAligned (p : Program) [Kraken.Layout p] : Prop :=
  (p.toExecutable.addrOf (dataIdx p)).toBitVec.toNat % constAlign p = 0

/-- The bytes of the stack argument words `sa`: each word in 8 bytes, little-endian. -/
def stackBytes (sa : List UInt64) : List UInt8 :=
  sa.flatMap fun w => Int.toBytes 8 w.toBitVec.toInt

/-- The stack arguments: the words `sa` in the eightbytes `[rsp + 8, rsp + 8 + 8 * sa.length)`,
directly above the return-address slot at `rsp`. -/
def StackArgs (sa : List UInt64) (rsp : BitVec 64) : Mem 64 → Prop :=
  Eq ((stackBytes sa).At (rsp + 8))

/-- The largest stack budget: one 4096-byte page, the smallest guard below a thread's stack. -/
def maxStack : Nat := 4096

/-- The largest number of stack argument words the statement admits. -/
def maxStackArgs : Nat := 16

/-- The caller's frame `R`, which also holds what the arguments require (`SysVFn.Pre`): the
same memory satisfies both, so the requirement does not separate from the frame. -/
def WithPre (R P : Mem 64 → Prop) : Mem 64 → Prop := fun m => R m ∧ P m

/-- The procedure at `entry` in `prog`, called under System V with exactly `d` bytes of
reservation below the return-address slot and `k` argument words on the stack above it, computes
`f`, in every layout in which the constants are aligned (`ConstsAligned`).

This is the core statement, with no bound on `d` or `k`. For a `d` close to `2^64` the reservation
overlaps the return slot, so the precondition is unsatisfiable and the statement is vacuous. The
attribute therefore only accepts `Implements`, which bounds both. -/
def ImplementsWith {α : Sort u} [SysVFn α] (d k : Nat) (prog : Program)
    (entry : Kraken.Label) (f : α) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog], ConstsAligned prog →
    ∀ (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64), sa.length = k →
      CallSpec prog entry ra
        (fun t => SysV.Call d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
          WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t)
        (fun t s => SysV.Ret d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h

/-- The procedure at `entry` in `prog` implements `f` under System V, using at most
`stack ≤ 4096` bytes below the return-address slot, with `stackArgs ≤ 16` argument words on the
stack above it (the arguments for which no register of their class is left).

Both are named arguments with default `0`: `Implements prog "f" f` has no reservation and no
stack arguments, and `Implements (stack := 64) prog "f" f` reserves 64 bytes. The statement
constrains the final state only; that every step before the return accesses only what the
profile allows is `Certified.firstReturn`, for an admitted program.

Prove it with `asm_exec`, and give it to `@[asm_extern]` to use the routine as the compiled code
of `f`. -/
def Implements {α : Sort u} [SysVFn α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) (stackArgs : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ stackArgs ≤ maxStackArgs ∧ ImplementsWith stack stackArgs prog entry f

@[simp] theorem stackBytes_nil : stackBytes [] = [] := rfl

@[simp] theorem stackBytes_cons (w : UInt64) (sa : List UInt64) :
    stackBytes (w :: sa) = Int.toBytes 8 w.toBitVec.toInt ++ stackBytes sa := rfl

@[simp] theorem stackBytes_length (sa : List UInt64) : (stackBytes sa).length = 8 * sa.length := by
  induction sa with
  | nil => rfl
  | cons w sa ih => simp [Int.toBytes_length, ih]; lia

/-- No stack arguments: the empty memory. -/
theorem eq_nil_At (a : BitVec 64) : Eq (([] : List UInt8).At a) = Std.ExtHashMap.emp := by
  funext m
  simp only [List.At, Std.ExtHashMap.emp, List.mapIdx_nil, Std.ExtHashMap.ofList_nil]
  exact propext ⟨fun h => h.symm, fun h => h.symm⟩

theorem stackArgs_nil (rsp : BitVec 64) : StackArgs [] rsp = Std.ExtHashMap.emp := by
  rw [StackArgs, stackBytes_nil, eq_nil_At]

/-- `Implements`, in full: the specification for every layout in which the constants are aligned
(`ConstsAligned`), every frame `R` that also holds what the arguments require (`SysVFn.Pre`, the
borrowed objects), and every list `sa` of `k` words at `[rsp + 8, rsp + 8 + 8k)`. -/
theorem Implements.introAligned {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog], ConstsAligned prog →
      ∀ (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64), sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
          WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h) :
    Implements prog entry f stack stackArgs :=
  ⟨hd, hk, h, spec⟩

/-- `Implements.introAligned`, for a proof that holds in every layout (one that does not use
`ConstsAligned`). -/
theorem Implements.introPre {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64),
      sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
          WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h) :
    Implements prog entry f stack stackArgs :=
  Implements.introAligned hd hk h fun _ => spec

/-- The return condition is monotone in the frame. -/
theorem SysV.Ret.frame_mono {d : Nat} {F G : Mem 64 → Prop} (hFG : ∀ m, F m → G m) {ra : Int64}
    {t s : MachineData} (h : SysV.Ret d F ra t s) : SysV.Ret d G ra t s :=
  ⟨h.1, h.2.1, h.2.2.1, Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ => Std.ExtHashMap.sep_mono (fun _ h => h) hFG) h.2.2.2⟩

/-- `Implements`, for `k` stack argument words: the specification for every layout in which the
constants are aligned, every list `sa` of `k` words at `[rsp + 8, rsp + 8 + 8k)`, and every frame
`R`. This form does not use what the arguments require of memory, so it is the form for a
signature without object arguments; it implies the full one (`introAligned`) by taking for `R`
the frame together with that requirement. -/
theorem Implements.introArgsAligned {α : Sort u} [SysVFn α] {prog : Program}
    {entry : Kraken.Label} {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog], ConstsAligned prog →
      ∀ (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64), sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h) :
    Implements prog entry f stack stackArgs :=
  Implements.introAligned hd hk h fun hal R ra sa hsa t ht =>
    eventually_weaken _ _ _ _ (fun _ hst => ⟨hst.1, SysV.Ret.frame_mono (fun _ =>
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ => Std.ExtHashMap.sep_mono (fun _ h => h)
        fun _ (h : WithPre R _ _) => h.1)) hst.2.1, hst.2.2⟩)
      (spec hal (WithPre R (SysVFn.Pre α (entryArgs t sa))) ra sa hsa t ht)

/-- `Implements.introArgsAligned`, for a proof that holds in every layout. -/
theorem Implements.introArgs {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64),
      sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h) :
    Implements prog entry f stack stackArgs :=
  Implements.introArgsAligned hd hk h fun _ => spec

/-- `Implements`, for a routine without stack arguments: the frame is `Consts prog ⋆ R`, in every
layout in which the constants are aligned. -/
theorem Implements.introConstsAligned {α : Sort u} [SysVFn α] {prog : Program}
    {entry : Kraken.Label} {f : α} {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog], ConstsAligned prog → ∀ (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ R) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ R) ra t s ∧ SysVFn.Spec f (entryArgs t) s) h) :
    Implements prog entry f stack 0 :=
  Implements.introArgsAligned hd (Nat.zero_le _) h fun hal R ra sa hsa => by
    obtain rfl := List.eq_nil_of_length_eq_zero hsa
    simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
    exact spec hal R ra

/-- `Implements.introConstsAligned`, for a proof that holds in every layout. -/
theorem Implements.introConsts {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ R) ra t)
        (fun t s => SysV.Ret stack (Consts prog ⋆ R) ra t s ∧ SysVFn.Spec f (entryArgs t) s) h) :
    Implements prog entry f stack 0 :=
  Implements.introConstsAligned hd h fun _ => spec

/-- `constAlign` divides 16: each instruction needs 1 or 16, and the largest of those divides
16. -/
theorem constAlign_dvd (p : Program) : constAlign p ∣ 16 := by
  induction p with
  | nil => exact Nat.one_dvd _
  | cons d p ih =>
    unfold constAlign at ih ⊢
    rw [List.foldr_cons]
    split
    · rename_i i
      have hi : instrAlign i ∣ 16 := by unfold instrAlign; split <;> decide
      rcases Nat.le_total (instrAlign i) (p.foldr _ 1) with hle | hle
      · rw [Nat.max_eq_right hle]; exact ih
      · rw [Nat.max_eq_left hle]; exact hi
    · exact ih

/-- A program whose instructions need no alignment has its constants aligned in every layout. -/
theorem constsAligned_of_one {p : Program} [Kraken.Layout p] (h : constAlign p = 1) :
    ConstsAligned p := by
  unfold ConstsAligned; rw [h]; exact Nat.mod_one _

/-- The constants are aligned in a layout that places them at a multiple of 16. -/
theorem constsAligned_of_mod16 {p : Program} [Kraken.Layout p]
    (h : (p.toExecutable.addrOf (dataIdx p)).toBitVec.toNat % 16 = 0) : ConstsAligned p :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (constAlign_dvd p) (Nat.dvd_of_mod_eq_zero h))

/-! ### The integer-only case

For a program without data, `Consts prog` is the empty memory; for a signature without object
arguments, `SysVFn.Pre` is `True`; and an integer argument or result is read from the argument
registers and `rax`. `Implements.intro` is the statement in that form. -/

/-- A program without data has no constants: `Consts` is the empty memory. -/
theorem consts_eq_emp {p : Program} [WellFormedLayout p] (h : dataBytes p = []) :
    Consts p = Std.ExtHashMap.emp := by
  funext m
  simp only [Consts, h]
  rw [@eq_comm _ m]
  exact congrFun (eq_nil_At _) m

@[simp] theorem withPre_true (R : Mem 64 → Prop) : WithPre R (fun _ => True) = R := by
  funext m; simp [WithPre]

/-- `Implements` for a routine without data and without stack arguments: the frame is the
caller's `R`. For a signature of integer arguments and result, `simp` with `entryArgs` and
`argRegs` puts the spec in terms of the argument registers and `rax` (`spec_arg`, `spec_ret`).
The data check `dataBytes prog = []` is by `decide`, as are the bound and the entry label. -/
theorem Implements.intro {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label} {f : α}
    {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (hc : dataBytes prog = [] := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra (fun t => SysV.Call stack R ra t)
        (fun t s => SysV.Ret stack R ra t s ∧ SysVFn.Spec f (entryArgs t) s) h) :
    Implements prog entry f stack :=
  Implements.introConsts hd h fun R ra => by
    rw [consts_eq_emp hc, Std.ExtHashMap.emp_sep]
    exact spec R ra

@[simp] theorem spec_ret {α : Type} [SysVScalar α] (v : α) (a : ArgRegs) (s : MachineData) :
    @SysVFn.Spec α instSysVFnRetInt v a s ↔ Holds s.regs.rax v := .rfl

@[simp] theorem spec_ret_sse {α : Type} [SysVSSE α] (v : α) (a : ArgRegs) (s : MachineData) :
    @SysVFn.Spec α instSysVFnRetSSE v a s ↔ HoldsOut (xmmOf s .mm0) v := .rfl

@[simp] theorem spec_arg {α : Type} {β : Sort u} [SysVScalar α] [SysVFn β] (f : α → β)
    (r : UInt64) (rs : List UInt64) (xs : List (BitVec 128)) (stk : List UInt64) (m : Mem 64)
    (s : MachineData) :
    SysVFn.Spec f ⟨r :: rs, xs, stk, m⟩ s ↔ ∀ x : α, Holds r x → SysVFn.Spec (f x) ⟨rs, xs, stk, m⟩ s :=
  .rfl

@[simp] theorem spec_pi {α : Type} {β : α → Sort u} [SysVScalar α] [∀ x, SysVFn (β x)]
    (f : (x : α) → β x) (r : UInt64) (rs : List UInt64) (xs : List (BitVec 128))
    (stk : List UInt64) (m : Mem 64) (s : MachineData) :
    @SysVFn.Spec _ instSysVFnArgIntPi f ⟨r :: rs, xs, stk, m⟩ s ↔
      ∀ x : α, Holds r x → SysVFn.Spec (f x) ⟨rs, xs, stk, m⟩ s :=
  .rfl

@[simp] theorem spec_prop {P : Prop} {β : P → Sort u} [∀ h, SysVFn (β h)] (f : (h : P) → β h)
    (a : ArgRegs) (s : MachineData) :
    SysVFn.Spec f a s ↔ ∀ h : P, SysVFn.Spec (f h) a s := .rfl

@[simp] theorem spec_type {β : Type → Sort u} [∀ α, SysVFn (β α)] (f : (α : Type) → β α)
    (a : ArgRegs) (s : MachineData) :
    SysVFn.Spec f a s ↔ ∀ α : Type, SysVFn.Spec (f α) a s := .rfl

@[simp] theorem pre_ret {α : Type} [SysVScalar α] (a : ArgRegs) (m : Mem 64) :
    @SysVFn.Pre α instSysVFnRetInt a m ↔ True := .rfl

@[simp] theorem pre_ret_sse {α : Type} [SysVSSE α] (a : ArgRegs) (m : Mem 64) :
    @SysVFn.Pre α instSysVFnRetSSE a m ↔ True := .rfl

@[simp] theorem pre_arg {α : Type} {β : Sort u} [SysVScalar α] [SysVFn β] (r : UInt64)
    (rs : List UInt64) (xs : List (BitVec 128)) (stk : List UInt64) (am m : Mem 64) :
    SysVFn.Pre (α → β) ⟨r :: rs, xs, stk, am⟩ m ↔ SysVFn.Pre β ⟨rs, xs, stk, am⟩ m := .rfl

@[simp] theorem pre_prop {P : Prop} {β : P → Sort u} [∀ h, SysVFn (β h)] (a : ArgRegs)
    (m : Mem 64) :
    SysVFn.Pre ((h : P) → β h) a m ↔ ∀ h : P, SysVFn.Pre (β h) a m := .rfl

@[simp] theorem pre_type {β : Type → Sort u} [∀ α, SysVFn (β α)] (a : ArgRegs) (m : Mem 64) :
    SysVFn.Pre ((α : Type) → β α) a m ↔ ∀ α : Type, SysVFn.Pre (β α) a m := .rfl

/-! ### Integer arguments and results -/

@[simp] theorem holds_uint64 (r x : UInt64) : Holds r x ↔ r = x := by
  simp [Holds, SysVScalar.width, SysVScalar.encode, UInt64.toBitVec_inj]

@[simp] theorem holds_uint32 (r : UInt64) (x : UInt32) : Holds r x ↔ r.toUInt32 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← UInt32.toBitVec_inj,
    UInt64.toBitVec_toUInt32]

theorem holds_uint8 (r : UInt64) (x : UInt8) : Holds r x ↔ r.toUInt8 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← UInt8.toBitVec_inj,
    UInt64.toBitVec_toUInt8]

theorem holds_uint16 (r : UInt64) (x : UInt16) : Holds r x ↔ r.toUInt16 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← UInt16.toBitVec_inj,
    UInt64.toBitVec_toUInt16]

@[simp] theorem holds_int64 (r : UInt64) (x : Int64) : Holds r x ↔ r.toInt64 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, BitVec.setWidth_eq, ← Int64.toBitVec_inj,
    UInt64.toBitVec_toInt64]

@[simp] theorem holds_int32 (r : UInt64) (x : Int32) : Holds r x ↔ r.toUInt32.toInt32 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← Int32.toBitVec_inj,
    UInt32.toBitVec_toInt32, UInt64.toBitVec_toUInt32]

@[simp] theorem holds_int16 (r : UInt64) (x : Int16) : Holds r x ↔ r.toUInt16.toInt16 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← Int16.toBitVec_inj,
    UInt16.toBitVec_toInt16, UInt64.toBitVec_toUInt16]

@[simp] theorem holds_int8 (r : UInt64) (x : Int8) : Holds r x ↔ r.toUInt8.toInt8 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← Int8.toBitVec_inj,
    UInt8.toBitVec_toInt8, UInt64.toBitVec_toUInt8]

@[simp] theorem holds_char (r : UInt64) (c : Char) : Holds r c ↔ r.toUInt32 = c.val :=
  holds_uint32 r c.val

@[simp] theorem holds_subtype {τ : Type} {p : τ → Prop} [SysVScalar τ] (r : UInt64)
    (s : Subtype p) : Holds r s ↔ Holds r s.val := .rfl

theorem holds_enum {α : Type} {w : Nat} {idx : α → Nat} (r : UInt64) (e : α) :
    @Holds α (.enum α w idx) r e ↔ r.toBitVec.setWidth w = BitVec.ofNat w (idx e) := .rfl

theorem holds_ofField {σ τ : Type} [SysVScalar τ] {proj : σ → τ} (r : UInt64) (s : σ) :
    @Holds σ (.ofField proj) r s ↔ Holds r (proj s) := .rfl

/-- At 64 bits, every register value is the encoding of some `USize`, so the argument premise
`Holds r u` of a `USize` argument is never empty. -/
theorem usize_toUInt64_surj (h : System.Platform.numBits = 64) (x : UInt64) :
    ∃ u : USize, u.toUInt64 = x := by
  refine ⟨USize.ofNat x.toNat, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [USize.toNat_toUInt64, USize.toNat_ofNat', h]
  exact Nat.mod_eq_of_lt x.toNat_lt

/-- The `USize` encoding is injective, at both platform widths. -/
theorem usize_toUInt64_inj (u v : USize) (h : u.toUInt64 = v.toUInt64) : u = v := by
  apply USize.toNat_inj.mp
  have := congrArg UInt64.toNat h
  simpa [USize.toNat_toUInt64] using this

/-! Under `System.Platform.numBits = 64`, the premise of a `USize` certificate, `USize` arithmetic
wraps at 64 bits, so it commutes with the encoding. -/

theorem usize_toUInt64_add (h : System.Platform.numBits = 64) (x y : USize) :
    (x + y).toUInt64 = x.toUInt64 + y.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [USize.toNat_toUInt64, USize.toNat_add, UInt64.toNat_add, h]

theorem usize_toUInt64_sub (h : System.Platform.numBits = 64) (x y : USize) :
    (x - y).toUInt64 = x.toUInt64 - y.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [USize.toNat_toUInt64, USize.toNat_sub, UInt64.toNat_sub, h]

theorem usize_toUInt64_mul (h : System.Platform.numBits = 64) (x y : USize) :
    (x * y).toUInt64 = x.toUInt64 * y.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [USize.toNat_toUInt64, USize.toNat_mul, UInt64.toNat_mul, h]

end AsmExtern
