/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

/-!
# What it means for a Kraken program to implement a Lean function

`Implements prog entry f` states that the procedure at label `entry` of the x64 program `prog`,
called under the System V AMD64 convention, computes the Lean function `f` (with the types Lean's
C backend uses for `@[extern]` functions). `Implements (stack := d) prog entry f` does the same
for a procedure that uses `d` bytes of stack below the return-address slot. The budget is part of
the statement, and is at most `maxStack = 128` (the psABI red zone).

The statement quantifies over every layout of `prog` (so it holds wherever the assembler and
linker place the code), every return address, and every frame `R` of memory the caller owns. Since
`R` is arbitrary, the procedure may touch only its return slot and its stack reservation: it is a
pure function of its argument registers. `AsmExternal.NonVacuity` shows that the precondition is
satisfiable for every budget `d ≤ 128`. So, for a program that has a well-formed layout (for
example one built by `AsmExternal.mkLayout`), a proof of `Implements` is about at least one
execution (`Implements.exists_run`). A program with no well-formed layout, such as one that
defines a label twice, still satisfies `Implements` vacuously; the attribute rejects such programs,
since its certificate (`AsmExternal.Certified`) includes a layout of the frozen program.

The integer-profile argument and result types are `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool`
and `USize`, all of which Lean passes unboxed in general-purpose registers; the signed integers,
`Char`, enumerations and single-field structures are added in the same way by their `SysVScalar`
instances below (`docs/soundness.md` §10.1). Arguments narrower than 64 bits only
determine the low bits of their register, and the result only needs to be in the low bits of
`rax`, as in the psABI. The `@[asm_extern]` attribute accepts `USize` only where
`System.Platform.numBits = 64`, and a spec may be stated under that premise; the certificate of a
`USize` or `ISize` signature always is (`docs/soundness.md` §2.4).

Trusted: Kraken's x64 semantics, and that a real call meets `SysV.Call`, including that the
`d ≤ 128` bytes below `rsp` (the red zone) are usable by the callee.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

universe u

@[expose] public section

namespace AsmExternal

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

Lean passes each of these as its single field (`docs/soundness.md` §10): `Int8`–`Int64` as their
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

/-- `Spec f args r`: given argument registers `args`, the return register `r` holds `f` applied to
the values those registers encode. -/
class SysVFn (α : Sort u) where
  Spec : α → List UInt64 → UInt64 → Prop

instance (priority := low) instSysVFnRet {α : Type} [SysVScalar α] : SysVFn α :=
  ⟨fun v _ r => Holds r v⟩

instance instSysVFnArg {α : Type} {β : Sort u} [SysVScalar α] [SysVFn β] : SysVFn (α → β) :=
  ⟨fun f args r => match args with
    | [] => False
    | a :: as => ∀ x : α, Holds a x → SysVFn.Spec (f x) as r⟩

/-- An argument on which the rest of the type depends, for example through a later `Prop`
argument: as `instSysVFnArg`. -/
instance (priority := low) instSysVFnPi {α : Type} {β : α → Sort u} [SysVScalar α]
    [∀ x, SysVFn (β x)] : SysVFn ((x : α) → β x) :=
  ⟨fun f args r => match args with
    | [] => False
    | a :: as => ∀ x : α, Holds a x → SysVFn.Spec (f x) as r⟩

/-- A `Prop` argument is erased: Lean's C backend passes nothing for it, so it consumes no
register. The spec holds under every proof of it, so the routine may assume it. -/
instance instSysVFnProp {P : Prop} {β : P → Sort u} [∀ h, SysVFn (β h)] :
    SysVFn ((h : P) → β h) :=
  ⟨fun f args r => ∀ h : P, SysVFn.Spec (f h) args r⟩

/-- A type argument is erased as a `Prop` argument is: Lean's C backend passes nothing for it.
The spec holds at every type. The function's type is then in `Type 1`, which is why `SysVFn`,
`Implements` and the certificates are universe polymorphic. -/
instance instSysVFnType {β : Type → Sort u} [∀ α, SysVFn (β α)] :
    SysVFn ((α : Type) → β α) :=
  ⟨fun f args r => ∀ α : Type, SysVFn.Spec (f α) args r⟩

/-- The integer argument registers, in order. -/
def argRegs (t : MachineData) : List UInt64 :=
  [t.regs.rdi, t.regs.rsi, t.regs.rdx, t.regs.rcx, t.regs.r8, t.regs.r9]

/-- The largest stack budget of the supported (leaf, red-zone) profile. -/
def maxStack : Nat := 128

/-- The procedure at `entry` in `prog`, called under System V with exactly `d` bytes of
reservation below the return-address slot, computes `f`.

This is the core statement, with no bound on `d`. For a `d` close to `2^64` the reservation
overlaps the return slot, so the precondition is unsatisfiable and the statement is vacuous. The
attribute therefore only accepts `Implements`, which bounds `d`. -/
def ImplementsWith {α : Sort u} [SysVFn α] (d : Nat) (prog : Program) (entry : Kraken.Label)
    (f : α) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call d R ra t)
        (fun t s => SysV.Ret d R ra t s ∧ SysVFn.Spec f (argRegs t) s.regs.rax) h

/-- The procedure at `entry` in `prog` implements `f` under System V, using at most
`stack ≤ 128` bytes below the return-address slot.

The budget is the last explicit argument, with default `0`: `Implements prog "f" f` has no
reservation, and `Implements (stack := 64) prog "f" f` reserves 64 bytes. -/
def Implements {α : Sort u} [SysVFn α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ ImplementsWith stack prog entry f

theorem Implements.intro {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label} {f : α}
    {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra (fun t => SysV.Call stack R ra t)
        (fun t s => SysV.Ret stack R ra t s ∧ SysVFn.Spec f (argRegs t) s.regs.rax) h) :
    Implements prog entry f stack :=
  ⟨hd, h, spec⟩

@[simp] theorem spec_ret {α : Type} [SysVScalar α] (v : α) (args : List UInt64) (r : UInt64) :
    @SysVFn.Spec α instSysVFnRet v args r ↔ Holds r v := .rfl

@[simp] theorem spec_arg {α : Type} {β : Sort u} [SysVScalar α] [SysVFn β] (f : α → β) (a : UInt64)
    (as : List UInt64) (r : UInt64) :
    SysVFn.Spec f (a :: as) r ↔ ∀ x : α, Holds a x → SysVFn.Spec (f x) as r := .rfl

@[simp] theorem spec_pi {α : Type} {β : α → Sort u} [SysVScalar α] [∀ x, SysVFn (β x)]
    (f : (x : α) → β x) (a : UInt64) (as : List UInt64) (r : UInt64) :
    @SysVFn.Spec _ instSysVFnPi f (a :: as) r ↔ ∀ x : α, Holds a x → SysVFn.Spec (f x) as r :=
  .rfl

@[simp] theorem spec_prop {P : Prop} {β : P → Sort u} [∀ h, SysVFn (β h)] (f : (h : P) → β h)
    (args : List UInt64) (r : UInt64) :
    SysVFn.Spec f args r ↔ ∀ h : P, SysVFn.Spec (f h) args r := .rfl

@[simp] theorem spec_type {β : Type → Sort u} [∀ α, SysVFn (β α)] (f : (α : Type) → β α)
    (args : List UInt64) (r : UInt64) :
    SysVFn.Spec f args r ↔ ∀ α : Type, SysVFn.Spec (f α) args r := .rfl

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
wraps at 64 bits, so it commutes with the encoding (`docs/soundness.md` §2.4). -/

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

end AsmExternal
