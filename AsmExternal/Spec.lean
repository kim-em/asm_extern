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

The argument and result types are `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool` and `USize`, all of
which Lean passes unboxed in general-purpose registers. Arguments narrower than 64 bits only
determine the low bits of their register, and the result only needs to be in the low bits of
`rax`, as in the psABI. The `@[asm_extern]` attribute accepts `USize` only where
`System.Platform.numBits = 64` (`docs/soundness.md` §2.4).

Trusted: Kraken's x64 semantics, and that a real call meets `SysV.Call`, including that the
`d ≤ 128` bytes below `rsp` (the red zone) are usable by the callee.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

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

/-- The register `r` holds `v` in its low bits. -/
def Holds {α : Type} [SysVScalar α] (r : UInt64) (v : α) : Prop :=
  r.toBitVec.setWidth (SysVScalar.width α) = SysVScalar.encode v

/-- `Spec f args r`: given argument registers `args`, the return register `r` holds `f` applied to
the values those registers encode. -/
class SysVFn (α : Type) where
  Spec : α → List UInt64 → UInt64 → Prop

instance (priority := low) instSysVFnRet {α : Type} [SysVScalar α] : SysVFn α :=
  ⟨fun v _ r => Holds r v⟩

instance instSysVFnArg {α β : Type} [SysVScalar α] [SysVFn β] : SysVFn (α → β) :=
  ⟨fun f args r => match args with
    | [] => False
    | a :: as => ∀ x : α, Holds a x → SysVFn.Spec (f x) as r⟩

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
def ImplementsWith {α : Type} [SysVFn α] (d : Nat) (prog : Program) (entry : Kraken.Label)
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
def Implements {α : Type} [SysVFn α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ ImplementsWith stack prog entry f

theorem Implements.intro {α : Type} [SysVFn α] {prog : Program} {entry : Kraken.Label} {f : α}
    {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra (fun t => SysV.Call stack R ra t)
        (fun t s => SysV.Ret stack R ra t s ∧ SysVFn.Spec f (argRegs t) s.regs.rax) h) :
    Implements prog entry f stack :=
  ⟨hd, h, spec⟩

@[simp] theorem spec_ret {α : Type} [SysVScalar α] (v : α) (args : List UInt64) (r : UInt64) :
    @SysVFn.Spec α instSysVFnRet v args r ↔ Holds r v := .rfl

@[simp] theorem spec_arg {α β : Type} [SysVScalar α] [SysVFn β] (f : α → β) (a : UInt64)
    (as : List UInt64) (r : UInt64) :
    SysVFn.Spec f (a :: as) r ↔ ∀ x : α, Holds a x → SysVFn.Spec (f x) as r := .rfl

@[simp] theorem holds_uint64 (r x : UInt64) : Holds r x ↔ r = x := by
  simp [Holds, SysVScalar.width, SysVScalar.encode, UInt64.toBitVec_inj]

@[simp] theorem holds_uint32 (r : UInt64) (x : UInt32) : Holds r x ↔ r.toUInt32 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← UInt32.toBitVec_inj,
    UInt64.toBitVec_toUInt32]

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

end AsmExternal
