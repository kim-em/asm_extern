/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Float.Defs
public import AsmExternal.Access.Rows

/-!
# The float access rule, row by row

One `StepOKR` lemma per admitted SSE/SSE2 row of `FloatProfile.sseOp` (`docs/floats.md` §5),
under exactly the operand premises that `sseOp` imposes. Each says: in a state whose memory holds
the constants, the instruction issues no write and no `nonmem` effect, reads only constant bytes
(the one memory operand, `L(%rip)`, is a source, `load_const`), keeps `rsp` and data memory, and
continues at `next`. No SSE row transfers control, so `StepOKR` has no `jmp` premise: in
particular, the label of a constant operand is never a successor.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExternal.FloatProfile

/-- The `docs/floats.md` §6.3 form of a row that never jumps: in a state whose memory holds the
constants of the tail `t` at `base`, if each call of `next` with `rsp` and data memory unchanged is
`SafeR P`, so is the instruction's tree. -/
def StepOKR [Labels] (t : Program) (base : BitVec 64) (i : Instr) : Prop :=
  ConstsOK t base →
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P : MachineState → Prop),
    HasConsts (dataBytes t) base s.dmem →
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem →
      SafeR (InConsts base (dataSize t)) P (next s')) →
    SafeR (InConsts base (dataSize t)) P (i.interp s p next jmp)

/-- The closed tree of a `StepOKR` instruction: only constant reads, and every successful leaf
keeps `rsp` and data memory and is at the next instruction. -/
theorem StepOKR.safe_tree [Labels] {t : Program} {base : BitVec 64} {i : Instr}
    (h : StepOKR t base i) (hC : ConstsOK t base) (s : MachineData) (p : Std.Rco Int64)
    (hs : HasConsts (dataBytes t) base s.dmem) :
    SafeR (InConsts base (dataSize t))
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧ st.pc = p.upper)
      (IntProfile.tree i s p) :=
  h hC s p _ _ _ hs fun _ h1 h2 => ⟨h1, h2, rfl⟩

section
variable [Labels] {t : Program} {base : BitVec 64}

/-- The source of a scalar row: an xmm register or an `n`-byte constant. -/
theorem interpScalar_ok (hC : ConstsOK t base) {w : Width} {src : AvxRegOrMem .W128}
    (hsrc : xsrc t w.bytes src = true) (s : MachineData)
    (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P : MachineState → Prop)
    (hret : ∀ v, SafeR (InConsts base (dataSize t)) P (ret v s)) :
    SafeR (InConsts base (dataSize t)) P (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src w s p ret) := by
  cases src with
  | avx r => exact hret _
  | mem a => exact load_const hC hsrc s hs p ret P hret

/-- A general-purpose source: a readable register, or an `n`-byte constant. -/
theorem gsrcC_ok (hC : ConstsOK t base) {w : Width} {src : RegOrMem w}
    (hsrc : gsrcC t src = true) (s : MachineData)
    (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P : MachineState → Prop)
    (hret : ∀ v, SafeR (InConsts base (dataSize t)) P (ret v s)) :
    SafeR (InConsts base (dataSize t)) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _
  | mem a => exact load_const hC hsrc s hs p ret P hret

/-- A general-purpose source: a readable register. -/
theorem gsrc_ok {w : Width} {src : RegOrMem w} (hsrc : gsrc src = true) (s : MachineData)
    (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (P : MachineState → Prop)
    (hret : ∀ v, SafeR (InConsts base (dataSize t)) P (ret v s)) :
    SafeR (InConsts base (dataSize t)) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _
  | mem a => simp [gsrc] at hsrc

end

/-! ### The rows -/

section
variable [Labels] {t : Program} {base : BitVec 64}

/-- A scalar-arithmetic row (`sseScalar`), or a comparison or truncating conversion
(`interpScalar`): the source is read once, then `next`. -/
local macro "scalar_row " w:term : tactic => `(tactic| (
  intro hC s p next jmp P hs hn
  simp only [Instr.interp, AvxOperation.interp, MachineData.sseScalar, safeR_exec]
  exact interpScalar_ok (w := $w) hC (by assumption) s hs p _ P fun _ => hn _ rfl rfl))


theorem stepOKR_addss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.addss d s)) := by scalar_row .W32

theorem stepOKR_subss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.subss d s)) := by scalar_row .W32

theorem stepOKR_mulss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.mulss d s)) := by scalar_row .W32

theorem stepOKR_divss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.divss d s)) := by scalar_row .W32

theorem stepOKR_sqrtss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.sqrtss d s)) := by scalar_row .W32

theorem stepOKR_minss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.minss d s)) := by scalar_row .W32

theorem stepOKR_maxss {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.maxss d s)) := by scalar_row .W32

theorem stepOKR_cvtss2sd {d s} (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.cvtss2sd d s)) := by scalar_row .W32

theorem stepOKR_addsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.addsd d s)) := by scalar_row .W64

theorem stepOKR_subsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.subsd d s)) := by scalar_row .W64

theorem stepOKR_mulsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.mulsd d s)) := by scalar_row .W64

theorem stepOKR_divsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.divsd d s)) := by scalar_row .W64

theorem stepOKR_sqrtsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.sqrtsd d s)) := by scalar_row .W64

theorem stepOKR_minsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.minsd d s)) := by scalar_row .W64

theorem stepOKR_maxsd {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.maxsd d s)) := by scalar_row .W64

theorem stepOKR_cvtsd2ss {d s} (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.cvtsd2ss d s)) := by scalar_row .W64

theorem stepOKR_ucomiss {a b} (h : xsrc t 4 b = true) :
    StepOKR t base (.avx .W64 .W128 (.ucomiss a b)) := by scalar_row .W32

theorem stepOKR_comiss {a b} (h : xsrc t 4 b = true) :
    StepOKR t base (.avx .W64 .W128 (.comiss a b)) := by scalar_row .W32

theorem stepOKR_ucomisd {a b} (h : xsrc t 8 b = true) :
    StepOKR t base (.avx .W64 .W128 (.ucomisd a b)) := by scalar_row .W64

theorem stepOKR_comisd {a b} (h : xsrc t 8 b = true) :
    StepOKR t base (.avx .W64 .W128 (.comisd a b)) := by scalar_row .W64

theorem stepOKR_cvttss2si {n d s} (hd : IntProfile.wr d = true) (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.cvttss2si n d s)) := by
  intro hC s0 p next jmp P hs hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact interpScalar_ok (w := .W32) hC h s0 hs p _ P fun _ =>
    hn _ (IntProfile.setReg_rsp _ _ hd _) rfl

theorem stepOKR_cvttsd2si {n d s} (hd : IntProfile.wr d = true) (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.cvttsd2si n d s)) := by
  intro hC s0 p next jmp P hs hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact interpScalar_ok (w := .W64) hC h s0 hs p _ P fun _ =>
    hn _ (IntProfile.setReg_rsp _ _ hd _) rfl


/-- `movss`/`movsd` into an xmm register, from an xmm register or a constant. -/
theorem movScalar_ok (hC : ConstsOK t base) {w : Width} {d : AvxDst .W128}
    {src : AvxRegOrMem .W128} (hd : xdst d = true) (hsrc : xsrc t w.bytes src = true)
    (s : MachineData) (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (next : MachineData → Effects) (P : MachineState → Prop)
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem →
      SafeR (InConsts base (dataSize t)) P (next s')) :
    SafeR (InConsts base (dataSize t)) P (@MachineData.movScalar _ ⟨.W64⟩ s w d src p next) := by
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases src with
    | avx r => exact hn _ rfl rfl
    | mem a =>
      simp only [MachineData.movScalar]
      exact load_const hC hsrc s hs p _ P fun _ => hn _ rfl rfl

theorem stepOKR_movss {d s} (hd : xdst d = true) (h : xsrc t 4 s = true) :
    StepOKR t base (.avx .W64 .W128 (.movss d s)) := by
  intro hC s0 p next jmp P hs hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact movScalar_ok (w := .W32) hC hd h s0 hs p next P hn

theorem stepOKR_movsd {d s} (hd : xdst d = true) (h : xsrc t 8 s = true) :
    StepOKR t base (.avx .W64 .W128 (.movsd d s)) := by
  intro hC s0 p next jmp P hs hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact movScalar_ok (w := .W64) hC hd h s0 hs p next P hn

/-- `movaps`/`movapd` between xmm registers (no memory, so no alignment check). -/
theorem stepOKR_movaps {d s} (hd : xdst d = true) (h : !(s matches .mem _) = true) :
    StepOKR t base (.avx .W64 .W128 (.movaps d s)) := by
  intro _ s0 p next jmp P _ hn
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases s with
    | mem a => simp at h
    | avx r =>
      simp only [Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
        safeR_exec]
      exact hn _ rfl rfl

theorem stepOKR_movapd {d s} (hd : xdst d = true) (h : !(s matches .mem _) = true) :
    StepOKR t base (.avx .W64 .W128 (.movapd d s)) := by
  intro _ s0 p next jmp P _ hn
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases s with
    | mem a => simp at h
    | avx r =>
      simp only [Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
        safeR_exec]
      exact hn _ rfl rfl

theorem stepOKR_movq {d s} : StepOKR t base (.avx .W64 .W128 (.movq d s)) := by
  intro _ s0 p next jmp P _ hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact hn _ rfl rfl

/-- `movd`/`movq` into an xmm register, from a general-purpose register or a constant. -/
theorem stepOKR_movIn {n d s} (h : gsrcC t s = true) :
    StepOKR t base (.avx .W64 .W128 (.movIn n d s)) := by
  intro hC s0 p next jmp P hs hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact gsrcC_ok hC h s0 hs p _ P fun _ => hn _ rfl rfl

/-- `movd`/`movq` from an xmm register into a writable general-purpose register. -/
theorem stepOKR_movOut {n d s} (hd : gdst d = true) :
    StepOKR t base (.avx .W64 .W128 (.movOut n d s)) := by
  intro _ s0 p next jmp P _ hn
  cases d with
  | mem a => simp [gdst] at hd
  | reg r =>
    simp only [Instr.interp, AvxOperation.interp, MachineData.set, safeR_exec]
    exact hn _ (IntProfile.setReg_rsp _ _ hd _) rfl

theorem stepOKR_cvtsi2ss {n d s} (h : gsrc s = true) :
    StepOKR t base (.avx .W64 .W128 (.cvtsi2ss n d s)) := by
  intro _ s0 p next jmp P _ hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact gsrc_ok h s0 p _ P fun _ => hn _ rfl rfl

theorem stepOKR_cvtsi2sd {n d s} (h : gsrc s = true) :
    StepOKR t base (.avx .W64 .W128 (.cvtsi2sd n d s)) := by
  intro _ s0 p next jmp P _ hn
  simp only [Instr.interp, AvxOperation.interp, safeR_exec]
  exact gsrc_ok h s0 p _ P fun _ => hn _ rfl rfl

/-! ### The dispatcher for the SSE rows -/

/-- Every admitted SSE row satisfies its `StepOKR` lemma. -/
theorem sseOp_stepOKR {o : AvxOperation .W128} (h : sseOp t o = true) :
    StepOKR t base (.avx .W64 .W128 o) := by
  cases o with
  | movss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movss h.1 h.2
  | movsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movsd h.1 h.2
  | movaps d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movaps h.1.1 h.2
  | movapd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movapd h.1.1 h.2
  | movq d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movq
  | movIn n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movIn h.2
  | movOut n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_movOut h.1.2
  | cvtsi2ss n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_cvtsi2ss h.2
  | cvtsi2sd n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_cvtsi2sd h.2
  | cvttss2si n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_cvttss2si h.1.2 h.2
  | cvttsd2si n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_cvttsd2si h.1.2 h.2
  | addss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_addss h.2
  | subss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_subss h.2
  | mulss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_mulss h.2
  | divss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_divss h.2
  | sqrtss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_sqrtss h.2
  | minss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_minss h.2
  | maxss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_maxss h.2
  | cvtss2sd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_cvtss2sd h.2
  | ucomiss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_ucomiss h.2
  | comiss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_comiss h.2
  | addsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_addsd h.2
  | subsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_subsd h.2
  | mulsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_mulsd h.2
  | divsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_divsd h.2
  | sqrtsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_sqrtsd h.2
  | minsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_minsd h.2
  | maxsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_maxsd h.2
  | cvtsd2ss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_cvtsd2ss h.2
  | ucomisd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_ucomisd h.2
  | comisd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKR_comisd h.2
  | _ => simp [sseOp] at h

end

end AsmExternal.FloatProfile
