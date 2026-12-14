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

One `StepOKA` lemma per admitted row of `FloatProfile` that is not an `int-v1` row: the SSE/SSE2
scalar rows of `sseOp`, the integer load `mov` (`movLoad`) and `lea` of a tail label
(`dataLabel`), each under exactly the operand premises that the profile imposes
(`docs/floats.md` §5–6). Each says: in a state whose memory holds the constants, if every
successful outcome of the instruction satisfies `Q`, then the instruction issues no write and no
`nonmem` effect, reads only what `ReadOK` allows (a constant `L(%rip)` reads constant bytes,
`load_const_eq`; an indexed address reads bytes of data memory, `load_inMem`), keeps `rsp` and
data memory, and continues at `next`. None of these rows transfers control, so `StepOKA` has no
`jmp` premise: in particular, the label of a constant operand or of a `lea` is never a successor.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExternal.FloatProfile

/-- The `docs/floats.md` §6.3 form of a row that never jumps: in a state whose memory holds the
constants of the tail `t` at `base`, if the instruction's tree satisfies `Effects.All Q`, and each
call of `next` with `rsp` and data memory unchanged that satisfies `Effects.All Q` is `SafeR P`,
then so is the instruction's tree. `G` is the side condition under which indexed reads are
allowed (the program has one), required only of an instruction that reads through an indexed
address. -/
def StepOKA [Labels] (t : Program) (base : BitVec 64) (G : Prop) (i : Instr) : Prop :=
  ConstsOK t base → (instrIndexed i = true → G) →
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P Q : MachineState → Prop),
    HasConsts (dataBytes t) base s.dmem →
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOK base (dataSize t) G s.dmem) P (next s')) →
    (i.interp s p next jmp).All Q →
    SafeR (ReadOK base (dataSize t) G s.dmem) P (i.interp s p next jmp)

/-- The closed tree of a `StepOKA` instruction: only `ReadOK` reads, and every successful leaf
satisfies `Q`, keeps `rsp` and data memory, and is at the next instruction. -/
theorem StepOKA.safe_tree [Labels] {t : Program} {base : BitVec 64} {G : Prop} {i : Instr}
    (h : StepOKA t base G i) (hC : ConstsOK t base) (hG : instrIndexed i = true → G)
    (s : MachineData) (p : Std.Rco Int64) (hs : HasConsts (dataBytes t) base s.dmem)
    (Q : MachineState → Prop) (hall : (IntProfile.tree i s p).All Q) :
    SafeR (ReadOK base (dataSize t) G s.dmem)
      (fun st => Q st ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧ st.pc = p.upper)
      (IntProfile.tree i s p) :=
  h hC hG s p _ _ _ Q hs (fun _ h1 h2 hq => ⟨hq, h1, h2, rfl⟩) hall

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop}

/-- The source of a scalar row: an xmm register, a constant or an indexed load. -/
theorem interpScalar_ok (hC : ConstsOK t base) {w : Width} {src : AvxRegOrMem .W128}
    (hsrc : xsrc t w.bytes src = true) (hG : xIdx src = true → G) (s : MachineData)
    (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOK base (dataSize t) G s.dmem) P (ret v s))
    (hall : (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src w s p ret).All Q) :
    SafeR (ReadOK base (dataSize t) G s.dmem) P
      (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src w s p ret) := by
  cases src with
  | avx r => exact hret _ hall
  | mem a => exact memOk_load hC hsrc hG s hs p ret P Q hret hall

/-- A general-purpose source: a readable register, a constant or an indexed load. -/
theorem gsrcC_ok (hC : ConstsOK t base) {w : Width} {src : RegOrMem w}
    (hsrc : gsrcC t src = true) (hG : gIdx src = true → G) (s : MachineData)
    (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOK base (dataSize t) G s.dmem) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret).All Q) :
    SafeR (ReadOK base (dataSize t) G s.dmem) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _ hall
  | mem a => exact memOk_load hC hsrc hG s hs p ret P Q hret hall

/-- A general-purpose source: a readable register. -/
theorem gsrc_ok {w : Width} {src : RegOrMem w} (hsrc : gsrc src = true) (s : MachineData)
    (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOK base (dataSize t) G s.dmem) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret).All Q) :
    SafeR (ReadOK base (dataSize t) G s.dmem) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _ hall
  | mem a => simp [gsrc] at hsrc

end

/-! ### The rows -/

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop}

/-- A scalar-arithmetic row (`sseScalar`), or a comparison or truncating conversion
(`interpScalar`): the source is read once, then `next`. -/
local macro "scalar_row " w:term : tactic => `(tactic| (
  intro hC hG s p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, MachineData.sseScalar, safeR_exec,
    Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok (w := $w) hC (by assumption) hG s hs p _ P Q
    (fun _ h => hn _ rfl rfl h) hall))


theorem stepOKA_addss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.addss d s)) := by scalar_row .W32

theorem stepOKA_subss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.subss d s)) := by scalar_row .W32

theorem stepOKA_mulss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.mulss d s)) := by scalar_row .W32

theorem stepOKA_divss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.divss d s)) := by scalar_row .W32

theorem stepOKA_sqrtss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.sqrtss d s)) := by scalar_row .W32

theorem stepOKA_minss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.minss d s)) := by scalar_row .W32

theorem stepOKA_maxss {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.maxss d s)) := by scalar_row .W32

theorem stepOKA_cvtss2sd {d s} (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.cvtss2sd d s)) := by scalar_row .W32

theorem stepOKA_addsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.addsd d s)) := by scalar_row .W64

theorem stepOKA_subsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.subsd d s)) := by scalar_row .W64

theorem stepOKA_mulsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.mulsd d s)) := by scalar_row .W64

theorem stepOKA_divsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.divsd d s)) := by scalar_row .W64

theorem stepOKA_sqrtsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.sqrtsd d s)) := by scalar_row .W64

theorem stepOKA_minsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.minsd d s)) := by scalar_row .W64

theorem stepOKA_maxsd {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.maxsd d s)) := by scalar_row .W64

theorem stepOKA_cvtsd2ss {d s} (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.cvtsd2ss d s)) := by scalar_row .W64

theorem stepOKA_ucomiss {a b} (h : xsrc t 4 b = true) :
    StepOKA t base G (.avx .W64 .W128 (.ucomiss a b)) := by scalar_row .W32

theorem stepOKA_comiss {a b} (h : xsrc t 4 b = true) :
    StepOKA t base G (.avx .W64 .W128 (.comiss a b)) := by scalar_row .W32

theorem stepOKA_ucomisd {a b} (h : xsrc t 8 b = true) :
    StepOKA t base G (.avx .W64 .W128 (.ucomisd a b)) := by scalar_row .W64

theorem stepOKA_comisd {a b} (h : xsrc t 8 b = true) :
    StepOKA t base G (.avx .W64 .W128 (.comisd a b)) := by scalar_row .W64

theorem stepOKA_cvttss2si {n d s} (hd : IntProfile.wr d = true) (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.cvttss2si n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok (w := .W32) hC h hG s0 hs p _ P Q (fun _ =>
    hn _ (IntProfile.setReg_rsp _ _ hd _) rfl) hall

theorem stepOKA_cvttsd2si {n d s} (hd : IntProfile.wr d = true) (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.cvttsd2si n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok (w := .W64) hC h hG s0 hs p _ P Q (fun _ =>
    hn _ (IntProfile.setReg_rsp _ _ hd _) rfl) hall


/-- `movss`/`movsd` into an xmm register, from an xmm register, a constant or an indexed load. -/
theorem movScalar_ok (hC : ConstsOK t base) {w : Width} {d : AvxDst .W128}
    {src : AvxRegOrMem .W128} (hd : xdst d = true) (hsrc : xsrc t w.bytes src = true)
    (hG : xIdx src = true → G) (s : MachineData) (hs : HasConsts (dataBytes t) base s.dmem)
    (p : Std.Rco Int64) (next : MachineData → Effects) (P Q : MachineState → Prop)
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOK base (dataSize t) G s.dmem) P (next s'))
    (hall : (@MachineData.movScalar _ ⟨.W64⟩ s w d src p next).All Q) :
    SafeR (ReadOK base (dataSize t) G s.dmem) P
      (@MachineData.movScalar _ ⟨.W64⟩ s w d src p next) := by
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases src with
    | avx r => exact hn _ rfl rfl hall
    | mem a =>
      simp only [MachineData.movScalar] at hall ⊢
      exact memOk_load hC hsrc hG s hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

theorem stepOKA_movss {d s} (hd : xdst d = true) (h : xsrc t 4 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.movss d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_ok (w := .W32) hC hd h hG s0 hs p next P Q hn hall

theorem stepOKA_movsd {d s} (hd : xdst d = true) (h : xsrc t 8 s = true) :
    StepOKA t base G (.avx .W64 .W128 (.movsd d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_ok (w := .W64) hC hd h hG s0 hs p next P Q hn hall

/-- `movaps`/`movapd` between xmm registers (no memory, so no alignment check). -/
theorem stepOKA_movaps {d s} (hd : xdst d = true) (h : !(s matches .mem _) = true) :
    StepOKA t base G (.avx .W64 .W128 (.movaps d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases s with
    | mem a => simp at h
    | avx r =>
      simp only [Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
        safeR_exec, Kraken.Effects.All] at hall ⊢
      exact hn _ rfl rfl hall

theorem stepOKA_movapd {d s} (hd : xdst d = true) (h : !(s matches .mem _) = true) :
    StepOKA t base G (.avx .W64 .W128 (.movapd d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases s with
    | mem a => simp at h
    | avx r =>
      simp only [Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
        safeR_exec, Kraken.Effects.All] at hall ⊢
      exact hn _ rfl rfl hall

theorem stepOKA_movq {d s} : StepOKA t base G (.avx .W64 .W128 (.movq d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ rfl rfl hall

/-- `movd`/`movq` into an xmm register, from a general-purpose register or a constant. -/
theorem stepOKA_movIn {n d s} (h : gsrcC t s = true) :
    StepOKA t base G (.avx .W64 .W128 (.movIn n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrcC_ok hC h hG s0 hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-- `movd`/`movq` from an xmm register into a writable general-purpose register. -/
theorem stepOKA_movOut {n d s} (hd : gdst d = true) :
    StepOKA t base G (.avx .W64 .W128 (.movOut n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  cases d with
  | mem a => simp [gdst] at hd
  | reg r =>
    simp only [Instr.interp, AvxOperation.interp, MachineData.set, safeR_exec,
      Kraken.Effects.All] at hall ⊢
    exact hn _ (IntProfile.setReg_rsp _ _ hd _) rfl hall

theorem stepOKA_cvtsi2ss {n d s} (h : gsrc s = true) :
    StepOKA t base G (.avx .W64 .W128 (.cvtsi2ss n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrc_ok h s0 p _ P Q (fun _ h => hn _ rfl rfl h) hall

theorem stepOKA_cvtsi2sd {n d s} (h : gsrc s = true) :
    StepOKA t base G (.avx .W64 .W128 (.cvtsi2sd n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrc_ok h s0 p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-! ### The integer rows that read data -/

/-- `mov` of 4 or 8 bytes into a writable register, from a constant or an indexed load. -/
theorem stepOKA_movLoad {w d a} (h : movLoad t w d a = true) :
    StepOKA t base G (.regular .W64 w (.mov d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [movLoad, Bool.and_eq_true] at h
  obtain ⟨⟨-, hd⟩, hm⟩ := h
  cases d with
  | mem _ => simp [gdst] at hd
  | reg r =>
    simp only [Instr.interp, Operation.interp, Operand.interp, safeR_exec,
      Kraken.Effects.All] at hall ⊢
    exact memOk_load hC hm hG s0 hs p _ P Q
      (fun _ h => hn _ (IntProfile.setReg_rsp _ _ hd _) rfl h) hall

/-- `lea L(%rip), %reg`: computes an address, accesses nothing, and continues. -/
theorem stepOKA_lea {w} {d : Reg w} {a : AddrExpr} (hd : IntProfile.wr d = true) :
    StepOKA t base G (.regular .W64 w (.lea d a)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, Operation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ (IntProfile.setReg_rsp _ _ hd _) rfl hall

/-! ### The dispatcher for the SSE rows -/

/-- Every admitted SSE row satisfies its `StepOKA` lemma. -/
theorem sseOp_stepOKA {o : AvxOperation .W128} (h : sseOp t o = true) :
    StepOKA t base G (.avx .W64 .W128 o) := by
  cases o with
  | movss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movss h.1 h.2
  | movsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movsd h.1 h.2
  | movaps d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movaps h.1.1 h.2
  | movapd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movapd h.1.1 h.2
  | movq d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movq
  | movIn n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movIn h.2
  | movOut n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_movOut h.1.2
  | cvtsi2ss n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_cvtsi2ss h.2
  | cvtsi2sd n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_cvtsi2sd h.2
  | cvttss2si n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_cvttss2si h.1.2 h.2
  | cvttsd2si n d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_cvttsd2si h.1.2 h.2
  | addss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_addss h.2
  | subss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_subss h.2
  | mulss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_mulss h.2
  | divss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_divss h.2
  | sqrtss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_sqrtss h.2
  | minss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_minss h.2
  | maxss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_maxss h.2
  | cvtss2sd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_cvtss2sd h.2
  | ucomiss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_ucomiss h.2
  | comiss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_comiss h.2
  | addsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_addsd h.2
  | subsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_subsd h.2
  | mulsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_mulsd h.2
  | divsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_divsd h.2
  | sqrtsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_sqrtsd h.2
  | minsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_minsd h.2
  | maxsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_maxsd h.2
  | cvtsd2ss d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_cvtsd2ss h.2
  | ucomisd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_ucomisd h.2
  | comisd d s => simp only [sseOp, Bool.and_eq_true] at h; exact stepOKA_comisd h.2
  | _ => simp [sseOp] at h

end

end AsmExternal.FloatProfile
