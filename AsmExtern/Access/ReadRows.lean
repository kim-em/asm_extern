/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Stack
public import AsmExtern.Access.Rows

/-!
# The float access rule, row by row

One `StepOKA` lemma per admitted row of `Profile` that is not an integer row: the SSE/SSE2
scalar rows of `sseOp`, the integer load `mov` (`movLoad`) and `lea` of a tail label
(`dataLabel`), each under exactly the operand premises that the profile imposes. Each says: in a
state whose memory holds the constants, if every successful outcome of the instruction satisfies
`Q`, then the instruction issues no write and no `nonmem` effect, reads only what `ReadOK` allows (a
constant `L(%rip)` reads constant bytes, `load_const_eq`; an indexed address reads bytes of data
memory, `load_inMem`), keeps `rsp` and data memory, and continues at `next`. None of these rows
transfers control, so `StepOKA` has no `jmp` premise: in particular, the label of a constant operand
or of a `lea` is never a successor.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile

/-- The read-rule form of a row that never jumps and does not write: in a state
meeting `Env` (the constants of the tail `t` at `base`, `rsp` the entry `rsp` `r`, and the
reservation of `S` bytes and the `K` stack argument words in memory), if the instruction's tree
satisfies `Effects.All Q`, and each call of `next` with `rsp` and data memory unchanged that
satisfies `Effects.All Q` is `SafeR P`, then so is the instruction's tree. `G` is the side
condition under which indexed reads are allowed (the program has one), required only of an
instruction that reads through an indexed address. -/
def StepOKA [Labels] (t : Program) (base : BitVec 64) (G : Prop) (r : BitVec 64) (S K : Nat)
    (f : Frame) (i : Instr) : Prop :=
  ConstsOK t base → (instrIndexed i = true → G) →
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P Q : MachineState → Prop),
    Env t base r S K f s →
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (next s')) →
    (i.interp s p next jmp).All Q →
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (i.interp s p next jmp)

/-- The form of a stack store in frame `f`: in a state whose `rsp` is `r - f.depth` (`r` the entry
`rsp`) and whose memory holds the stack, if each call of `next` with `rsp` unchanged and memory
changed only inside the reservation (`Keep`) is `SafeA P` (for any read rule `ok`, writes inside
the reservation above `r - writeLo f`), then so is the instruction's tree. -/
def StepOKW [Labels] (r : BitVec 64) (S K : Nat) (f : Frame) (i : Instr) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (ok : Std.Rco Kraken.AddressBound → Prop)
    (P Q : MachineState → Prop),
    S ≤ maxStack → s.regs.rsp.toBitVec = r - .ofNat 64 f.depth → HasStack r S K s.dmem →
    (∀ s', s'.regs.rsp = s.regs.rsp → Keep r S s.dmem s'.dmem → (next s').All Q →
      SafeA ok (InResAbove r S (writeLo f)) P (next s')) →
    (i.interp s p next jmp).All Q →
    SafeA ok (InResAbove r S (writeLo f)) P (i.interp s p next jmp)

/-- The closed tree of a `StepOKA` instruction: only `ReadOKS` reads, and every successful leaf
satisfies `Q`, keeps `rsp` and data memory, and is at the next instruction. -/
theorem StepOKA.safe_tree [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {S K : Nat} {f : Frame} {i : Instr}
    (h : StepOKA t base G r S K f i) (hC : ConstsOK t base) (hG : instrIndexed i = true → G)
    (s : MachineData) (p : Std.Rco Int64) (hs : Env t base r S K f s)
    (Q : MachineState → Prop) (hall : (Profile.tree i s p).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f)
      (fun st => Q st ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧ st.pc = p.upper)
      (Profile.tree i s p) :=
  h hC hG s p _ _ _ Q hs (fun _ h1 h2 hq => ⟨hq, h1, h2, rfl⟩) hall

/-- The closed tree of a `StepOKW` instruction: writes only inside the reservation, and every
successful leaf satisfies `Q`, keeps `rsp`, changes memory only inside the reservation, and is at
the next instruction. -/
theorem StepOKW.safe_tree [Labels] {r : BitVec 64} {S K : Nat} {f : Frame} {i : Instr}
    (h : StepOKW r S K f i) (ok : Std.Rco Kraken.AddressBound → Prop) (hS : S ≤ maxStack)
    (s : MachineData) (p : Std.Rco Int64) (hr : s.regs.rsp.toBitVec = r - .ofNat 64 f.depth)
    (hs : HasStack r S K s.dmem) (Q : MachineState → Prop)
    (hall : (Profile.tree i s p).All Q) :
    SafeA ok (InResAbove r S (writeLo f))
      (fun st => Q st ∧ st.data.regs.rsp = s.regs.rsp ∧ Keep r S s.dmem st.data.dmem ∧
        st.pc = p.upper)
      (Profile.tree i s p) :=
  h s p _ _ ok _ Q hS hr hs (fun _ h1 h2 hq => ⟨hq, h1, h2, rfl⟩) hall

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64} {S K : Nat}
  {f : Frame}

/-- The source of a scalar row: an xmm register, a constant or an indexed load. -/
theorem interpScalar_ok (hC : ConstsOK t base) {w : Width} {src : AvxRegOrMem .W128}
    (hsrc : xsrc t S K f w.bytes src = true) (hG : xIdx src = true → G) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src w s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src w s p ret) := by
  cases src with
  | avx r => exact hret _ hall
  | mem a => exact memOkS_load hC hsrc hG s hs p ret P Q hret hall

/-- A general-purpose source: a readable register, a constant or an indexed load. -/
theorem gsrcC_ok (hC : ConstsOK t base) {w : Width} {src : RegOrMem w}
    (hsrc : gsrcC t S K f src = true) (hG : gIdx src = true → G) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _ hall
  | mem a => exact memOkS_load hC hsrc hG s hs p ret P Q hret hall

/-- A general-purpose source: a readable register. -/
theorem gsrc_ok {w : Width} {src : RegOrMem w} (hsrc : gsrc src = true) (s : MachineData)
    (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _ hall
  | mem a => simp [gsrc] at hsrc

end

/-! ### The rows -/

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64} {S K : Nat}
  {f : Frame}

/-- A scalar-arithmetic row (`sseScalar`), or a comparison or truncating conversion
(`interpScalar`): the source is read once, then `next`. -/
local macro "scalar_row " w:term : tactic => `(tactic| (
  intro hC hG s p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, MachineData.sseScalar, safeR_exec,
    Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok (w := $w) hC (by assumption) hG s hs p _ P Q
    (fun _ h => hn _ rfl rfl h) hall))


theorem stepOKA_addss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.addss d s)) := by scalar_row .W32

theorem stepOKA_subss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.subss d s)) := by scalar_row .W32

theorem stepOKA_mulss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.mulss d s)) := by scalar_row .W32

theorem stepOKA_divss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.divss d s)) := by scalar_row .W32

theorem stepOKA_sqrtss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.sqrtss d s)) := by scalar_row .W32

theorem stepOKA_minss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.minss d s)) := by scalar_row .W32

theorem stepOKA_maxss {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.maxss d s)) := by scalar_row .W32

theorem stepOKA_cvtss2sd {d s} (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvtss2sd d s)) := by scalar_row .W32

theorem stepOKA_addsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.addsd d s)) := by scalar_row .W64

theorem stepOKA_subsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.subsd d s)) := by scalar_row .W64

theorem stepOKA_mulsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.mulsd d s)) := by scalar_row .W64

theorem stepOKA_divsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.divsd d s)) := by scalar_row .W64

theorem stepOKA_sqrtsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.sqrtsd d s)) := by scalar_row .W64

theorem stepOKA_minsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.minsd d s)) := by scalar_row .W64

theorem stepOKA_maxsd {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.maxsd d s)) := by scalar_row .W64

theorem stepOKA_cvtsd2ss {d s} (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvtsd2ss d s)) := by scalar_row .W64

theorem stepOKA_ucomiss {a b} (h : xsrc t S K f 4 b = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.ucomiss a b)) := by scalar_row .W32

theorem stepOKA_comiss {a b} (h : xsrc t S K f 4 b = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.comiss a b)) := by scalar_row .W32

theorem stepOKA_ucomisd {a b} (h : xsrc t S K f 8 b = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.ucomisd a b)) := by scalar_row .W64

theorem stepOKA_comisd {a b} (h : xsrc t S K f 8 b = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.comisd a b)) := by scalar_row .W64

theorem stepOKA_cvttss2si {n d s} (hd : Profile.wr d = true) (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvttss2si n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok (w := .W32) hC h hG s0 hs p _ P Q (fun _ =>
    hn _ (Profile.setReg_rsp _ _ hd _) rfl) hall

theorem stepOKA_cvttsd2si {n d s} (hd : Profile.wr d = true) (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvttsd2si n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok (w := .W64) hC h hG s0 hs p _ P Q (fun _ =>
    hn _ (Profile.setReg_rsp _ _ hd _) rfl) hall


/-- `movss`/`movsd` into an xmm register, from an xmm register, a constant or an indexed load. -/
theorem movScalar_ok (hC : ConstsOK t base) {w : Width} {d : AvxDst .W128}
    {src : AvxRegOrMem .W128} (hd : xdst d = true) (hsrc : xsrc t S K f w.bytes src = true)
    (hG : xIdx src = true → G) (s : MachineData) (hs : Env t base r S K f s)
    (p : Std.Rco Int64) (next : MachineData → Effects) (P Q : MachineState → Prop)
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (next s'))
    (hall : (@MachineData.movScalar _ ⟨.W64⟩ s w d src p next).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@MachineData.movScalar _ ⟨.W64⟩ s w d src p next) := by
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases src with
    | avx r => exact hn _ rfl rfl hall
    | mem a =>
      simp only [MachineData.movScalar] at hall ⊢
      exact memOkS_load hC hsrc hG s hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

theorem stepOKA_movss {d s} (hd : xdst d = true) (h : xsrc t S K f 4 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movss d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_ok (w := .W32) hC hd h hG s0 hs p next P Q hn hall

theorem stepOKA_movsd {d s} (hd : xdst d = true) (h : xsrc t S K f 8 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movsd d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_ok (w := .W64) hC hd h hG s0 hs p next P Q hn hall

/-- `movaps`/`movapd` into an xmm register, from an xmm register or a 16-byte constant at an
offset that is a multiple of 16 (`xsrcA`). The load checks the alignment of its address: a
misaligned one faults (`gp_unaligned`, which ends the run), and an aligned one is one read of
`[L, L + 16)`, inside the constants, with the state unchanged. -/
theorem movAligned_ok (hC : ConstsOK t base) {d : AvxDst .W128} {src : AvxRegOrMem .W128}
    (hd : xdst d = true) (hsrc : xsrcA t 16 src = true) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64) (next : MachineData → Effects)
    (P Q : MachineState → Prop)
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (next s'))
    (hall : (@AvxRegOrMem.interp _ _ ⟨.W64⟩ src s p
      (fun val s => @MachineData.setAvxLegacy _ _ ⟨.W64⟩ s d val p next true) true).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@AvxRegOrMem.interp _ _ ⟨.W64⟩ src s p
        (fun val s => @MachineData.setAvxLegacy _ _ ⟨.W64⟩ s d val p next true) true) := by
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases src with
    | avx r =>
      simp only [AvxRegOrMem.interp, MachineData.setAvxLegacy] at hall ⊢
      exact hn _ rfl rfl hall
    | mem a =>
      simp only [xsrcA, alignedConstOk] at hsrc
      split at hsrc
      · rename_i l
        split at hsrc
        · rename_i o ho
          have hk : o + 16 ≤ dataSize t := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc; exact hsrc.1
          have haddr : ((@AddrExpr.interp _ ⟨.W64⟩
              ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩
              s.regs p).zeroExtend 64 : BitVec 64) = base + .ofNat 64 o := by
            rw [← hC.1 l o ho]
            simp only [AddrExpr.interp, ConstExpr.interp!, Width.bits, BitVec.setWidth_eq,
              Int.add_zero]
            rw [BitVec.ofInt_add, ofInt_toInt64, ofInt_toInt64, Int64.toBitVec_sub,
              BitVec.add_comm]
            exact BitVec.sub_add_cancel ..
          simp only [AvxRegOrMem.interp, MachineData.loadAvx, AvxWidth.bytes, haddr] at hall ⊢
          split
          · trivial
          · rename_i hal
            simp only [hal, Bool.false_eq_true, ↓reduceIte] at hall
            obtain ⟨R, hR⟩ := hasConsts_sub hs.consts hC.2 o 16 hk
            rw [Mem.loadInt_sep _ _ 16 R _ hR (by simp [dataSize] at hk ⊢; lia) (by decide)]
              at hall ⊢
            rw [Kraken.Effects.All_require_read_access] at hall
            simp only [MachineData.setAvxLegacy] at hall ⊢
            refine safeR_require_access_of _ _ (fun sp hsp => .inl (.inl fun x h1 h2 => ?_)) _
              (hn _ rfl rfl hall)
            obtain ⟨i, hi, rfl⟩ := hsp x h1 h2
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)] at hi
            have hb := base.isLt
            have hn := hC.2
            refine ⟨o + i, by lia, ?_⟩
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            lia
        · simp at hsrc
      · simp at hsrc

theorem stepOKA_movaps {d s} (hd : xdst d = true) (h : xsrcA t 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movaps d s)) := by
  intro hC _ s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movAligned_ok hC hd h s0 hs p next P Q hn hall

theorem stepOKA_movapd {d s} (hd : xdst d = true) (h : xsrcA t 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movapd d s)) := by
  intro hC _ s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movAligned_ok hC hd h s0 hs p next P Q hn hall

theorem stepOKA_movq {d s} : StepOKA t base G r S K f (.avx .W64 .W128 (.movq d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ rfl rfl hall

/-- `movd`/`movq` into an xmm register, from a general-purpose register or a constant. -/
theorem stepOKA_movIn {n d s} (h : gsrcC t S K f s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movIn n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrcC_ok hC h hG s0 hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-- `movd`/`movq` from an xmm register into a writable general-purpose register. -/
theorem stepOKA_movOut {n d s} (hd : gdst d = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movOut n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  cases d with
  | mem a => simp [gdst] at hd
  | reg r =>
    simp only [Instr.interp, AvxOperation.interp, MachineData.set, safeR_exec,
      Kraken.Effects.All] at hall ⊢
    exact hn _ (Profile.setReg_rsp _ _ hd _) rfl hall

theorem stepOKA_cvtsi2ss {n d s} (h : gsrc s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvtsi2ss n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrc_ok h s0 p _ P Q (fun _ h => hn _ rfl rfl h) hall

theorem stepOKA_cvtsi2sd {n d s} (h : gsrc s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvtsi2sd n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrc_ok h s0 p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-! ### The integer rows that read data -/

/-- `mov` of any width into a writable register from a constant, an indexed or a stack load. -/
theorem stepOKA_movLoad {w d a} (h : movLoad t S K f w d a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.mov d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [movLoad, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hd, hm⟩ := h
  have hm : memOkS t S K f w.bytes a = true := by
    rcases hm with hm | hm <;> simp [memOkS, hm]
  cases d with
  | mem _ => simp [gdst] at hd
  | reg q =>
    simp only [Instr.interp, Operation.interp, Operand.interp, safeR_exec,
      Kraken.Effects.All] at hall ⊢
    exact memOkS_load hC hm hG s0 hs p _ P Q
      (fun _ h => hn _ (Profile.setReg_rsp _ _ hd _) rfl h) hall

/-- A store of `w` bytes into the reservation: the span lies in `InRes`, and the continuation
sees memory changed only inside the reservation. -/
theorem stackStore_ok {w : Width} {a : AddrExpr} (hw : stackWrite S f w.bytes a = true)
    (s0 : MachineData) (v : w.type) (p : Std.Rco Int64) (next : MachineData → Effects)
    (ok : Std.Rco Kraken.AddressBound → Prop) (P Q : MachineState → Prop) (hS : S ≤ maxStack)
    (hr : s0.regs.rsp.toBitVec = r - .ofNat 64 f.depth) (hs : HasStack r S K s0.dmem)
    (hn : ∀ s', s'.regs.rsp = s0.regs.rsp → Keep r S s0.dmem s'.dmem → (next s').All Q →
      SafeA ok (InResAbove r S (writeLo f)) P (next s'))
    (hall : (@MachineData.set w _ ⟨.W64⟩ s0 (.mem a) v p next).All Q) :
    SafeA ok (InResAbove r S (writeLo f)) P (@MachineData.set w _ ⟨.W64⟩ s0 (.mem a) v p next) := by
  obtain ⟨addr, m', he, hk, hsp⟩ := stack_store (K := K) hS hw s0 hr hs v p next
  rw [he] at hall ⊢
  rw [Kraken.Effects.All_require_write_access] at hall
  refine safeA_require_write_of _ _ (fun sp h => hsp sp ?_) _ (hn _ rfl hk hall)
  intro x h1 h2
  obtain ⟨i, hi, hx⟩ := h x h1 h2
  exact ⟨i, by rw [width_bytes_toNat] at hi; exact hi, hx⟩

/-- `mov %reg, disp(%rsp)` and `mov $imm, disp(%rsp)`: a store of a general-purpose register or an
immediate into the reservation. -/
theorem stepOKW_movStore {w : Width} {a : AddrExpr} {src : Operand w}
    (h : movStore S f w a src = true) :
    StepOKW r S K f (.regular .W64 w (.mov (.mem a) src)) := by
  intro s0 p next jmp ok P Q hS hr hs hn hall
  simp only [movStore, Bool.and_eq_true] at h
  obtain ⟨hw, hsrc⟩ := h
  match src, hsrc with
  | .regOrMem (.reg q), _ =>
    simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, safeA_exec,
      Kraken.Effects.All] at hall ⊢
    exact stackStore_ok hw s0 _ p next ok P Q hS hr hs hn hall
  | .imm c, _ =>
    simp only [Instr.interp, Operation.interp, Operand.interp, safeA_exec,
      Kraken.Effects.All] at hall ⊢
    exact stackStore_ok hw s0 _ p next ok P Q hS hr hs hn hall

/-- `movss`/`movsd %xmm, disp(%rsp)`: a store of the low 4 or 8 bytes of an xmm register into
the reservation. -/
theorem movScalar_store_ok {n : Width} {d : AvxDst .W128} {src : AvxRegOrMem .W128}
    (h : xstore S f n.bytes d src = true) (s0 : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (ok : Std.Rco Kraken.AddressBound → Prop)
    (P Q : MachineState → Prop) (hS : S ≤ maxStack) (hr : s0.regs.rsp.toBitVec = r - .ofNat 64 f.depth)
    (hs : HasStack r S K s0.dmem)
    (hn : ∀ s', s'.regs.rsp = s0.regs.rsp → Keep r S s0.dmem s'.dmem → (next s').All Q →
      SafeA ok (InResAbove r S (writeLo f)) P (next s'))
    (hall : (@MachineData.movScalar _ ⟨.W64⟩ s0 n d src p next).All Q) :
    SafeA ok (InResAbove r S (writeLo f)) P (@MachineData.movScalar _ ⟨.W64⟩ s0 n d src p next) := by
  cases d with
  | avx _ => cases src <;> simp [xstore] at h
  | mem a =>
    cases src with
    | mem _ => simp [xstore] at h
    | avx x =>
      simp only [xstore, Bool.and_eq_true] at h
      simp only [MachineData.movScalar] at hall ⊢
      exact stackStore_ok h.1 s0 _ p next ok P Q hS hr hs hn hall

theorem stepOKW_movss {d s} (h : xstore S f 4 d s = true) :
    StepOKW r S K f (.avx .W64 .W128 (.movss d s)) := by
  intro s0 p next jmp ok P Q hS hr hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeA_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_store_ok (n := .W32) h s0 p next ok P Q hS hr hs hn hall

theorem stepOKW_movsd {d s} (h : xstore S f 8 d s = true) :
    StepOKW r S K f (.avx .W64 .W128 (.movsd d s)) := by
  intro s0 p next jmp ok P Q hS hr hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeA_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_store_ok (n := .W64) h s0 p next ok P Q hS hr hs hn hall

/-- `lea L(%rip), %reg`: computes an address, accesses nothing, and continues. -/
theorem stepOKA_lea {w} {d : Reg w} {a : AddrExpr} (hd : Profile.wr d = true) :
    StepOKA t base G r S K f (.regular .W64 w (.lea d a)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, Operation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ (Profile.setReg_rsp _ _ hd _) rfl hall

/-! ### The dispatcher for the SSE rows -/

/-- Every admitted SSE row satisfies its `StepOKA` lemma, or, for a store, its `StepOKW`
lemma. -/
theorem sseOp_stepOKA {o : AvxOperation .W128} (h : sseOp t S K f o = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 o) ∨ StepOKW r S K f (.avx .W64 .W128 o) := by
  cases o with
  | movss d s =>
    simp only [sseOp, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .inl (stepOKA_movss h.1 h.2)) (fun h => .inr (stepOKW_movss h))
  | movsd d s =>
    simp only [sseOp, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .inl (stepOKA_movsd h.1 h.2)) (fun h => .inr (stepOKW_movsd h))
  | movaps d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movaps h.1 h.2)
  | movapd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movapd h.1 h.2)
  | movq d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movq)
  | movIn n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movIn h.2)
  | movOut n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movOut h.1.2)
  | cvtsi2ss n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvtsi2ss h.2)
  | cvtsi2sd n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvtsi2sd h.2)
  | cvttss2si n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvttss2si h.1.2 h.2)
  | cvttsd2si n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvttsd2si h.1.2 h.2)
  | addss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_addss h.2)
  | subss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_subss h.2)
  | mulss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_mulss h.2)
  | divss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_divss h.2)
  | sqrtss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_sqrtss h.2)
  | minss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_minss h.2)
  | maxss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_maxss h.2)
  | cvtss2sd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvtss2sd h.2)
  | ucomiss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_ucomiss h.2)
  | comiss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_comiss h.2)
  | addsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_addsd h.2)
  | subsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_subsd h.2)
  | mulsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_mulsd h.2)
  | divsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_divsd h.2)
  | sqrtsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_sqrtsd h.2)
  | minsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_minsd h.2)
  | maxsd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_maxsd h.2)
  | cvtsd2ss d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvtsd2ss h.2)
  | ucomisd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_ucomisd h.2)
  | comisd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_comisd h.2)
  | _ => simp [sseOp] at h

end

end AsmExtern.Profile
