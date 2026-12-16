/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.ReadRows
import all Kraken.Separation
import all Kraken.Mem

/-!
# The access rule for the rows that move `rsp`

`pushq %reg`, `popq %reg`, and `subq`/`addq` of an immediate to `rsp` (`Profile.rspDelta`), from
frame `f` to the frame `g` that `Profile.adjust` gives. One `StepOKM` lemma for each: in a state
whose `rsp` is `r - f.depth` and whose memory holds the stack, the row reads only the reservation
above `r - readLo f` (a `pop`, the 8 bytes at `rsp`), writes only the reservation above
`r - writeLo f` (a `push`, the 8 bytes below `rsp`), changes memory only inside the reservation
(`Keep`), and continues at `next` with `rsp = r - g.depth`. `Profile.adjust` keeps `g.depth` inside
the reservation, so `rsp` never leaves `[r - S, r]`.
-/

open Kraken (Labels label!)
open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace AsmExtern.Profile

/-- The form of a row that moves `rsp` from frame `f` to frame `g`: in a state meeting `Env` in
frame `f`, if each call of `next` with `rsp = r - g.depth` and memory changed only inside the
reservation is `SafeA P` (reads as `ReadOKS` allows in frame `f`, writes inside the reservation
above `r - writeLo f`), then so is the instruction's tree. -/
def StepOKM [Labels] (t : Program) (base : BitVec 64) (G : Prop) (r : BitVec 64) (S K : Nat)
    (f g : Frame) (i : Instr) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P Q : MachineState → Prop),
    Env t base r S K f s →
    (∀ s', s'.regs.rsp.toBitVec = r - .ofNat 64 g.depth → Keep r S s.dmem s'.dmem →
      (next s').All Q →
      SafeA (ReadOKS base (dataSize t) G s.dmem r S K f) (InResAbove r S (writeLo f)) P
        (next s')) →
    (i.interp s p next jmp).All Q →
    SafeA (ReadOKS base (dataSize t) G s.dmem r S K f) (InResAbove r S (writeLo f)) P
      (i.interp s p next jmp)

/-- The closed tree of a `StepOKM` instruction: its successful leaves satisfy `Q`, have
`rsp = r - g.depth`, change memory only inside the reservation, and are at the next
instruction. -/
theorem StepOKM.safe_tree [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {S K : Nat} {f g : Frame} {i : Instr} (h : StepOKM t base G r S K f g i) (s : MachineData)
    (p : Std.Rco Int64) (hs : Env t base r S K f s) (Q : MachineState → Prop)
    (hall : (Profile.tree i s p).All Q) :
    SafeA (ReadOKS base (dataSize t) G s.dmem r S K f) (InResAbove r S (writeLo f))
      (fun st => Q st ∧ st.data.regs.rsp.toBitVec = r - .ofNat 64 g.depth ∧
        Keep r S s.dmem st.data.dmem ∧ st.pc = p.upper)
      (Profile.tree i s p) :=
  h s p _ _ _ Q hs (fun _ h1 h2 hq => ⟨hq, h1, h2, rfl⟩) hall

/-! ### Accesses at a fixed offset from the entry `rsp` -/

/-- An `n`-byte span at entry offset `o`, inside the reservation and at or above `r - lo`. -/
theorem inResAbove_of_offset {r addr : BitVec 64} {S lo n : Nat} {o : Int}
    (ha : addr = r + BitVec.ofInt 64 o) (h1 : -(S : Int) ≤ o) (h2 : -(lo : Int) ≤ o)
    (h3 : o + n ≤ 0) (hS : S ≤ maxStack) (sp : Std.Rco Kraken.AddressBound)
    (hsp : SpanOf addr n sp) : InResAbove r S lo sp := by
  unfold maxStack at hS
  have hoff := stack_offset r o (min S lo) (by lia)
  exact inConsts_of_offset (ha.trans hoff) (by lia) (by lia) sp hsp

/-- A load of 8 bytes at entry offset `o` inside the reservation succeeds. -/
theorem load_res {r : BitVec 64} {S K : Nat} {m : Mem 64} (hs : HasStack r S K m) {o : Int}
    (hS : S ≤ maxStack) (h1 : -(S : Int) ≤ o) (h3 : o + 8 ≤ 0) :
    ∃ v, Mem.loadInt m (r + BitVec.ofInt 64 o) 8 = some v := by
  unfold maxStack at hS
  obtain ⟨X, hX⟩ := hs
  rw [stack_offset r o S (by lia)]
  exact loadInt_owned hX (by lia) ((S : Int) + o).toNat 8 (by lia) (by lia)

/-- A store of 8 bytes at entry offset `o` inside the reservation keeps `Keep`. -/
theorem store_res_keep {r : BitVec 64} {S : Nat} {m : Mem 64} {o : Int} (hS : S ≤ maxStack)
    (h1 : -(S : Int) ≤ o) (h3 : o + 8 ≤ 0) (v : Int) :
    Keep r S m (Mem.storeInt m (r + BitVec.ofInt 64 o) 8 v) := by
  unfold maxStack at hS
  intro Y hY
  rw [stack_offset r o S (by lia)]
  exact storeInt_owned (j := ((S : Int) + o).toNat) (n := 8) hY (by lia) (by lia) v

theorem spanOf_of_require {addr : BitVec 64} {sp : Std.Rco Kraken.AddressBound}
    (h : ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val →
      ∃ i < (UInt64.ofNat Width.W64.bytes).toNat, (addr.toNat + i) % 2 ^ 64 = a) :
    SpanOf addr 8 sp := fun a h1 h2 => by
  obtain ⟨i, hi, hx⟩ := h a h1 h2
  exact ⟨i, by simpa using hi, hx⟩

/-- `rsp` after a move by a multiple of the depth. -/
theorem rsp_down (r : BitVec 64) (n c : Nat) :
    r - .ofNat 64 n - .ofNat 64 c = r - .ofNat 64 (n + c) := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 n = x
  generalize BitVec.ofNat 64 c = y
  bv_omega

theorem rsp_up (r : BitVec 64) (n c : Nat) (h : c ≤ n) :
    r - .ofNat 64 n + .ofNat 64 c = r - .ofNat 64 (n - c) := by
  have : BitVec.ofNat 64 n = .ofNat 64 (n - c) + .ofNat 64 c := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [this]
  generalize BitVec.ofNat 64 (n - c) = x
  generalize BitVec.ofNat 64 c = y
  bv_omega

theorem rsp_set64 (regs : Reg64s) (v : BitVec 64) : (regs.set64 .rsp v).rsp.toBitVec = v := by
  simp [Reg64s.set64]

theorem rsp_offset (r : BitVec 64) (n : Nat) :
    r - .ofNat 64 n = r + BitVec.ofInt 64 (-(n : Int)) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]

/-- The new `rsp` after a move by `c` from `r - f.depth`, in the frame `adjust` gives. -/
theorem rsp_adjust {S : Nat} {f g : Frame} {c : Int} (h : adjust S f c = some g)
    (r : BitVec 64) : r - .ofNat 64 f.depth - BitVec.ofInt 64 c = r - .ofNat 64 g.depth := by
  unfold adjust at h
  split at h
  · split at h
    · cases h
      have : BitVec.ofInt 64 c = .ofNat 64 c.toNat := by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by lia)]
      rw [this, rsp_down]
    · cases h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have : BitVec.ofInt 64 c = -.ofNat 64 c.natAbs := by
        rw [← BitVec.ofInt_natCast, Int.ofNat_natAbs_of_nonpos (by lia), BitVec.ofInt_neg,
          BitVec.neg_neg]
      rw [this, BitVec.sub_neg, rsp_up _ _ _ hc.2]
    · cases h

theorem get64_rsp (regs : Reg64s) : (regs.rsp.toBitVec.drop 0).take 64 = regs.rsp.toBitVec := by
  simp only [BitVec.take, BitVec.drop]
  ext i hi
  simp

/-! ### The rows -/

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64} {S K : Nat}

/-- `pushq %reg`: one write of the 8 bytes below `rsp`, then `next` with `rsp` 8 lower. -/
theorem stepOKM_push {q : Reg .W64} {f : Frame} (hd : f.depth + 8 ≤ S) :
    StepOKM t base G r S K f ⟨f.depth + 8, false⟩
      (.regular .W64 .W64 (.push (.regOrMem (.reg q)))) := by
  intro s p next jmp P Q hs hn hall
  have hS := hs.hS
  have hrsp : s.regs.get64 .rsp - Width.W64.bytesv = r + BitVec.ofInt 64 (-((f.depth + 8 : Nat) : Int)) := by
    rw [← rsp_offset, ← rsp_down]
    simp only [Reg64s.get64, Width.bytesv, Width.bytes]
    rw [hs.rsp]
  obtain ⟨u, hu⟩ := load_res hs.stack hS (o := -((f.depth + 8 : Nat) : Int)) (by lia) (by lia)
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.store,
    safeA_exec, Kraken.Effects.All] at hall ⊢
  rw [hrsp] at hall ⊢
  have hb : Width.W64.bytes = 8 := rfl
  simp only [hb, hu] at hall ⊢
  rw [Kraken.Effects.All_require_write_access] at hall
  refine safeA_require_write_of _ _ (fun sp h => ?_) _ ?_
  · exact inResAbove_of_offset rfl (by lia) (by unfold writeLo; lia) (by lia) hS sp
      (spanOf_of_require h)
  · refine hn _ ?_ (store_res_keep hS (by lia) (by lia) _) hall
    rw [rsp_set64, rsp_offset]

/-- `popq %reg`: one read of the 8 bytes at `rsp`, then `next` with `rsp` 8 higher. -/
theorem stepOKM_pop {q : Reg .W64} (hq : Profile.wr q = true) {f : Frame} (h8 : 8 ≤ f.depth) :
    StepOKM t base G r S K f ⟨f.depth - 8, true⟩ (.regular .W64 .W64 (.pop (.reg q))) := by
  intro s p next jmp P Q hs hn hall
  have hS := hs.hS
  have hdS := hs.hd
  have hrsp : s.regs.get64 .rsp = r + BitVec.ofInt 64 (-(f.depth : Int)) := by
    rw [← rsp_offset, ← hs.rsp]; rfl
  obtain ⟨u, hu⟩ := load_res hs.stack hS (o := -(f.depth : Int)) (by lia) (by lia)
  simp only [Instr.interp, Operation.interp, MachineData.load, MachineData.set, safeA_exec,
    Kraken.Effects.All] at hall ⊢
  rw [hrsp] at hall ⊢
  have hb : Width.W64.bytes = 8 := rfl
  simp only [hb, hu] at hall ⊢
  rw [Kraken.Effects.All_require_read_access] at hall
  refine safeA_require_read_of _ _ (fun sp h => ?_) _ ?_
  · exact .inr (.inl (inResAbove_of_offset rfl (by lia) (by unfold readLo; split <;> lia)
      (by lia) hS sp (spanOf_of_require h)))
  · refine hn _ ?_ (Keep.refl _ _ _) hall
    rw [MachineData.setReg, rsp_set q hq, rsp_set64, ← rsp_offset, rsp_up _ _ _ h8]

/-- `subq $i, %rsp`: no data access, then `next` with `rsp` lowered by `i`. -/
theorem stepOKM_sub {i : Int64} {f g : Frame} (hg : adjust S f i.toInt = some g) :
    StepOKM t base G r S K f g
      (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 i)))) := by
  intro s p next jmp P Q hs hn hall
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    safeA_exec, Kraken.Effects.All] at hall ⊢
  refine hn _ ?_ (Keep.refl _ _ _) hall
  rw [← rsp_adjust hg, ← hs.rsp]
  simp [MachineData.setReg, Reg64s.set, Reg64s.get, Reg64s.set64, Reg64s.get64,
    ConstExpr.interp!, BitVec.truncate, Reg.base, Reg.offset]
  exact get64_rsp s.regs

/-- `addq $i, %rsp`: no data access, then `next` with `rsp` raised by `i`. -/
theorem stepOKM_add {i : Int64} {f g : Frame} (hg : adjust S f (-i.toInt) = some g) :
    StepOKM t base G r S K f g
      (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 i)))) := by
  intro s p next jmp P Q hs hn hall
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    safeA_exec, Kraken.Effects.All] at hall ⊢
  refine hn _ ?_ (Keep.refl _ _ _) hall
  rw [← rsp_adjust hg, ← hs.rsp, BitVec.ofInt_neg, BitVec.sub_neg]
  simp [MachineData.setReg, Reg64s.set, Reg64s.get, Reg64s.set64, Reg64s.get64,
    ConstExpr.interp!, BitVec.truncate, Reg.base, Reg.offset]
  rw [get64_rsp, BitVec.add_comm]

/-- Every row that moves `rsp` satisfies `StepOKM`, into the frame `adjust` gives. -/
theorem stepOKM_of_rspDelta {i : Instr} {f g : Frame} {c : Int} (hc : rspDelta i = some c)
    (hg : adjust S f c = some g) : StepOKM t base G r S K f g i := by
  unfold rspDelta at hc
  split at hc
  · split at hc
    · cases hc
      unfold adjust at hg
      simp only [show (0 : Int) < 8 from by decide, ↓reduceIte] at hg
      split at hg
      · cases hg; exact stepOKM_push (by simp_all)
      · cases hg
    · cases hc
  · rename_i q
    split at hc
    · rename_i hq
      cases hc
      unfold adjust at hg
      simp only [show ¬ ((0 : Int) < -8) from by decide, ↓reduceIte,
        show ((-8 : Int) < 0) = True from by decide] at hg
      split at hg
      · rename_i h8
        cases hg
        exact stepOKM_pop hq (by simp at h8; lia)
      · cases hg
    · cases hc
  · split at hc
    · cases hc; exact stepOKM_sub hg
    · cases hc
  · split at hc
    · cases hc; exact stepOKM_add hg
    · cases hc
  · cases hc

end

end AsmExtern.Profile
