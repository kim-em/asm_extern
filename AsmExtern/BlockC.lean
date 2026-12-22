/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Block
public import AsmExtern.Access.Checked

/-!
# Checked blocks

`BlockC rd wr p start exits P Q` is `Block p start exits P Q` over the checked step
(`step1C rd wr`, `AsmExtern.Access.Checked`): from a state `s` with `P s` at `start`, every
execution reaches an exit `e`, in a state `s'` with `Q e s s'`, and every data request on the way
lies in the spans, reads in `rd` or `wr` and writes in `wr`. The spans are fixed for the block, and
a checked block is a block (`BlockC.block`).

The combinators are those of `Block`: `BlockC.intro`, the exits (`BlockC.exit_label`,
`BlockC.exit_ret`, `BlockC.exit_idx`), `BlockC.apply` and `BlockC.apply_at` inside a proof of a
checked `Eventually`, `BlockC.mono` and `BlockC.seq`. `asm_exec` proves and uses checked blocks
as it does blocks.

A block that stores cannot keep memory, so the frame of a checked block is `KeepsOut wr t s`: the
stack pointer, the callee-saved registers and the direction flag of `t`, and the memory of `t` at
every address outside the write span (`Outside`). A loop that stores is `BlockC.loopMem`, which is
`Block.loop` with `KeepsOut wr` for `Keeps`. `BlockC.callSpec` turns a checked block from a
routine's entry to its `ret`s into the routine's `CallSpecC`, with the spans a function of the entry
state and the memory at the `ret` a new frame.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack

@[expose] public section

namespace AsmExtern

/-- `s` keeps the frame of `t` outside the write span `wr`: the stack pointer, the callee-saved
registers, the direction flag, and memory at every address outside `wr`, are those of `t`. -/
def KeepsOut (wr : BitVec 64 → Prop) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = t.df ∧ Outside wr t.dmem s.dmem

theorem KeepsOut.refl (wr : BitVec 64 → Prop) (t : MachineData) : KeepsOut wr t t :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Outside.refl _ _⟩

theorem KeepsOut.trans {wr : BitVec 64 → Prop} {t s u : MachineData} (h₁ : KeepsOut wr t s)
    (h₂ : KeepsOut wr s u) : KeepsOut wr t u := by
  obtain ⟨h1, ⟨a1, b1, c1, d1, e1, f1⟩, g1, i1⟩ := h₁
  obtain ⟨h2, ⟨a2, b2, c2, d2, e2, f2⟩, g2, i2⟩ := h₂
  exact ⟨h2.trans h1, ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1,
    f2.trans f1⟩, g2.trans g1, i1.trans i2⟩

/-- A block that keeps the frame keeps it outside every write span. -/
theorem Keeps.keepsOut {wr : BitVec 64 → Prop} {t s : MachineData} (h : Keeps t s) :
    KeepsOut wr t s :=
  ⟨h.1, h.2.1, h.2.2.1, fun a _ => by rw [h.2.2.2]⟩

/-- The block of `p` from `start` to `exits` over the checked step: from a state `s` with `P s`
at `start`, every execution reaches an exit `e`, in a state `s'` with `Q e s s'`, reading only in
`rd` or `wr` and writing only in `wr`. -/
structure BlockC (rd wr : BitVec 64 → Prop) (p : Program) [inst : WellFormedLayout p]
    (start : Loc) (exits : List Exit) (P : MachineData → Prop)
    (Q : Exit → MachineData → MachineData → Prop) : Prop where
  mk ::
  /-- From a state `s` with `P s` at `start`, every checked execution reaches an exit `e`, in a
  state `s'` with `Q e s s'`. -/
  run : ∀ (s : MachineData), P s →
    Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf (start.index p)⟩

namespace BlockC

variable {rd wr : BitVec 64 → Prop} {p : Program}

/-- A checked block is a block. -/
theorem block [WellFormedLayout p] {start : Loc} {exits : List Exit} {P : MachineData → Prop}
    {Q : Exit → MachineData → MachineData → Prop} (h : BlockC rd wr p start exits P Q) :
    Block p start exits P Q := ⟨fun s hs => (h.run s hs).of_checked⟩

/-- Prove a checked block from its start, at the index `k` of its start. -/
theorem intro [inst : WellFormedLayout p] {start : Loc} {exits : List Exit}
    {P : MachineData → Prop} {Q : Exit → MachineData → MachineData → Prop} {k : Nat}
    (hk : start.index p = k)
    (h : ∀ (s : MachineData), P s →
      Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
        ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf k⟩) :
    BlockC rd wr p start exits P Q := ⟨fun s hs => hk ▸ h s hs⟩

/-- At an exit label, as `Block.exit_label`. -/
theorem exit_label [inst : WellFormedLayout p] {exits : List Exit}
    {Q : Exit → MachineData → MachineData → Prop} {s s' : MachineData} {l : Kraken.Label}
    {k : Nat} (hl : Exit.label l ∈ exits) (hk : labelIdx p l = k) (hq : Q (.label l) s s') :
    Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s', (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  .done _ ⟨_, hl, by subst hk; rfl, hq⟩

/-- At a `ret` that the block does not run, as `Block.exit_ret`. -/
theorem exit_ret [inst : WellFormedLayout p] {exits : List Exit}
    {Q : Exit → MachineData → MachineData → Prop} {s s' : MachineData} {k : Nat}
    (hr : Exit.ret ∈ exits) (hk : p[k]?.map isRet = some true) (hq : Q .ret s s') :
    Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s', (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  .done _ ⟨_, hr, ⟨k, hk, rfl⟩, hq⟩

/-- At the exit at index `k`, as `Block.exit_idx`. -/
theorem exit_idx [inst : WellFormedLayout p] {exits : List Exit}
    {Q : Exit → MachineData → MachineData → Prop} {s s' : MachineData} {k : Nat}
    (hl : Exit.idx k ∈ exits) (hq : Q (.idx k) s s') :
    Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s', (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  .done _ ⟨_, hl, rfl, hq⟩

/-- Use a checked block inside a proof of a checked `Eventually`, as `Block.apply`. -/
theorem apply [inst : WellFormedLayout p] {start : Loc} {exits : List Exit}
    {P : MachineData → Prop} {Q : Exit → MachineData → MachineData → Prop}
    (h : BlockC rd wr p start exits P Q) {s : MachineData} (hP : P s) {post : MachineState → Prop}
    (hk : ∀ e ∈ exits, ∀ pc s', e.At p pc → Q e s s' →
      Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) post ⟨s', pc⟩) :
    Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) post
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf (start.index p)⟩ :=
  eventually_trans _ _ _ _ (h.run s hP) fun ⟨_, _⟩ ⟨e, he, hpc, hq⟩ => hk e he _ _ hpc hq

/-- `BlockC.apply` at an address given as the index `k` of the start, as `kstep` leaves it. -/
theorem apply_at [inst : WellFormedLayout p] {start : Loc} {exits : List Exit}
    {P : MachineData → Prop} {Q : Exit → MachineData → MachineData → Prop}
    (h : BlockC rd wr p start exits P Q) {k : Nat} (hk : start.index p = k) {s : MachineData}
    (hP : P s) {post : MachineState → Prop}
    (hc : ∀ e ∈ exits, ∀ pc s', e.At p pc → Q e s s' →
      Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) post ⟨s', pc⟩) :
    Eventually (step1C rd wr (Kraken.Layout.apply p inst.toLayout)) post
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  hk ▸ apply h hP hc

/-- A weaker postcondition and a stronger precondition. -/
theorem mono [WellFormedLayout p] {start : Loc} {exits : List Exit} {P P' : MachineData → Prop}
    {Q Q' : Exit → MachineData → MachineData → Prop} (h : BlockC rd wr p start exits P Q)
    (hP : ∀ s, P' s → P s) (hQ : ∀ e ∈ exits, ∀ s s', P' s → Q e s s' → Q' e s s') :
    BlockC rd wr p start exits P' Q' := ⟨fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨e, he, hpc, hq⟩ => ⟨e, he, hpc, hQ e he _ _ hs hq⟩)
    (h.run s (hP s hs))⟩

/-- Two checked blocks in sequence: the first ends at `mid`, where the second starts. -/
theorem seq [WellFormedLayout p] {start mid : Loc} {exits : List Exit} {P P₂ : MachineData → Prop}
    {Q₁ : Exit → MachineData → MachineData → Prop} {Q₂ : Exit → MachineData → MachineData → Prop}
    (h₁ : BlockC rd wr p start [mid.toExit] P Q₁) (h₂ : BlockC rd wr p mid exits P₂ Q₂)
    (hm : ∀ s s', P s → Q₁ mid.toExit s s' → P₂ s') :
    BlockC rd wr p start exits P (fun e s s'' => ∃ s', Q₁ mid.toExit s s' ∧ Q₂ e s' s'') :=
  ⟨fun s hs =>
  eventually_trans _ _ _ _ (h₁.run s hs) fun ⟨s', pc⟩ ⟨e, he, hpc, hq⟩ => by
    simp only [List.mem_singleton] at he
    subst he
    rw [Loc.toExit_at] at hpc
    dsimp only at hpc hq
    subst hpc
    exact eventually_weaken _ _ _ _ (fun _ ⟨e', he', hpc', hq'⟩ => ⟨e', he', hpc', s', hq, hq'⟩)
      (h₂.run s' (hm s s' hs hq))⟩

/-- A loop at `head` that may store, from one iteration: `Block.loop` with `KeepsOut wr` in
place of `Keeps`. Each iteration keeps the registers of the frame and the memory outside the
write span; on the way back `P` holds again, the measure `μ` decreases and the value `V` is
unchanged, and at an exit `e`, `Q e s' v` holds of the value `v` at the start of the iteration.
The loop keeps the frame of its entry state `s₀` outside the write span, and at an exit
`Q e s' (V s₀)` holds. What the loop writes is said by `P` (the memory that the next iteration
starts from) and `Q`. -/
theorem loopMem [inst : WellFormedLayout p] {β : Sort _} {head : Loc} {exits : List Exit}
    {P : MachineData → Prop} (μ : MachineData → Nat) (V : MachineData → β)
    (Q : Exit → MachineData → β → Prop)
    (iter : BlockC rd wr p head (head.toExit :: exits) P (fun e s s' => KeepsOut wr s s' ∧
      (e = head.toExit → P s' ∧ μ s' < μ s ∧ V s' = V s) ∧ (e ≠ head.toExit → Q e s' (V s)))) :
    BlockC rd wr p head exits P (fun e s₀ s' => KeepsOut wr s₀ s' ∧ Q e s' (V s₀)) := by
  refine ⟨fun s₀ hs => ?_⟩
  refine tailrec_loop
    (onLoop := fun a st =>
      st.pc = (Kraken.Layout.apply p inst.toLayout).addrOf (head.index p) ∧ P st.data ∧
        a = μ st.data ∧ KeepsOut wr s₀ st.data ∧ V st.data = V s₀)
    (onExit := fun _ st => Block.Post p exits
      (fun e s₀ s' => KeepsOut wr s₀ s' ∧ Q e s' (V s₀)) s₀ st)
    (· < ·) Nat.lt_wfRel.wf (μ s₀) ⟨rfl, hs, rfl, KeepsOut.refl wr s₀, rfl⟩ ?_ (fun _ h => h)
  rintro a ⟨s, pc⟩ ⟨hpc, hP, rfl, hk, hV⟩
  dsimp only at hpc hP hk hV
  subst hpc
  refine eventually_weaken _ _ _ _ ?_ (iter.run s hP)
  rintro ⟨s', pc'⟩ ⟨e, he, hpc', hk', hL, hX⟩
  dsimp only at hpc' hk' hL hX
  by_cases hh : e = head.toExit
  · subst hh
    obtain ⟨hP', hμ, hV'⟩ := hL rfl
    exact .loop _ ⟨(Loc.toExit_at _ _).1 hpc', hP', rfl, hk.trans hk', hV'.trans hV⟩ hμ
      (fun _ h => h)
  · have he' : e ∈ exits := by
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd rfl hh
      · exact he
    exact .break ⟨e, he', hpc', hk.trans hk', hV ▸ hX hh⟩

/-- A routine's `CallSpecC` from a checked block from its entry, started in the entry state `t`,
to its `ret`s, with the spans of `t`. At the `ret` the block keeps the registers of the frame,
memory holds the return cell, the reservation and a new frame `R' t`, and `G` holds of the
result registers. The `ret` reads the return slot, which must lie in the spans (`hslot`); it
returns with the calling convention's postcondition for the new frame. -/
theorem callSpec {entry : Kraken.Label} {d : Nat} {ra : Int64}
    {spans : MachineData → (BitVec 64 → Prop) × (BitVec 64 → Prop)} {Pre : MachineData → Prop}
    {R' : MachineData → Mem 64 → Prop} {G : MachineData → MachineData → Prop} {k : Nat}
    (hk : p.findIdx? (·.isLabel entry) = some k) [inst : WellFormedLayout p]
    (h : ∀ t, Pre t → BlockC (spans t).1 (spans t).2 p entry [.ret] (· = t)
      (fun _ t s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = t.df ∧
        (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ R' t)) ∧
        ∀ s', s'.regs.rax = s.regs.rax → s'.regs.rdx = s.regs.rdx → s'.zmms = s.zmms → G t s'))
    (hdf : ∀ t, Pre t → t.df = false)
    (hslot : ∀ t, Pre t → ∀ i < 8, (spans t).1 (t.regs.rsp.toBitVec + .ofNat 64 i) ∨
      (spans t).2 (t.regs.rsp.toBitVec + .ofNat 64 i))
    (hmem : entry ∈ Kraken.Program.labels p) :
    CallSpecC p entry ra spans Pre
      (fun t s => Kraken.X64.SysV.Ret d (R' t) ra t s ∧ G t s) hmem := by
  intro t ht
  have he : (p.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hmem) =
      (Kraken.Layout.apply p inst.toLayout).addrOf k := by
    simp [Kraken.label?_eq_some_addrOf hk]
  have hidx : (Loc.label entry).index p = k := by simp [Loc.index, labelIdx, hk]
  have h' := (h t ht).run t rfl
  rw [hidx] at h'
  rw [he]
  refine eventually_trans _ _ _ _ h' ?_
  rintro ⟨s, pc⟩ ⟨e, he, hpc, hsp, hsaved, hdf', hm, hG⟩
  simp only [List.mem_singleton] at he
  subst he
  obtain ⟨j, hj, hpc⟩ := hpc
  dsimp only at hpc hsp hsaved hdf' hm hG
  subst hpc
  obtain ⟨dir, hd, hr⟩ : ∃ dir, p[j]? = some dir ∧ isRet dir = true := by
    cases h : p[j]? with
    | none => simp [h] at hj
    | some dir => simp [h] at hj; exact ⟨dir, rfl, hj⟩
  obtain ⟨asz, w, rfl⟩ := Block.isRet_eq_true hr
  have hm' : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve d t.regs.rsp.toBitVec ⋆ R' t) := by rw [hsp]; exact hm
  refine .step _ _ ?_ fun _ h => h
  unfold step1C
  rw [Profile.step_eq_tree hd]
  simp only [Profile.tree, Instr.interp, Operation.interp, checked_exec]
  have hg : s.regs.get64 Reg64.rsp = s.regs.rsp.toBitVec := rfl
  rw [hg, checked_load (Mem.loadInt_sep _ _ _ _ _ hm' (Int.toBytes_length _ _) (by decide))]
  refine ⟨fun i hi => by rw [hsp]; exact hslot t ht i hi, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
  refine .done _ ⟨?_, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 _) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp [Reg64s.set64, hsp]
  · simp [hdf', hdf t ht]
  all_goals try (simp only [Reg64s.set64]; assumption)
  · show (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ R' t)) s.dmem
    have h := Owned.intro hm' (Int.toBytes_length _ _)
    rw [hsp] at h
    exact h
  · exact hG _ rfl rfl rfl

end BlockC

end AsmExtern
