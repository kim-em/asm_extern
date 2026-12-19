/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import Kraken.X64.Sep

/-!
# Block specs

A *block* is a single-entry region of a program: it starts at a label, and every execution from
there reaches one of a list of exits. An exit is a label, or a `ret` that the block reaches but
does not run (`Exit.ret`). `Block p start exits P Q` says that, started at `start` in a state `s`
with `P s`, every execution of `p` reaches an exit `e` in a state `s'` with `Q e s s'`. It is a
Hoare triple over Kraken's `Eventually` (total correctness, with undefined values chosen
demonically), so a block is proved once and then used, without being executed again, wherever
control reaches its start.

The usual postcondition says which registers the block writes, as a function of the values it
reads, and that nothing else changes: `Writes s s' regs` (the vector registers, the direction
flag and memory are those of `s`; the flags are unspecified unless `Q` says more). A
postcondition that only needs the calling convention's frame uses `Keeps s s'`: the stack
pointer, the callee-saved registers, the direction flag and memory are those of `s`. `Keeps` is
reflexive and transitive, so composed blocks do not prove the saved registers again, and
`Block.callSpec` turns a block from a routine's entry to its `ret`s, with `Keeps` and the result,
into the routine's `CallSpec`.

For example, a block that leaves the larger of `rdi` and `rsi` in `rax` and ends at the label
`max_done` is

```
Block prog "max" ["max_done"] (fun _ => True)
  (fun _ s s' => Writes s s' { s.regs with rax := if s.regs.rdi < s.regs.rsi then s.regs.rsi
                                                   else s.regs.rdi })
```

The layout of the program is an instance argument of `Block` (`[WellFormedLayout p]`), so that
pre- and postconditions can mention it (the constants, `Consts p`), and a block spec is stated
for every layout (`theorem blk [WellFormedLayout p] : Block p …`). The statements use the
executable in the form that `kstep` leaves, `Kraken.Layout.apply p inst.toLayout`, and the
postcondition `Block.Post p exits Q s`, so that the exit lemmas (`Block.exit_label`,
`Block.exit_ret`) apply to the goals that `kstep` leaves.

`asm_exec` proves a `Block` goal by running the region from `start` to its exits, and, given
block specs (`asm_exec using blk₁, blk₂`), applies each spec where control reaches its start
instead of running the region. The lemmas below compose blocks by hand: in sequence
(`Block.seq`), with a weaker postcondition (`Block.mono`), as a loop from one iteration
(`Block.loop`, over Kraken's `tailrec_loop`), and inside an `Eventually` proof (`Block.apply`).
-/

open Kraken (WellFormedLayout)
open Kraken.X64.Stack

@[expose] public section

namespace AsmExtern

/-- The index of the label `l` in `p`, or `p.length` if `p` has no such label. -/
def labelIdx (p : Program) (l : Kraken.Label) : Nat := (p.findIdx? (·.isLabel l)).getD p.length

/-- Whether the directive is a `ret`. -/
def isRet : Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

/-- Where a block starts: at a label, or at the directive of index `k` (so that code can be split
anywhere, without labels added to it). -/
inductive Loc where
  | label (l : Kraken.Label)
  | idx (k : Nat)
  deriving DecidableEq, Repr

instance : Coe Kraken.Label Loc := ⟨.label⟩

/-- The index of the directive at `l`. -/
def Loc.index (p : Program) : Loc → Nat
  | .label l => labelIdx p l
  | .idx k => k

/-- Where a block ends: at a label, at the directive of index `k`, or at a `ret` that the block
reaches and does not run. -/
inductive Exit where
  | label (l : Kraken.Label)
  | idx (k : Nat)
  | ret
  deriving DecidableEq, Repr

instance : Coe Kraken.Label Exit := ⟨.label⟩

/-- The exit at a start: the next block starts where this one ends. -/
def Loc.toExit : Loc → Exit
  | .label l => .label l
  | .idx k => .idx k

instance : Coe Loc Exit := ⟨Loc.toExit⟩

/-- The program counter `pc` is at the exit `e`: at its label or index, or at a `ret`. -/
def Exit.At (p : Program) [inst : WellFormedLayout p] (e : Exit) (pc : Int64) : Prop :=
  match e with
  | .label l => pc = (Kraken.Layout.apply p inst.toLayout).addrOf (labelIdx p l)
  | .idx k => pc = (Kraken.Layout.apply p inst.toLayout).addrOf k
  | .ret => ∃ k, p[k]?.map isRet = some true ∧
      pc = (Kraken.Layout.apply p inst.toLayout).addrOf k

theorem Loc.toExit_at {p : Program} [inst : WellFormedLayout p] (l : Loc) (pc : Int64) :
    l.toExit.At p pc ↔ pc = (Kraken.Layout.apply p inst.toLayout).addrOf (l.index p) := by
  cases l <;> rfl

/-- `s'` is `s` with the general-purpose registers `regs`, and some flags: the vector registers
(unless `zmms` is given), the direction flag and memory are those of `s`. -/
def Writes (s s' : MachineData) (regs : Reg64s) (zmms : RegZmms := s.zmms) : Prop :=
  s'.regs = regs ∧ s'.zmms = zmms ∧ s'.df = s.df ∧ s'.dmem = s.dmem

/-- `s` keeps the frame of `t` under the System V calling convention: the stack pointer, the
callee-saved registers (`rbx`, `rbp`, `r12`–`r15`), the direction flag and memory are those of
`t`. -/
def Keeps (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = t.df ∧ s.dmem = t.dmem

theorem Keeps.refl (t : MachineData) : Keeps t t :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem Keeps.trans {t s u : MachineData} (h₁ : Keeps t s) (h₂ : Keeps s u) : Keeps t u := by
  obtain ⟨h1, ⟨a1, b1, c1, d1, e1, f1⟩, g1, i1⟩ := h₁
  obtain ⟨h2, ⟨a2, b2, c2, d2, e2, f2⟩, g2, i2⟩ := h₂
  exact ⟨h2.trans h1, ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1,
    f2.trans f1⟩, g2.trans g1, i2.trans i1⟩

/-- A block that writes registers other than the frame keeps the frame. -/
theorem Writes.keeps {s s' : MachineData} {regs : Reg64s} {zmms : RegZmms}
    (h : Writes s s' regs zmms) (hsp : regs.rsp = s.regs.rsp := by rfl)
    (hsaved : regs.rbx = s.regs.rbx ∧ regs.rbp = s.regs.rbp ∧ regs.r12 = s.regs.r12 ∧
      regs.r13 = s.regs.r13 ∧ regs.r14 = s.regs.r14 ∧ regs.r15 = s.regs.r15 := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Keeps s s' := by
  obtain ⟨hr, -, hdf, hm⟩ := h
  obtain ⟨a, b, c, d, e, f⟩ := hsaved
  subst hr
  exact ⟨hsp, ⟨a, b, c, d, e, f⟩, hdf, hm⟩

/-- The postcondition of a block from `s`: an exit `e` of `exits`, in a state `s'` with
`Q e s s'`. -/
def Block.Post (p : Program) [WellFormedLayout p] (exits : List Exit)
    (Q : Exit → MachineData → MachineData → Prop) (s : MachineData) : MachineState → Prop :=
  fun st => ∃ e ∈ exits, e.At p st.pc ∧ Q e s st.data

/-- The block of `p` from `start` (a label or an index) to `exits`, for the layout `inst`: from a
state `s` with `P s` at `start`, every execution reaches an exit `e`, in a state `s'` with
`Q e s s'`. -/
structure Block (p : Program) [inst : WellFormedLayout p] (start : Loc) (exits : List Exit)
    (P : MachineData → Prop) (Q : Exit → MachineData → MachineData → Prop) : Prop where
  mk ::
  /-- From a state `s` with `P s` at `start`, every execution reaches an exit `e`, in a state `s'`
  with `Q e s s'`. -/
  run : ∀ (s : MachineData), P s →
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf (start.index p)⟩

/-- The state that `Writes s s' regs zmms` describes: `s'` with the registers written, and the
direction flag and memory of `s`. -/
theorem Writes.eq {s s' : MachineData} {regs : Reg64s} {zmms : RegZmms}
    (h : Writes s s' regs zmms) : s' = ⟨regs, zmms, s'.status, s.df, s.dmem⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases s'
  simp_all

theorem Exit.at_label {p : Program} [inst : WellFormedLayout p] {l : Kraken.Label} {pc : Int64}
    {k : Nat} (h : (Exit.label l).At p pc) (hk : labelIdx p l = k) :
    pc = (Kraken.Layout.apply p inst.toLayout).addrOf k := hk ▸ h

theorem Exit.at_idx {p : Program} [inst : WellFormedLayout p] {k : Nat} {pc : Int64}
    (h : (Exit.idx k).At p pc) : pc = (Kraken.Layout.apply p inst.toLayout).addrOf k := h

/-- The indices of the `ret`s of `p`. -/
def Block.rets (p : Program) : List Nat :=
  (List.range p.length).filter fun k => p[k]?.map isRet == some true

/-- A `ret` of `p` is one of the `ret`s `rs` (a literal list, by `rfl`). -/
theorem Block.mem_rets {p : Program} {rs : List Nat} (hrs : Block.rets p = rs) {k : Nat}
    (hk : p[k]?.map isRet = some true) : k ∈ rs := by
  subst hrs
  have hlt : k < p.length := by
    cases h : p[k]? with
    | none => simp [h] at hk
    | some _ => exact (List.getElem?_eq_some_iff.1 h).1
  rw [List.getElem?_eq_getElem hlt] at hk
  simpa [Block.rets, hlt] using hk

namespace Block

variable {p : Program}

/-- Prove a block from its start, at the index `k` of its start. -/
theorem intro [inst : WellFormedLayout p] {start : Loc} {exits : List Exit} {P : MachineData → Prop}
    {Q : Exit → MachineData → MachineData → Prop} {k : Nat} (hk : start.index p = k)
    (h : ∀ (s : MachineData), P s →
      Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
        ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf k⟩) :
    Block p start exits P Q := ⟨fun s hs => hk ▸ h s hs⟩

/-- At an exit label: the block's postcondition holds there. In the form `kstep` leaves, with
the label's index `k`. -/
theorem exit_label [inst : WellFormedLayout p] {exits : List Exit} {Q : Exit → MachineData → MachineData → Prop}
    {s s' : MachineData} {l : Kraken.Label} {k : Nat} (hl : Exit.label l ∈ exits)
    (hk : labelIdx p l = k) (hq : Q (.label l) s s') :
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s', (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  .done _ ⟨_, hl, by subst hk; rfl, hq⟩

/-- At a `ret` (index `k`), which the block does not run: the block's postcondition holds
there. -/
theorem exit_ret [inst : WellFormedLayout p] {exits : List Exit} {Q : Exit → MachineData → MachineData → Prop}
    {s s' : MachineData} {k : Nat} (hr : Exit.ret ∈ exits) (hk : p[k]?.map isRet = some true)
    (hq : Q .ret s s') :
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s', (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  .done _ ⟨_, hr, ⟨k, hk, rfl⟩, hq⟩

/-- At the exit at index `k`: the block's postcondition holds there. -/
theorem exit_idx [inst : WellFormedLayout p] {exits : List Exit}
    {Q : Exit → MachineData → MachineData → Prop} {s s' : MachineData} {k : Nat}
    (hl : Exit.idx k ∈ exits) (hq : Q (.idx k) s s') :
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) (Block.Post p exits Q s)
      ⟨s', (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  .done _ ⟨_, hl, rfl, hq⟩

/-- Use a block inside a proof of `Eventually`: at the block's start, it suffices to continue
from each of its exits. -/
theorem apply [inst : WellFormedLayout p] {start : Loc} {exits : List Exit}
    {P : MachineData → Prop} {Q : Exit → MachineData → MachineData → Prop}
    (h : Block p start exits P Q) {s : MachineData} (hP : P s) {post : MachineState → Prop}
    (hk : ∀ e ∈ exits, ∀ pc s', e.At p pc → Q e s s' →
      Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) post ⟨s', pc⟩) :
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) post
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf (start.index p)⟩ :=
  eventually_trans _ _ _ _ (h.run s hP) fun ⟨_, _⟩ ⟨e, he, hpc, hq⟩ => hk e he _ _ hpc hq

/-- `Block.apply` at an address given as the index `k` of the start, as `kstep` leaves it. -/
theorem apply_at [inst : WellFormedLayout p] {start : Loc} {exits : List Exit}
    {P : MachineData → Prop} {Q : Exit → MachineData → MachineData → Prop}
    (h : Block p start exits P Q) {k : Nat} (hk : start.index p = k) {s : MachineData}
    (hP : P s) {post : MachineState → Prop}
    (hc : ∀ e ∈ exits, ∀ pc s', e.At p pc → Q e s s' →
      Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) post ⟨s', pc⟩) :
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout)) post
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ :=
  hk ▸ apply h hP hc

theorem cont_cons {F : Exit → Prop} {e : Exit} {es : List Exit} (h : F e) (hs : ∀ x ∈ es, F x) :
    ∀ x ∈ e :: es, F x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact hs x hx

theorem cont_nil {F : Exit → Prop} : ∀ x ∈ ([] : List Exit), F x := by simp

/-- A weaker postcondition and a stronger precondition. -/
theorem mono [WellFormedLayout p] {start : Loc} {exits : List Exit} {P P' : MachineData → Prop}
    {Q Q' : Exit → MachineData → MachineData → Prop} (h : Block p start exits P Q)
    (hP : ∀ s, P' s → P s) (hQ : ∀ e ∈ exits, ∀ s s', P' s → Q e s s' → Q' e s s') :
    Block p start exits P' Q' := ⟨fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨e, he, hpc, hq⟩ => ⟨e, he, hpc, hQ e he _ _ hs hq⟩)
    (h.run s (hP s hs))⟩

/-- Two blocks in sequence: the first ends at `mid`, where the second starts. -/
theorem seq [WellFormedLayout p] {start mid : Loc} {exits : List Exit} {P P₂ : MachineData → Prop}
    {Q₁ : Exit → MachineData → MachineData → Prop} {Q₂ : Exit → MachineData → MachineData → Prop}
    (h₁ : Block p start [mid.toExit] P Q₁) (h₂ : Block p mid exits P₂ Q₂)
    (hm : ∀ s s', P s → Q₁ mid.toExit s s' → P₂ s') :
    Block p start exits P (fun e s s'' => ∃ s', Q₁ mid.toExit s s' ∧ Q₂ e s' s'') :=
  ⟨fun s hs =>
  eventually_trans _ _ _ _ (h₁.run s hs) fun ⟨s', pc⟩ ⟨e, he, hpc, hq⟩ => by
    simp only [List.mem_singleton] at he
    subst he
    rw [Loc.toExit_at] at hpc
    dsimp only at hpc hq
    subst hpc
    exact eventually_weaken _ _ _ _ (fun _ ⟨e', he', hpc', hq'⟩ => ⟨e', he', hpc', s', hq, hq'⟩)
      (h₂.run s' (hm s s' hs hq))⟩

/-- A loop at `head`, from one iteration: a block from `head` back to `head` or out to an exit,
that keeps the frame (`Keeps`). On the way back the precondition `P` holds again, the measure `μ`
decreases, and the value `V` is unchanged; at an exit `e`, `Q e s' v` holds of the value `v` at
the start of the iteration. The loop keeps the frame of its entry state `s₀`, and at an exit
`Q e s' (V s₀)` holds. `P` says what each iteration needs, such as the objects it reads (their
facts are about memory that the loop keeps, as `Keeps` says), and `V` what the loop computes: an
invariant needs neither the entry state nor its memory. -/
theorem loop [inst : WellFormedLayout p] {β : Sort _} {head : Loc} {exits : List Exit}
    {P : MachineData → Prop} (μ : MachineData → Nat) (V : MachineData → β)
    (Q : Exit → MachineData → β → Prop)
    (iter : Block p head (head.toExit :: exits) P (fun e s s' => Keeps s s' ∧
      (e = head.toExit → P s' ∧ μ s' < μ s ∧ V s' = V s) ∧ (e ≠ head.toExit → Q e s' (V s)))) :
    Block p head exits P (fun e s₀ s' => Keeps s₀ s' ∧ Q e s' (V s₀)) := by
  refine ⟨fun s₀ hs => ?_⟩
  refine tailrec_loop
    (onLoop := fun a st =>
      st.pc = (Kraken.Layout.apply p inst.toLayout).addrOf (head.index p) ∧ P st.data ∧
        a = μ st.data ∧ Keeps s₀ st.data ∧ V st.data = V s₀)
    (onExit := fun _ st => Block.Post p exits
      (fun e s₀ s' => Keeps s₀ s' ∧ Q e s' (V s₀)) s₀ st)
    (· < ·) Nat.lt_wfRel.wf (μ s₀) ⟨rfl, hs, rfl, Keeps.refl s₀, rfl⟩ ?_ (fun _ h => h)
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

theorem isRet_eq_true {d : Directive} (h : isRet d = true) :
    ∃ asz w, d = .instr (.regular asz w .ret) := by
  unfold isRet at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- At a `ret` (index `k`) of a routine called under System V, in a state `s` that keeps the
frame of the entry state `t`: the `ret` returns to `ra` with the calling convention's
postcondition, and `G` of the state after it, for a `G` that holds of every state with the result
registers (`rax`, `rdx` and the vector registers) of `s`. -/
theorem ret_call [inst : WellFormedLayout p] {k : Nat} {d : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} {G : MachineData → Prop}
    (hk : p[k]?.map isRet = some true) (hcall : Kraken.X64.SysV.Call d R ra t)
    (hkeep : Keeps t s)
    (hG : ∀ s', s'.regs.rax = s.regs.rax → s'.regs.rdx = s.regs.rdx → s'.zmms = s.zmms → G s') :
    Eventually (step1 (Kraken.Layout.apply p inst.toLayout))
      (fun st => st.pc = ra ∧ Kraken.X64.SysV.Ret d R ra t st.data ∧ G st.data)
      ⟨s, (Kraken.Layout.apply p inst.toLayout).addrOf k⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨hsp, hsaved, hdf', hmem'⟩ := hkeep
  obtain ⟨dir, hd, hr⟩ : ∃ dir, p[k]? = some dir ∧ isRet dir = true := by
    cases h : p[k]? with
    | none => simp [h] at hk
    | some dir => simp [h] at hk; exact ⟨dir, rfl, hk⟩
  obtain ⟨asz, w, rfl⟩ := isRet_eq_true hr
  refine step_at hd ?_
  have hm : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve d t.regs.rsp.toBitVec ⋆ R) := by
    rw [hmem', hsp]; exact hmem
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  have hg : s.regs.get64 Reg64.rsp = s.regs.rsp.toBitVec := rfl
  rw [hg, load_sep s _ .W64 _ _ _ hm (Int.toBytes_length _ _)]
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
  refine .done _ ⟨?_, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 _) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp [Reg64s.set64, hsp]
  · simp [hdf', hdf]
  all_goals try (simp only [Reg64s.set64]; assumption)
  · show (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ R)) s.dmem
    have h := Owned.intro hm (Int.toBytes_length _ _)
    rw [hsp] at h
    exact h
  · exact hG _ rfl rfl rfl

/-- A routine's `CallSpec` from a block from its entry to its `ret`s that keeps the frame of the
entry state and establishes `G` of the result registers. -/
theorem callSpec {entry : Kraken.Label} {d : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {G : MachineData → MachineData → Prop} {k : Nat}
    (hk : p.findIdx? (·.isLabel entry) = some k) [WellFormedLayout p]
    (h : Block p entry [.ret] (Kraken.X64.SysV.Call d R ra)
      (fun _ t s => Keeps t s ∧ ∀ s', s'.regs.rax = s.regs.rax → s'.regs.rdx = s.regs.rdx →
        s'.zmms = s.zmms → G t s'))
    (hmem : entry ∈ Kraken.Program.labels p) :
    CallSpec p entry ra (Kraken.X64.SysV.Call d R ra)
      (fun t s => Kraken.X64.SysV.Ret d R ra t s ∧ G t s) hmem := by
  unfold CallSpec
  rw [Kraken.CallSpec.eq_of_findIdx? hk]
  intro t ht
  have hidx : (Loc.label entry).index p = k := by simp [Loc.index, labelIdx, hk]
  have h' := h.run t ht
  rw [hidx] at h'
  refine eventually_trans _ _ _ _ h' ?_
  rintro ⟨s, pc⟩ ⟨e, he, hpc, hkeep, hG⟩
  simp only [List.mem_singleton] at he
  subst he
  obtain ⟨j, hj, hpc⟩ := hpc
  dsimp only at hpc hkeep hG
  subst hpc
  exact ret_call hj ht hkeep (hG ·)

end Block

end AsmExtern
