/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Dispatch
public import AsmExternal.Access.Ret
public import AsmExternal.Spec

/-!
# The first-return theorem

`CallSpec` identifies the final state only by `pc = ra`, and `Eventually` may take further steps
from a state with `pc = ra`. So `Implements` alone does not say that the state right after the
routine's first `ret` is the one that satisfies the postcondition: if `ra` were an address inside
the routine, the model could continue there (`docs/soundness.md` §2.2). This file proves that, for
an admitted program that satisfies `Implements`, and a return address outside the program's span
`[S, S + size)` (addresses modulo 2^64), it is
(`firstReturn`).

The proof composes the per-row lemmas through Kraken's step function:

* `step_eq_tree`: the step at an instruction is that instruction's closed tree, after the
  zero-size labels at the same address;
* the dispatcher (`AsmExternal.Access.Dispatch`): every admitted instruction is `ret` or satisfies
  its row's `StepOK` lemma, which bounds where control goes next;
* `ret_of_cell` (`AsmExternal.Access.Ret`): while `rsp` and memory keep their entry values, `ret`
  reads exactly the return slot and transfers to `ra`;
* `step_outside`: at an address outside `[S, S + size)`, including `S + size` with its trailing
  labels (`not_containsAddr_end`), a step returns the same state, so the run stutters there;
* the induction (`firstReturn_of_eventually`) on `Implements`' own `Eventually`, from the entry to
  the first `ret`, with the invariant: the PC is the address of an admitted instruction of the
  routine (hence not `ra`), and `rsp` and data memory are the entry values.

Termination comes from `Implements` itself: `admits` allows internal loops.
-/

open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64

universe u

@[expose] public section

namespace AsmExternal.IntProfile

section
variable {p : Program} [l : WellFormedLayout p]

theorem program_getElem? (k : Nat) {d : Directive} (hd : p[k]? = some d) :
    p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
  simp [Kraken.Layout.apply_getElem?, hd]

theorem size_label {k : Nat} {lb : Kraken.Label} (hd : p[k]? = some (.label lb)) :
    l.size k = 0 := by
  simp [Kraken.Layout.size, hd]

theorem size_instr_pos {k : Nat} {i : Instr} (hd : p[k]? = some (.instr i)) :
    0 < l.size k := by
  simp only [Kraken.Layout.size, hd]; exact l.instrSize_pos k

/-- Labels occupy no bytes: across a run of labels, the address does not change. -/
theorem addrOf_eq_of_labels {k j : Nat} (hkj : k ≤ j)
    (hlab : ∀ m : Nat, k ≤ m → m < j → ∃ lb, p[m]? = some (.label lb)) :
    p.toExecutable.addrOf k = p.toExecutable.addrOf j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨lb, hlb⟩ := hlab (k + n) (by omega) (by omega)
    rw [ih (fun m h1 h2 => hlab m h1 (by omega)), ← Nat.add_assoc,
      p.toExecutable.addrOf_succ (program_getElem? _ hlb)]
    simp [size_label hlb]

/-- The step at an instruction is the instruction's closed tree (after the zero-size labels at
the same address). -/
theorem step_eq_tree {k : Nat} {i : Instr} (hd : p[k]? = some (.instr i)) (s : MachineData) :
    Executable.step p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ .done =
      @tree p.toExecutable.labels i s ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ := by
  have hsucc := p.toExecutable.addrOf_succ (program_getElem? k hd)
  letI : Labels := p.toExecutable.labels
  unfold Executable.step
  dsimp only
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hd (size_instr_pos hd))]
  simp [Directives.interp, tree, Directive.interp, hsucc]

/-- An instruction's address lies in the program's span `[S, S + size)`. -/
theorem containsAddr_instr {k : Nat} {i : Instr} (hd : p[k]? = some (.instr i)) :
    Kraken.Program.ContainsAddr p (p.toExecutable.addrOf k) := by
  obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf p hd (size_instr_pos hd)
  exact Kraken.Program.containsAddr_of_mem_directivesAtAddress p (c := ⟨.instr i, l.size k⟩)
    (by rw [hpre]; simp) (size_instr_pos hd)

/-- **Stuttering.** At an address outside `[S, S + size)` there is no positive-size directive, so
a step passes through the zero-size ones (if any) and returns the same state. This covers both an
address with no directives at all and `S + size`, where the trailing labels are. -/
theorem step_outside {pc : Int64} (hpc : ¬ Kraken.Program.ContainsAddr p pc) (s : MachineData) :
    Executable.step p.toExecutable ⟨s, pc⟩ .done = .done ⟨s, pc⟩ := by
  have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) [] :=
    ⟨p.toExecutable.directivesAtAddress pc, by simp,
      fun c hc => Classical.byContradiction fun hz =>
        hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
  letI := p.toExecutable.labels
  unfold Executable.step
  dsimp only
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0, Directives.interp]

/-- The end of the program, `S + size`, is outside `[S, S + size)`. -/
theorem not_containsAddr_end :
    ¬ Kraken.Program.ContainsAddr p (l.start + .ofNat (Kraken.Program.size p)) := by
  rintro ⟨off, hoff, heq⟩
  have hsz := l.no_overflow
  have : (Int64.ofNat (Kraken.Program.size p)).toBitVec = (Int64.ofNat off).toBitVec := by
    have := congrArg Int64.toBitVec ((Int64.add_right_inj _).mp heq)
    exact this
  simp only [Int64.toBitVec_ofNat'] at this
  have := congrArg BitVec.toNat this
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt (by omega)] at this
  omega

end

/-- From any directive up to the last instruction, a run of labels leads to an instruction at the
same address. -/
theorem next_instr {p : Program} [l : WellFormedLayout p] {L : Nat}
    (hdirs : ∀ (k : Nat) d, p[k]? = some d →
      (∃ lb, d = .label lb) ∨ ∃ i, d = .instr i ∧ instr i = true)
    (hL : p[L]? = some retD) :
    ∀ k : Nat, k ≤ L → ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ instr i = true ∧
      p.toExecutable.addrOf k = p.toExecutable.addrOf j := by
  intro k hk
  obtain ⟨n, hn⟩ : ∃ n, L - k = n := ⟨_, rfl⟩
  induction n generalizing k with
  | zero =>
    obtain rfl : k = L := by omega
    have := hdirs _ _ hL
    simp only [Kraken.Directive.instr.injEq, exists_eq_left'] at this
    rcases this with ⟨lb, h⟩ | h
    · cases h
    · exact ⟨k, retI, hL, h, rfl⟩
  | succ n ih =>
    have hklen : k < p.length := by
      have := (List.getElem?_eq_some_iff.mp hL).1; omega
    rcases hdirs k p[k] (List.getElem?_eq_getElem hklen) with ⟨lb, hlb⟩ | ⟨i, hi, hadm⟩
    · obtain ⟨j, i, hj, hadm, heq⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨j, i, hj, hadm, ?_⟩
      rw [← heq]
      exact addrOf_eq_of_labels (Nat.le_succ k) fun m h1 h2 => by
        obtain rfl : m = k := by omega
        exact ⟨lb, by rw [List.getElem?_eq_getElem hklen, hlb]⟩
    · exact ⟨k, i, by rw [List.getElem?_eq_getElem hklen, hi], hadm, rfl⟩

theorem all_of_leaves {Data : Type} {P Q : Kraken.MachineState Data → Prop} {e : Kraken.Effects Data}
    (hp : e.All P) (hq : Leaves Q e) : e.All (fun st => P st ∧ Q st) := by
  induction e with
  | done => exact ⟨hp, hq⟩
  | require_read_access _ k ih | require_write_access _ k ih | require_exec_access _ k ih =>
    exact ih () hp hq
  | undefined k ih => exact fun v => ih v (hp v) (hq v)
  | _ => exact hp

theorem slot_congr {a b : BitVec 64} (h : a = b) (ha : a.toNat % 16 = 8) (hb : b.toNat % 16 = 8) :
    slot a ha = slot b hb := by
  subst h; rfl

/-- At a stuttering address, a run that is eventually in `Q` is in `Q` already. -/
theorem eventually_stutter {e : Executable} {Q : MachineState → Prop} {pc : Int64}
    (hst : ∀ s, Executable.step e ⟨s, pc⟩ .done = .done ⟨s, pc⟩) {s : MachineData}
    (h : Eventually (step1 e) Q ⟨s, pc⟩) : Q ⟨s, pc⟩ := by
  generalize hst' : (⟨s, pc⟩ : MachineState) = st at h
  induction h generalizing s with
  | done _ hq => subst hst'; exact hq
  | step _ mid hstep _ ih =>
    subst hst'
    unfold step1 at hstep
    rw [hst] at hstep
    exact ih _ hstep rfl

/-- The PC is the address of an instruction of `p` satisfying `P`. -/
def AtInstr (p : Program) [Layout p] (P : Instr → Prop) (st : MachineState) : Prop :=
  ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ P i ∧ st.pc = p.toExecutable.addrOf j

/-- **Every execution from `st` runs to its first `ret`, and the state right after it satisfies
`Q`.** `t` is the entry state (`h`: its `rsp` is entry-aligned) and `ra` the return address.

Along every path (every value of every `undefined` choice), each state before the first `ret`
satisfies `atStep`, has a PC different from `ra`, the entry `rsp` and the entry data memory, and
its step issues no data request (`step`). The last step (`ret`) is taken from a state satisfying
`atRet`, and its tree is exactly: the instruction fetch, the 8-byte read of the return slot at the
entry `rsp`, and a transfer to `ra` with `rsp + 8` and memory unchanged. The state it produces
satisfies `Q`. Since this is an inductive predicate, every path is finite.

On its own, the `ret` constructor only recognises an *effect tree*. For an arbitrary executable,
another instruction could produce the same tree (a `popq %rax` that falls through to `ra` when
`rax` already holds `ra`). That the step really is the routine's first `ret` instruction comes
from `atRet` and `atStep`. `firstReturn` instantiates them with the instruction-address
invariant of its induction: every step before the last is taken at the address of an admitted
non-`ret` instruction of the program, and the last at the address of a `ret`. -/
inductive FirstReturn (e : Executable) (ra : Int64) (t : MachineData)
    (h : t.regs.rsp.toBitVec.toNat % 16 = 8) (atRet atStep : MachineState → Prop)
    (Q : MachineState → Prop) : MachineState → Prop
  | ret (st : MachineState) (span : Std.Rco Int64) : atRet st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → st.data.dmem = t.dmem →
      Executable.step e st .done =
        .require_exec_access span (fun _ =>
          .require_read_access (slot t.regs.rsp.toBitVec h) (fun _ =>
            .done ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) },
              ra⟩)) →
      Q ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) }, ra⟩ →
      FirstReturn e ra t h atRet atStep Q st
  | step (st : MachineState) (mid : MachineState → Prop) : atStep st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → st.data.dmem = t.dmem →
      NoData (Executable.step e st .done) →
      step1 e st mid → (∀ m, mid m → FirstReturn e ra t h atRet atStep Q m) →
      FirstReturn e ra t h atRet atStep Q st

theorem FirstReturn.mono {e : Executable} {ra : Int64} {t : MachineData}
    {h : t.regs.rsp.toBitVec.toNat % 16 = 8} {atRet atStep atRet' atStep' Q Q' : MachineState → Prop}
    (hR : ∀ st, atRet st → atRet' st) (hS : ∀ st, atStep st → atStep' st)
    (hQ : ∀ st, Q st → Q' st) {st : MachineState} (hf : FirstReturn e ra t h atRet atStep Q st) :
    FirstReturn e ra t h atRet' atStep' Q' st := by
  induction hf with
  | ret st span h0 h1 h2 h3 h4 h5 => exact .ret st span (hR _ h0) h1 h2 h3 h4 (hQ _ h5)
  | step st mid h0 h1 h2 h3 h4 h5 _ ih => exact .step st mid (hS _ h0) h1 h2 h3 h4 h5 ih

/-- `FirstReturn` refines the `Eventually` of `CallSpec`: the run it describes stops at the state
right after the first `ret`. -/
theorem FirstReturn.eventually {e : Executable} {ra : Int64} {t : MachineData}
    {h : t.regs.rsp.toBitVec.toNat % 16 = 8} {atRet atStep Q : MachineState → Prop}
    {st : MachineState}
    (hf : FirstReturn e ra t h atRet atStep Q st) : Eventually (step1 e) Q st := by
  induction hf with
  | ret st span _ _ _ _ hstep hq =>
    refine .step _ (fun m => m = _) ?_ fun m hm => hm ▸ .done _ hq
    unfold step1; rw [hstep]; rfl
  | step st mid _ _ _ _ _ hstep _ ih => exact .step _ mid hstep ih

open Kraken.X64.Stack in
/-- **The first-return theorem**, for any postcondition that forces `pc = ra`. If an admitted
program, entered at its start in a state whose data memory holds the return cell at an
entry-aligned `rsp`, eventually reaches `Q` on every path, and the return address is outside the
program, then every execution runs to its first `ret`, which reads exactly the return slot, and
the state right after that `ret` satisfies `Q`. -/
theorem firstReturn_of_eventually {p : Program} {entry : Kraken.Label}
    (hadm : admits p entry = true) [L : WellFormedLayout p] (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (t : MachineData)
    (halign : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    {Q : MachineState → Prop} (hQ : ∀ st, Q st → st.pc = ra)
    (hev : Eventually (step1 p.toExecutable) Q ⟨t, L.start⟩) :
    FirstReturn p.toExecutable ra t halign (AtInstr p (· = retI))
      (AtInstr p fun i => instr i = true ∧ i ≠ retI) Q ⟨t, L.start⟩ := by
  obtain ⟨-, hdirs, Lr, hL, hafter, hused⟩ := shape_of_admits hadm
  suffices H : ∀ st, Eventually (step1 p.toExecutable) Q st →
      (∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ instr i = true ∧
        st.pc = p.toExecutable.addrOf j) →
      st.data.regs.rsp = t.regs.rsp → st.data.dmem = t.dmem →
      FirstReturn p.toExecutable ra t halign (AtInstr p (· = retI))
      (AtInstr p fun i => instr i = true ∧ i ≠ retI) Q st by
    obtain ⟨j, i, hj, hadmi, heq⟩ := next_instr hdirs hL 0 (Nat.zero_le _)
    exact H _ hev ⟨j, i, hj, hadmi, by rw [← heq, Kraken.Executable.addrOf_zero]; rfl⟩ rfl rfl
  intro st hev
  induction hev with
  | done st hq =>
    rintro ⟨j, i, hj, -, hpc⟩ - -
    have := containsAddr_instr hj
    rw [← hpc, hQ st hq] at this
    exact absurd this hra
  | step st mid hstep hall ih =>
    rintro ⟨j, i, hj, hadmi, hpc⟩ hrsp hmem'
    obtain ⟨s, pc⟩ := st
    dsimp only at hpc hrsp hmem'
    subst hpc
    have hne : p.toExecutable.addrOf j ≠ ra := fun h => hra (h ▸ containsAddr_instr hj)
    have heq := step_eq_tree hj s
    letI : Labels := p.toExecutable.labels
    by_cases hi : i = retI
    · subst hi
      have halign' : s.regs.rsp.toBitVec.toNat % 16 = 8 := hrsp ▸ halign
      have hcell : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R := hrsp ▸ hmem' ▸ hmem
      have hret := ret_of_cell R ra s halign' hcell
        ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
      rw [slot_congr (congrArg UInt64.toBitVec hrsp) halign' halign] at hret
      refine .ret _ _ ⟨j, _, hj, rfl, rfl⟩ hne hrsp hmem' (heq.trans hret) ?_
      have hmid : mid ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩ := by
        unfold step1 at hstep; rw [heq, hret] at hstep; exact hstep
      exact eventually_stutter (fun s => step_outside hra s) (hall _ hmid)
    · have hok := (instr_stepOK hadmi).resolve_left hi
      have hsafe := hok.safe_tree s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
      rw [← heq] at hsafe
      refine .step _ (fun m => mid m ∧ Next i s _ m) ⟨j, i, hj, ⟨hadmi, hi⟩, rfl⟩ hne hrsp hmem'
        hsafe.noData
        (all_of_leaves hstep hsafe.leaves) ?_
      rintro m ⟨hm, hm1, hm2, hm3⟩
      refine ih m hm ?_ (hm1.trans hrsp) (hm2.trans hmem')
      have hjL : j < Lr := by
        rcases Nat.lt_trichotomy j Lr with h | rfl | h
        · exact h
        · rw [hL] at hj; cases hj; exact absurd rfl hi
        · have := hafter j h _ hj; simp [isLabel] at this
      rcases hm3 with hm3 | ⟨lb, hlb, hm3⟩
      · obtain ⟨j', i', hj', ha', heq'⟩ := next_instr hdirs hL (j + 1) hjL
        exact ⟨j', i', hj', ha', hm3.trans heq'⟩
      · have hlbp : lb ∈ p.usedLabels :=
          List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hj, hlb⟩
        obtain ⟨k, hk, hkL⟩ := hused lb hlbp
        obtain ⟨j', i', hj', ha', heq'⟩ := next_instr hdirs hL k (Nat.le_of_lt hkL)
        refine ⟨j', i', hj', ha', ?_⟩
        rw [hm3, Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hk), heq']

/-- The entry label is the first directive, so the entry PC is the layout's start. -/
theorem entry_pc {p : Program} [L : WellFormedLayout p] {entry : Kraken.Label}
    (hhead : p[0]? = some (.label entry)) (hm : entry ∈ Kraken.Program.labels p) :
    (p.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm) = L.start := by
  have hk : p.findIdx? (·.isLabel entry) = some 0 := by
    cases p with
    | nil => simp at hhead
    | cons d p =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead
      subst hhead
      rw [List.findIdx?_cons]
      simp [Kraken.Directive.isLabel]
  simp [Kraken.label?_eq_some_addrOf hk]
  rfl

/-- **The first-return theorem.** Let `p` be admitted by the integer profile and implement `f`
with stack budget `d`. For every well-formed layout, frame `R`, return address `ra` outside the
program's span `[S, S + size)` (addresses taken modulo 2^64, as in `Program.ContainsAddr`), and
entry state `t` meeting `SysV.Call d R ra`, every execution from the entry runs to its first
`ret`: before it, every step is taken at the address of an admitted non-`ret` instruction, issues
no data request, and keeps `rsp` and data memory at their entry values; that `ret` (at the address
of a `ret` instruction) reads exactly the return slot and transfers to `ra` with `rsp + 8`; and
the state right after it satisfies the postcondition of `Implements`. Termination comes from
`Implements`: `admits` alone allows a routine that loops forever. -/
theorem firstReturn {α : Sort u} [SysVFn α] {p : Program} {entry : Kraken.Label} {f : α} {d : Nat}
    (hadm : admits p entry = true) (himpl : Implements p entry f d) [L : WellFormedLayout p]
    (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr p ra)
    (t : MachineData) (ht : SysV.Call d R ra t) :
    FirstReturn p.toExecutable ra t ht.1 (AtInstr p (· = retI))
      (AtInstr p fun i => instr i = true ∧ i ≠ retI)
      (fun st => SysV.Ret d R ra t st.data ∧ SysVFn.Spec f (argRegs t) st.data.regs.rax)
      ⟨t, L.start⟩ := by
  obtain ⟨-, hm, hspec⟩ := himpl
  have hev := hspec R ra t ht
  rw [entry_pc (shape_of_admits hadm).1 hm] at hev
  exact (firstReturn_of_eventually hadm _ ra hra t ht.1 ht.2.2 (fun _ h => h.1) hev).mono
    (fun _ => id) (fun _ => id) fun _ h => h.2

end AsmExternal.IntProfile
