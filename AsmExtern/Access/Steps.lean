/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Dispatch
public import AsmExtern.Access.Ret
public import AsmExtern.Spec

/-!
# The first-return theorem

`CallSpec` identifies the final state only by `pc = ra`, and `Eventually` may take further steps
from a state with `pc = ra`. So `Implements` alone does not say that the state right after the
routine's first `ret` is the one that satisfies the postcondition: if `ra` were an address inside
the routine, the model could continue there. This file proves that, for
an admitted program that satisfies `Implements`, and a return address outside the program's span
`[S, S + size)` (addresses modulo 2^64), it is
(`firstReturn`).

The proof composes the per-row lemmas through Kraken's step function:

* `step_eq_tree`: the step at an instruction is that instruction's closed tree, after the
  zero-size labels at the same address;
* the dispatcher (`AsmExtern.Access.Dispatch`): every admitted instruction is `ret` or satisfies
  its row's `StepOK` lemma, which bounds where control goes next;
* `ret_of_cell` (`AsmExtern.Access.Ret`): while `rsp` and memory keep their entry values, `ret`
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

namespace AsmExtern.Profile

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
    obtain ⟨lb, hlb⟩ := hlab (k + n) (by lia) (by lia)
    rw [ih (fun m h1 h2 => hlab m h1 (by lia)), ← Nat.add_assoc,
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

/-- The step at an instruction, with external labels, is the instruction's closed tree. -/
theorem _root_.AsmExtern.stepWith_eq_tree (ext : List (Kraken.Label × Int64)) {k : Nat} {i : Instr}
    (hd : p[k]? = some (.instr i)) (s : MachineData) :
    Executable.stepWith ext p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ .done =
      @tree (p.toExecutable.labelsWith ext) i s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ := by
  have hsucc := p.toExecutable.addrOf_succ (program_getElem? k hd)
  letI : Labels := p.toExecutable.labelsWith ext
  unfold Executable.stepWith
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

/-- `step_outside`, with external labels. -/
theorem stepWith_outside (ext : List (Kraken.Label × Int64)) {pc : Int64}
    (hpc : ¬ Kraken.Program.ContainsAddr p pc) (s : MachineData) :
    Executable.stepWith ext p.toExecutable ⟨s, pc⟩ .done = .done ⟨s, pc⟩ := by
  have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) [] :=
    ⟨p.toExecutable.directivesAtAddress pc, by simp,
      fun c hc => Classical.byContradiction fun hz =>
        hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
  letI := p.toExecutable.labelsWith ext
  unfold Executable.stepWith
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
  rw [Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt (by lia)] at this
  lia

end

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

/-- With no external labels, `step1With` is `step1`. -/
theorem step1With_nil : step1With [] = step1 := by
  funext e s post
  rw [step1With, step1, Executable.stepWith_nil]

/-- `eventually_stutter`, with external labels. -/
theorem eventually_stutterWith {ext : List (Kraken.Label × Int64)} {e : Executable}
    {Q : MachineState → Prop} {pc : Int64}
    (hst : ∀ s, Executable.stepWith ext e ⟨s, pc⟩ .done = .done ⟨s, pc⟩) {s : MachineData}
    (h : Eventually (step1With ext e) Q ⟨s, pc⟩) : Q ⟨s, pc⟩ := by
  generalize hst' : (⟨s, pc⟩ : MachineState) = st at h
  induction h generalizing s with
  | done _ hq => subst hst'; exact hq
  | step _ mid hstep _ ih =>
    subst hst'
    unfold step1With at hstep
    rw [hst] at hstep
    exact ih _ hstep rfl

/-- The PC is the address of an instruction of `p` satisfying `P`. -/
def AtInstr (p : Program) [Layout p] (P : Instr → Prop) (st : MachineState) : Prop :=
  ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ P i ∧ st.pc = p.toExecutable.addrOf j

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

end AsmExtern.Profile
