/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Subset
public import Kraken.X64.OmniSemantics

/-!
# The access rule: predicates on effect trees

Kraken describes one instruction as an effect tree (`Kraken.Effects`). Data accesses appear in it
as `require_read_access`/`require_write_access` nodes (issued by `MachineData.load`/`store`), and a
load or store that data memory cannot satisfy is a `nonmem_load`/`nonmem_store` node. This file
defines the predicates of `docs/soundness.md` §7 that the per-row lemmas (`AsmExternal.Access.Rows`)
establish:

* `NoData e`: no data request and no `nonmem` effect anywhere in `e` (failures are vacuous);
* `Leaves P e`: every successful leaf of `e` satisfies `P` (failures are vacuous);
* `tree i s p`: one instruction's tree, with its continuations closed by `done`, as in `step1`;
* `Quiet s e`: `NoData e`, and every leaf keeps `rsp` and data memory;
* `QuietK i`: the continuation form, for composing instructions.

The lemmas are proved in a stronger form, `StepOK i`. It quantifies over the continuations and over
an arbitrary leaf predicate, and it records where control can go next: to `next`, or to the
address of one of the labels the instruction names. Both `Quiet` and `QuietK` follow from it
(`StepOK.quiet`, `StepOK.quietK`), and the first-return theorem uses the jump-target information.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExternal.IntProfile

/-- No data-memory request and no `nonmem` effect anywhere in the tree (failures are vacuous). -/
def NoData {Data : Type} : Kraken.Effects Data → Prop
  | .require_read_access _ _ | .require_write_access _ _ => False
  | .nonmem_load .. | .nonmem_store .. => False
  | .require_exec_access _ k => NoData (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, NoData (k v)
  | .done _ | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True

/-- Every successful outcome of the tree satisfies `P`. Failures are vacuous (as in
`Effects.All`, except that they do not make the predicate false). -/
def Leaves {Data : Type} (P : Kraken.MachineState Data → Prop) : Kraken.Effects Data → Prop
  | .done st => P st
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k =>
      Leaves P (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, Leaves P (k v)
  | _ => True

/-- One instruction's tree, with `next`/`jmp` closed by `done` (as in Kraken's `step1`). -/
def tree [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp s p (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)

/-- Closed form: no data request, and every successful leaf keeps `rsp` and data memory. -/
def Quiet (s : MachineData) (e : Effects) : Prop :=
  NoData e ∧ Leaves (fun st => st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem) e

/-- Continuation form, for composing steps: if every continuation call made with `rsp` and
`dmem` unchanged issues no data request, then neither does the instruction. -/
def QuietK [Labels] (i : Instr) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects),
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → NoData (next s')) →
    (∀ a s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → NoData (jmp a s')) →
    NoData (i.interp s p next jmp)

/-- `NoData e ∧ Leaves P e`, as one structural predicate (`safe_iff`). -/
def Safe {Data : Type} (P : Kraken.MachineState Data → Prop) : Kraken.Effects Data → Prop
  | .done st => P st
  | .require_read_access _ _ | .require_write_access _ _ => False
  | .nonmem_load .. | .nonmem_store .. => False
  | .require_exec_access _ k => Safe P (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, Safe P (k v)
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True

theorem safe_iff {Data : Type} (P : Kraken.MachineState Data → Prop) (e : Kraken.Effects Data) :
    Safe P e ↔ NoData e ∧ Leaves P e := by
  induction e with
  | done => simp [Safe, NoData, Leaves]
  | unimplemented | gp_unaligned | divide_error | unaligned_sp =>
    simp [Safe, NoData, Leaves]
  | nonmem_load | nonmem_store | require_read_access | require_write_access =>
    simp [Safe, NoData]
  | require_exec_access _ k ih => simpa [Safe, NoData, Leaves] using ih ()
  | undefined k ih =>
    simp only [Safe, NoData, Leaves, ih]
    exact ⟨fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩, fun h v => ⟨h.1 v, h.2 v⟩⟩

theorem Safe.mono {Data : Type} {P Q : Kraken.MachineState Data → Prop}
    (h : ∀ st, P st → Q st) {e : Kraken.Effects Data} (he : Safe P e) : Safe Q e := by
  induction e with
  | done => exact h _ he
  | require_exec_access _ k ih => exact ih () he
  | undefined k ih => exact fun v => ih v (he v)
  | _ => first | exact he | exact trivial

theorem Safe.noData {Data : Type} {P : Kraken.MachineState Data → Prop} {e : Kraken.Effects Data}
    (h : Safe P e) : NoData e := ((safe_iff P e).1 h).1

theorem Safe.leaves {Data : Type} {P : Kraken.MachineState Data → Prop} {e : Kraken.Effects Data}
    (h : Safe P e) : Leaves P e := ((safe_iff P e).1 h).2

theorem safe_true_iff {Data : Type} (e : Kraken.Effects Data) :
    Safe (fun _ => True) e ↔ NoData e := by
  rw [safe_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  clear h
  induction e with
  | done => trivial
  | require_read_access _ k ih | require_write_access _ k ih | require_exec_access _ k ih =>
    exact ih ()
  | undefined k ih => exact fun v => ih v
  | _ => trivial

/-- Where a successful step of instruction `i`, started in `s` on the span `p`, may end: `rsp`
and data memory as in `s`, and the PC at the next instruction or at a label that `i` names. -/
def Next [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) (st : MachineState) : Prop :=
  st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧
    (st.pc = p.upper ∨ ∃ l ∈ i.usedLabels, st.pc = label! l)

/-- The form in which the per-row lemmas are proved: for every leaf predicate `P`, if each call of
`next` with `rsp` and data memory unchanged is `Safe P`, and so is each call of `jmp` to the
address of a label that `i` names, then the instruction's tree is `Safe P`. -/
def StepOK [Labels] (i : Instr) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P : MachineState → Prop),
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → Safe P (next s')) →
    (∀ l ∈ i.usedLabels, ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem →
      Safe P (jmp (label! l) s')) →
    Safe P (i.interp s p next jmp)

/-- The closed tree of a `StepOK` instruction issues no data request, and every successful leaf
is a `Next` state. -/
theorem StepOK.safe_tree [Labels] {i : Instr} (h : StepOK i) (s : MachineData) (p : Std.Rco Int64) :
    Safe (Next i s p) (IntProfile.tree i s p) :=
  h s p _ _ _ (fun _ h1 h2 => ⟨h1, h2, .inl rfl⟩) (fun l hl _ h1 h2 => ⟨h1, h2, .inr ⟨l, hl, rfl⟩⟩)

theorem StepOK.quiet [Labels] {i : Instr} (h : StepOK i) (s : MachineData) (p : Std.Rco Int64) :
    Quiet s (tree i s p) :=
  (safe_iff _ _).1 ((h.safe_tree s p).mono fun _ h => ⟨h.1, h.2.1⟩)

theorem StepOK.quietK [Labels] {i : Instr} (h : StepOK i) : QuietK i := by
  intro s p next jmp hn hj
  rw [← safe_true_iff]
  exact h s p next jmp _ (fun s' h1 h2 => (safe_true_iff _).2 (hn s' h1 h2))
    (fun l _ s' h1 h2 => (safe_true_iff _).2 (hj _ s' h1 h2))

/-- A run of directives, each a label or a `QuietK` instruction, issues no data request when its
exit continuation does not. -/
theorem directives_noData [Labels] (ds : List (Kraken.Sized Directive))
    (hds : ∀ d ∈ ds, (∃ l, d.directive = .label l) ∨ ∃ i, d.directive = .instr i ∧ QuietK i)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects)
    (hret : ∀ a s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → NoData (ret a s')) :
    NoData (Directives.interp ds s pc ret) := by
  induction ds generalizing s pc with
  | nil => exact hret _ _ rfl rfl
  | cons d ds ih =>
    obtain ⟨d, sz⟩ := d
    simp only [Directives.interp]
    rcases hds _ List.mem_cons_self with ⟨l, rfl⟩ | ⟨i, rfl, hi⟩
    · exact ih (fun d h => hds d (List.mem_cons_of_mem _ h)) s _ hret
    · apply hi s _ _ _
      · intro s' h1 h2
        exact ih (fun d h => hds d (List.mem_cons_of_mem _ h)) s' _
          (fun a s'' e1 e2 => hret a s'' (e1.trans h1) (e2.trans h2))
      · intro a s' h1 h2; exact hret a s' h1 h2

/-! ### `simp` lemmas for `Safe` -/

section
variable {Data : Type} {P : Kraken.MachineState Data → Prop}

@[simp] theorem safe_done (st) : Safe P (.done st) ↔ P st := .rfl
@[simp] theorem safe_exec (p : Std.Rco Int64) (k : Unit → Kraken.Effects Data) :
    Safe P (.require_exec_access p k) ↔ Safe P (k ()) := .rfl
@[simp] theorem safe_undefined {α : Type} [Kraken.NondetSupportingType α]
    (k : α → Kraken.Effects Data) : Safe P (.undefined k) ↔ ∀ v, Safe P (k v) := .rfl
@[simp] theorem safe_divide_error : Safe P (.divide_error : Kraken.Effects Data) ↔ True := .rfl
@[simp] theorem safe_read (sp) (k : Unit → Kraken.Effects Data) :
    Safe P (.require_read_access sp k) ↔ False := .rfl
@[simp] theorem safe_write (sp) (k : Unit → Kraken.Effects Data) :
    Safe P (.require_write_access sp k) ↔ False := .rfl

theorem safe_ite {c : Prop} [Decidable c] {a b : Kraken.Effects Data} :
    Safe P (if c then a else b) ↔ (c → Safe P a) ∧ (¬c → Safe P b) := by
  split <;> simp_all

end

end AsmExternal.IntProfile
