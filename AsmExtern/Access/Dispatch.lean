/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Rows

/-!
# The dispatcher: from `admits` to the per-row lemmas

`op_stepOK` and `instr_stepOK` send each instruction that `Profile.intInstr` accepts either to
`ret` or to its row's `StepOK` lemma, with the operand premises taken from the check itself.
`shape_of_admits` extracts the facts about the whole program that the first-return theorem uses:
the entry label is the first directive, every directive is a label or an admitted instruction,
the last instruction is `ret` and only labels follow it, and every label the program refers to is
defined before that `ret`.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile

/-- The one admitted form of `ret`. -/
abbrev retI : Instr := .regular .W64 .W64 .ret

set_option linter.unusedSimpArgs false in
/-- Every admitted operation is `ret` (at width `W64`) or satisfies its row's `StepOK` lemma. -/
theorem op_stepOK [Labels] {w} (o : Operation w) (h : op o = true) :
    (w = .W64 ∧ o = .ret) ∨ StepOK (.regular .W64 w o) := by
  cases o with
  | mov d s =>
    right
    cases s with
    | regOrMem m => simp only [op, Bool.and_eq_true] at h; exact stepOK_mov _ _ h.1 (of_src h.2)
    | imm c =>
      cases c <;> simp only [op, Bool.and_eq_true] at h <;>
        exact stepOK_mov _ _ h.1 (.inr ⟨_, rfl⟩)
  | movsx d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_movsx _ _ h.1.1 h.1.2
  | movzx d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_movzx _ _ h.1.1 h.1.2
  | setcc cc d => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_setcc _ _ h.1
  | cmovcc cc d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_cmovcc _ _ _ h.1.1 h.1.2
  | lea d a => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_lea _ _ h.1.1
  | add d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_add _ _ h.1 h.2
  | adc d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_adc _ _ h.1 h.2
  | sub d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_sub _ _ h.1 h.2
  | sbb d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_sbb _ _ h.1 h.2
  | and d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_and _ _ h.1 h.2
  | or d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_or _ _ h.1 h.2
  | xor d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_xor _ _ h.1 h.2
  | cmp a b => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_cmp _ _ h.1 h.2
  | test a b => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_test _ _ h.1 h.2
  | inc d => right; simp only [op] at h; exact stepOK_inc _ h
  | dec d => right; simp only [op] at h; exact stepOK_dec _ h
  | neg d => right; simp only [op] at h; exact stepOK_neg _ h
  | not d => right; simp only [op] at h; exact stepOK_not _ h
  | mul s => right; simp only [op] at h; exact stepOK_mul _ h
  | imul1 s => right; simp only [op] at h; exact stepOK_imul1 _ h
  | div s => right; simp only [op] at h; exact stepOK_div _ h
  | idiv s => right; simp only [op] at h; exact stepOK_idiv _ h
  | imul d a b =>
    right
    cases d with
    | none =>
      cases b with
      | regOrMem m => simp only [op, Bool.and_eq_true] at h; exact stepOK_imul2 _ _ h.1.2 h.2
      | imm c => simp [op] at h
    | some d =>
      cases b with
      | regOrMem m => simp [op] at h
      | imm c => simp only [op, Bool.and_eq_true] at h; exact stepOK_imul3 _ _ _ h.1.1.2 h.1.2
  | shl d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_shl _ _ h.1
  | shr d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_shr _ _ h.1
  | sar d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_sar _ _ h.1
  | rol d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_rol _ _ h.1
  | ror d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_ror _ _ h.1
  | rcl d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_rcl _ _ h.1
  | rcr d c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_rcr _ _ h.1
  | shld d x c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_shld _ _ _ h.1.1.2
  | shrd d x c => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_shrd _ _ _ h.1.1.2
  | bswap d => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_bswap _ h.1
  | bsf d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_bsf _ _ h.1.1 h.1.2
  | bsr d s => right; simp only [op, Bool.and_eq_true] at h; exact stepOK_bsr _ _ h.1.1 h.1.2
  | cld => right; exact stepOK_cld
  | jcc cc l => right; exact stepOK_jcc _ _
  | jrcxz l => right; exact stepOK_jrcxz _
  | nop n => right; exact stepOK_nop _
  | jmp t =>
    right
    rcases t with c | r | a
    · rcases c with _ | _ | _ | _ | ⟨_, _⟩ | ⟨c1, c2⟩ <;> try simp [op] at h
      rcases c1 with l | _ | _ | _ | _ | _ <;> try simp [op] at h
      rcases c2 with _ | _ | _ | _ | _ | _ <;> try simp [op] at h
      exact stepOK_jmp _
    · simp [op] at h
    · simp [op] at h
  | ret => left; cases w <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)
  | _ => simp [op] at h

/-- `ret`, as a directive. -/
abbrev retD : Directive := .instr retI

theorem eq_of_isRet {d : Directive} (h : isRet d = true) : d = retD := by
  unfold isRet at h; split at h <;> simp_all

/-- Every admitted instruction is `ret` or satisfies its row's `StepOK` lemma. -/
theorem instr_stepOK [Labels] {i : Instr} (h : intInstr i = true) : i = retI ∨ StepOK i := by
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · cases aw <;> simp only [intInstr] at h <;> try cases h
    rcases op_stepOK o h with ⟨rfl, rfl⟩ | h
    · exact .inl rfl
    · exact .inr h
  · simp [intInstr] at h

/-- The closed form of the access rule for every admitted instruction other than `ret`. -/
theorem quiet_of_instr [Labels] {i : Instr} (h : intInstr i = true) (hi : i ≠ retI)
    (s : MachineData) (p : Std.Rco Int64) : Quiet s (tree i s p) :=
  ((instr_stepOK h).resolve_left hi).quiet s p

/-- The continuation form of the access rule for every admitted instruction other than `ret`. -/
theorem quietK_of_instr [Labels] {i : Instr} (h : intInstr i = true) (hi : i ≠ retI) : QuietK i :=
  ((instr_stepOK h).resolve_left hi).quietK

theorem eq_of_beq_label {d : Directive} {e : Kraken.Label} (h : (d == .label e) = true) :
    d = .label e := by
  cases d <;> simp_all [BEq.beq, Kraken.instBEqDirective.beq]

end AsmExtern.Profile
