/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Profile

/-!
# The frame of each directive

`Profile.codeOk` checks the code in one pass, carrying the frame that falls through. This file
names the frame it checks each directive in (`frameIn`) and states what the check gives about it:
each instruction is `instrOk` in its frame (`instrOk_frameIn`); after a label, and after an
instruction that falls through into frame `g`, the next directive's frame is the label's frame and
`g` (`frameIn_succ_label`, `frameIn_succ_instr`); a label's frame is its annotated frame
(`frameIn_label`); and the code starts in the frame `{}` (`frameIn_zero`).
-/

open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile

section
variable (S : Nat) (L : List (Kraken.Label × Frame))

/-- The frame a directive is checked in, given the frame that falls through into it. -/
def here : Directive → Option Frame → Frame
  | .label l, _ => labelFrame L l
  | _, cur => cur.getD {}

/-- The frame that falls through out of a directive. -/
def stepF : Directive → Option Frame → Option Frame
  | .label l, _ => some (labelFrame L l)
  | .instr i, cur => after S (cur.getD {}) i
  | _, cur => cur

/-- The frame that falls through into directive `n` of `ds`. -/
def cursor : Program → Option Frame → Nat → Option Frame
  | _, cur, 0 => cur
  | [], cur, _ + 1 => cur
  | d :: ds, cur, n + 1 => cursor ds (stepF S L d cur) n

/-- The frame directive `j` of `ds` is checked in. -/
def frameIn (ds : Program) (cur : Option Frame) (j : Nat) : Frame :=
  match ds[j]? with
  | some d => here L d (cursor S L ds cur j)
  | none => {}

end

section
variable (t : Program) (C : Caps) (S K : Nat) (W : Bool) (L : List (Kraken.Label × Frame))

/-- What `codeOk` checks of one directive. -/
def localOk : Directive → Option Frame → Bool
  | .label l, cur => cur.all (· == labelFrame L l)
  | .instr i, cur => instrOk t C S K W L (cur.getD {}) i
  | _, _ => false

theorem codeOk_cons (d : Directive) (ds : Program) (cur : Option Frame) :
    codeOk t C S K W L (d :: ds) cur =
      (localOk t C S K W L d cur && codeOk t C S K W L ds (stepF S L d cur)) := by
  cases d <;> rfl

variable {t C S K W L}

theorem localOk_of_codeOk {ds : Program} {cur : Option Frame}
    (h : codeOk t C S K W L ds cur = true) :
    ∀ j (hj : j < ds.length), localOk t C S K W L ds[j] (cursor S L ds cur j) = true := by
  induction ds generalizing cur with
  | nil => intro j hj; simp at hj
  | cons d ds ih =>
    rw [codeOk_cons, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j => exact ih h.2 j (by simpa using hj)

theorem cursor_succ (ds : Program) (cur : Option Frame) (j : Nat) (hj : j < ds.length) :
    cursor S L ds cur (j + 1) = stepF S L ds[j] (cursor S L ds cur j) := by
  induction ds generalizing cur j with
  | nil => simp at hj
  | cons d ds ih =>
    cases j with
    | zero => simp [cursor]
    | succ j => simpa [cursor] using ih _ j (by simpa using hj)

/-- Every directive of checked code is a label or an instruction. -/
theorem isLabelOrInstr_of_codeOk {ds : Program} {cur : Option Frame}
    (h : codeOk t C S K W L ds cur = true) (d : Directive) (hd : d ∈ ds) :
    (∃ l, d = .label l) ∨ (∃ i, d = .instr i) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have := localOk_of_codeOk h j hj
  generalize ds[j] = d at this
  cases d with
  | label l => exact .inl ⟨l, rfl⟩
  | instr i => exact .inr ⟨i, rfl⟩
  | byteArray => simp [localOk] at this
  | word => simp [localOk] at this

theorem frameIn_instr {ds : Program} {cur : Option Frame} {j : Nat} {i : Instr}
    (hj : ds[j]? = some (.instr i)) : frameIn S L ds cur j = (cursor S L ds cur j).getD {} := by
  simp [frameIn, hj, here]

theorem frameIn_label {ds : Program} {cur : Option Frame} {j : Nat} {l : Kraken.Label}
    (hj : ds[j]? = some (.label l)) : frameIn S L ds cur j = labelFrame L l := by
  simp [frameIn, hj, here]

/-- Each instruction of checked code is `instrOk` in its frame. -/
theorem instrOk_frameIn {ds : Program} {cur : Option Frame} (h : codeOk t C S K W L ds cur = true)
    {j : Nat} {i : Instr} (hj : ds[j]? = some (.instr i)) :
    instrOk t C S K W L (frameIn S L ds cur j) i = true := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  have := localOk_of_codeOk h j hlt
  rw [hget] at this
  rw [frameIn_instr hj]
  exact this

/-- The directive after one into which `some g` falls through is checked in frame `g`. -/
theorem frameIn_of_cursor {ds : Program} {cur : Option Frame} (h : codeOk t C S K W L ds cur = true)
    {j : Nat} {g : Frame} (hc : cursor S L ds cur j = some g) (hj : j < ds.length) :
    frameIn S L ds cur j = g := by
  have hl := localOk_of_codeOk h j hj
  unfold frameIn
  rw [List.getElem?_eq_getElem hj]
  dsimp only
  rw [hc] at hl ⊢
  generalize ds[j] = d at hl
  cases d with
  | label l => simp [localOk] at hl; simp [here, hl]
  | instr i => rfl
  | byteArray => rfl
  | word => rfl

/-- After a label, the next directive is checked in the label's frame. -/
theorem frameIn_succ_label {ds : Program} {cur : Option Frame}
    (h : codeOk t C S K W L ds cur = true)
    {j : Nat} {l : Kraken.Label} (hj : ds[j]? = some (.label l)) (hj1 : j + 1 < ds.length) :
    frameIn S L ds cur (j + 1) = frameIn S L ds cur j := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  rw [frameIn_label hj]
  refine frameIn_of_cursor h ?_ hj1
  rw [cursor_succ ds cur j hlt, hget]
  rfl

/-- After an instruction that falls through into frame `g`, the next directive is checked in
frame `g`. -/
theorem frameIn_succ_instr {ds : Program} {cur : Option Frame}
    (h : codeOk t C S K W L ds cur = true)
    {j : Nat} {i : Instr} {g : Frame} (hj : ds[j]? = some (.instr i))
    (hg : after S (frameIn S L ds cur j) i = some g) (hj1 : j + 1 < ds.length) :
    frameIn S L ds cur (j + 1) = g := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  rw [frameIn_instr hj] at hg
  refine frameIn_of_cursor h ?_ hj1
  rw [cursor_succ ds cur j hlt, hget]
  exact hg

/-- Checked code that starts with a label, entered in frame `{}`, starts in frame `{}`. -/
theorem frameIn_zero {ds : Program} (h : codeOk t C S K W L ds (some {}) = true)
    (hj : 0 < ds.length) :
    frameIn S L ds (some {}) 0 = {} :=
  frameIn_of_cursor h (by cases ds <;> simp [cursor]) hj

end

end AsmExtern.Profile
