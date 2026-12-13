/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Rows

/-!
# The dispatcher: from `admits` to the per-row lemmas

`op_stepOK` and `instr_stepOK` send each instruction that `IntProfile.instr` accepts either to
`ret` or to its row's `StepOK` lemma, with the operand premises taken from the check itself.
`shape_of_admits` extracts the facts about the whole program that the first-return theorem uses:
the entry label is the first directive, every directive is a label or an admitted instruction,
the last instruction is `ret` and only labels follow it, and every label the program refers to is
defined before that `ret`.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExternal.IntProfile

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
  | btc d s =>
    right
    cases s with
    | regOrMem m =>
      simp only [op, Bool.and_eq_true] at h
      obtain ⟨r, rfl⟩ := of_rmRd h.2
      exact stepOK_btc _ _ h.1.1 (.inl ⟨r, rfl⟩)
    | imm c => cases c <;> simp only [op, Bool.and_eq_true] at h <;>
        first | exact stepOK_btc _ _ h.1.1 (.inr ⟨_, rfl⟩) | simp at h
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

theorem last_ret {p : Program}
    (h : ((p.reverse.dropWhile isLabel).head?.map isRet).getD false = true) :
    ∃ L : Nat, p[L]? = some retD ∧ ∀ m : Nat, L < m → ∀ d, p[m]? = some d → isLabel d = true := by
  have hsplit := List.takeWhile_append_dropWhile (p := isLabel) (l := p.reverse)
  generalize htw : p.reverse.takeWhile isLabel = tw at hsplit
  generalize hdw : p.reverse.dropWhile isLabel = dw at hsplit h
  obtain _ | ⟨d, rest⟩ := dw
  · simp at h
  have hd : d = retD := eq_of_isRet (by simpa using h)
  subst hd
  have hlen : p.length = tw.length + 1 + rest.length := by
    have := congrArg List.length hsplit; simp at this; omega
  refine ⟨p.length - 1 - tw.length, ?_, ?_⟩
  · have h1 : p.reverse[tw.length]? = some retD := by rw [← hsplit]; simp
    rw [List.getElem?_reverse (by omega)] at h1
    exact h1
  · intro m hm d hd
    have hm' : m < p.length := by
      rcases Nat.lt_or_ge m p.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hd; cases hd
    have h1 : p.reverse[p.length - 1 - m]? = some d := by
      rw [List.getElem?_reverse (by omega), show p.length - 1 - (p.length - 1 - m) = m by omega]
      exact hd
    rw [← hsplit, List.getElem?_append_left (by omega)] at h1
    have hmem : d ∈ tw := List.mem_of_getElem? h1
    rw [← htw] at hmem
    exact List.all_eq_true.mp List.all_takeWhile _ hmem

theorem mem_labels {p : Program} {l : Kraken.Label} (h : (.label l : Directive) ∈ p) :
    l ∈ Kraken.Program.labels p :=
  List.mem_filterMap.mpr ⟨.label l, h, rfl⟩

/-- A label defined after the last instruction is a trailing label. -/
theorem mem_trailingLabels {p : Program} {L : Nat} (hL : p[L]? = some retD)
    (htrail : ∀ m : Nat, L < m → ∀ d, p[m]? = some d → isLabel d = true)
    {k : Nat} (hk : L < k) {l : Kraken.Label} (hkl : p[k]? = some (.label l)) :
    l ∈ trailingLabels p := by
  have hLlen : L < p.length := (List.getElem?_eq_some_iff.mp hL).1
  have hdecomp : p = p.take L ++ retD :: p.drop (L + 1) := by
    conv => lhs; rw [← List.take_append_drop L p]
    rw [List.drop_eq_getElem_cons hLlen, (List.getElem?_eq_some_iff.mp hL).2]
  have hrev : p.reverse = (p.drop (L + 1)).reverse ++ retD :: (p.take L).reverse := by
    conv => lhs; rw [hdecomp]
    simp
  have hall : ∀ a ∈ (p.drop (L + 1)).reverse, isLabel a = true := by
    intro a ha
    rw [List.mem_reverse] at ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_drop]
    exact htrail _ (by omega) _ (List.getElem?_eq_getElem _)
  unfold trailingLabels
  rw [hrev, List.takeWhile_append_of_pos hall, List.takeWhile_cons_of_neg (by simp [isLabel]),
    List.append_nil]
  apply mem_labels
  rw [List.mem_reverse]
  have : (p.drop (L + 1))[k - (L + 1)]? = some (.label l) := by
    rw [List.getElem?_drop, show L + 1 + (k - (L + 1)) = k by omega]; exact hkl
  exact List.mem_of_getElem? this

/-- Every label an admitted program refers to is defined before its last instruction. -/
theorem used_before_last {p : Program} {L : Nat} (hL : p[L]? = some retD)
    (htrail : ∀ m : Nat, L < m → ∀ d, p[m]? = some d → isLabel d = true)
    (ht : (trailingLabels p).all (· ∉ p.usedLabels) = true)
    (hc : p.usedLabels.all (· ∈ Kraken.Program.labels p) = true)
    {l : Kraken.Label} (hl : l ∈ p.usedLabels) :
    ∃ k, p.findIdx? (·.isLabel l) = some k ∧ k < L := by
  have hlab : l ∈ Kraken.Program.labels p := by simpa using List.all_eq_true.mp hc l hl
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show (p.findIdx? (·.isLabel l)).isSome by
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hlab
    cases d <;> simp_all [List.findIdx?_isSome])
  refine ⟨k, hk, ?_⟩
  obtain ⟨hklen, hkl, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have hkl' : p[k]? = some (.label l) := by
    rw [List.getElem?_eq_getElem hklen]; simpa using hkl
  rcases Nat.lt_trichotomy k L with h | rfl | h
  · exact h
  · rw [hL] at hkl'; cases hkl'
  · have := List.all_eq_true.mp ht l (mem_trailingLabels hL htrail h hkl')
    simp [hl] at this

/-- Every admitted instruction is `ret` or satisfies its row's `StepOK` lemma. -/
theorem instr_stepOK [Labels] {i : Instr} (h : instr i = true) : i = retI ∨ StepOK i := by
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · cases aw <;> simp only [instr] at h <;> try cases h
    rcases op_stepOK o h with ⟨rfl, rfl⟩ | h
    · exact .inl rfl
    · exact .inr h
  · simp [instr] at h

/-- The closed form of §7 for every admitted instruction other than `ret`. -/
theorem quiet_of_instr [Labels] {i : Instr} (h : instr i = true) (hi : i ≠ retI)
    (s : MachineData) (p : Std.Rco Int64) : Quiet s (tree i s p) :=
  ((instr_stepOK h).resolve_left hi).quiet s p

/-- The continuation form of §7 for every admitted instruction other than `ret`. -/
theorem quietK_of_instr [Labels] {i : Instr} (h : instr i = true) (hi : i ≠ retI) : QuietK i :=
  ((instr_stepOK h).resolve_left hi).quietK

theorem eq_of_beq_label {d : Directive} {e : Kraken.Label} (h : (d == .label e) = true) :
    d = .label e := by
  cases d <;> simp_all [BEq.beq, Kraken.instBEqDirective.beq]

theorem of_directive {d : Directive} (h : directive d = true) :
    (∃ l, d = .label l) ∨ ∃ i, d = .instr i ∧ instr i = true := by
  cases d <;> simp_all [directive]

/-- The facts about an admitted program that the first-return theorem uses. -/
theorem shape_of_admits {p : Program} {entry : Kraken.Label} (h : admits p entry = true) :
    p[0]? = some (.label entry) ∧
    (∀ (k : Nat) d, p[k]? = some d → (∃ l, d = .label l) ∨ ∃ i, d = .instr i ∧ instr i = true) ∧
    ∃ L : Nat, p[L]? = some retD ∧
      (∀ m : Nat, L < m → ∀ d, p[m]? = some d → isLabel d = true) ∧
      ∀ l ∈ p.usedLabels, ∃ k, p.findIdx? (·.isLabel l) = some k ∧ k < L := by
  simp only [admits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hhead, hlast⟩, htrail⟩, hdirs⟩, hclosed⟩, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases p with
    | nil => simp at hhead
    | cons d _ =>
      simp only [List.head?_cons] at hhead
      have : (d == .label entry) = true := hhead
      simp [eq_of_beq_label this]
  · intro k d hd
    exact of_directive (List.all_eq_true.mp hdirs d (List.mem_of_getElem? hd))
  · obtain ⟨L, hL, hafter⟩ := last_ret hlast
    exact ⟨L, hL, hafter, fun l hl => used_before_last hL hafter htrail hclosed hl⟩

end AsmExternal.IntProfile
