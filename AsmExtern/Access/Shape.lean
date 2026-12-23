/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Moves
public import AsmExtern.Access.Frames
public import AsmExtern.Access.Steps
public import AsmExtern.Certificate

/-!
# The shape of an admitted program

From `Profile.admits p entry caps = true`: `p = code p ++ tail p`; the entry label is the first
directive; `code p` ends with `ret`, passes the frame check (`codeOk`), and so contains only labels
and instructions, and no data;
`tail p` contains only labels and data. In any well-formed layout, the data block `Consts p` starts
at the address of the end of the code, and each tail label `L` with data offset `o` is at that
address plus `o` (`labelsOK`), so a constant operand reads inside `Consts p`.
-/

open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile


/-! ### Lists -/

theorem code_append_tail (p : Program) : code p ++ tail p = p := by
  unfold code tail
  rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

theorem isTail_of_mem_tail {p : Program} {d : Directive} (h : d ∈ tail p) : isTail d = true := by
  unfold tail at h
  rw [List.mem_reverse] at h
  exact List.all_eq_true.mp List.all_takeWhile _ h

theorem isData_eq_false_of_code {d : Directive}
    (h : (∃ l, d = .label l) ∨ (∃ i, d = .instr i)) : Directive.isData d = false := by
  rcases h with ⟨l, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem dataBytes_append (a b : Program) : dataBytes (a ++ b) = dataBytes a ++ dataBytes b := by
  simp [dataBytes]

theorem dataBytes_eq_nil {c : Program} (h : ∀ d ∈ c, Directive.isData d = false) :
    dataBytes c = [] := by
  unfold dataBytes
  rw [List.flatMap_eq_nil_iff]
  intro d hd
  have := h d hd
  cases d <;> simp_all [Directive.isData]

theorem go_none (l : Kraken.Label) :
    ∀ (ds : Program) (n : Nat), labelOffset.go l ds n = none → (.label l : Directive) ∉ ds := by
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro n h hm
    cases d with
    | label l' =>
      simp only [labelOffset.go] at h
      split at h
      · cases h
      · rename_i hne
        rcases List.mem_cons.mp hm with he | he
        · cases he; exact hne rfl
        · exact ih n h he
    | byteArray a =>
      simp only [labelOffset.go] at h
      rcases List.mem_cons.mp hm with he | he
      · cases he
      · exact ih _ h he
    | instr i =>
      simp only [labelOffset.go] at h
      rcases List.mem_cons.mp hm with he | he
      · cases he
      · exact ih _ h he
    | word b e =>
      simp only [labelOffset.go] at h
      rcases List.mem_cons.mp hm with he | he
      · cases he
      · exact ih _ h he

theorem go_some (l : Kraken.Label) :
    ∀ (ds : Program) (n o : Nat), labelOffset.go l ds n = some o → (∀ d ∈ ds, isTail d = true) →
      ∃ j, ds[j]? = some (.label l) ∧ (∀ j' < j, ds[j']? ≠ some (.label l)) ∧
        n + ((ds.take j).map unitSize).sum = o := by
  intro ds
  induction ds with
  | nil => simp [labelOffset.go]
  | cons d ds ih =>
    intro n o h ht
    have ht' : ∀ d ∈ ds, isTail d = true := fun d hd => ht d (List.mem_cons_of_mem _ hd)
    cases d with
    | label l' =>
      simp only [labelOffset.go] at h
      split at h
      · rename_i he
        subst he
        cases h
        exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
      · rename_i hne
        obtain ⟨j, hj, hfirst, hsum⟩ := ih n o h ht'
        refine ⟨j + 1, hj, fun j' hj' => ?_, by simpa [unitSize] using hsum⟩
        cases j' with
        | zero => simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq,
            Kraken.Directive.label.injEq]; exact hne
        | succ j' => exact hfirst j' (by lia)
    | byteArray a =>
      simp only [labelOffset.go] at h
      obtain ⟨j, hj, hfirst, hsum⟩ := ih _ o h ht'
      refine ⟨j + 1, hj, fun j' hj' => ?_, ?_⟩
      · cases j' with
        | zero => simp
        | succ j' => exact hfirst j' (by lia)
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons, unitSize]; lia
    | instr i => simp [isTail] at ht
    | word b e => simp [isTail] at ht

theorem labelOffset_some {t : Program} {l : Kraken.Label} {o : Nat}
    (h : labelOffset t l = some o) (ht : ∀ d ∈ t, isTail d = true) :
    ∃ j, t[j]? = some (.label l) ∧ (∀ j' < j, t[j']? ≠ some (.label l)) ∧
      ((t.take j).map unitSize).sum = o := by
  obtain ⟨j, h1, h2, h3⟩ := go_some l t 0 o h ht
  exact ⟨j, h1, h2, by lia⟩

/-! ### The facts `admits` gives -/

/-- The list-level facts about an admitted program. -/
structure Shape (p : Program) (entry : Kraken.Label) (C : Caps) (S K : Nat := 0)
    (W : Bool := false) :
    Prop where
  head : p[0]? = some (.label entry)
  code_ok : codeOk (tail p) C S K W (labelFrames p S) (code p) (some {}) = true
  last : ∃ c', code p = c' ++ [retD]
  closed : ∀ l ∈ namedLabels p, l ∈ Kraken.Program.labels p
  nodup : (Kraken.Program.labels p).Nodup
  noGate : ∀ l ∈ Kraken.Program.labels p, isGateFlag l = false

theorem shape_of_admitsRows {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat}
    {W : Bool} (h : admitsRows p entry C S K W = true) : Shape p entry C S K W := by
  simp only [admitsRows, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hhead, hlast⟩, hdirs⟩, hclosed⟩, ⟨hnodup, -⟩, hng⟩, -⟩ := h
  refine ⟨?_, hdirs, ?_, fun l hl => by
    simpa using List.all_eq_true.mp hclosed l hl, by simpa using hnodup, fun l hl => by
    simpa using List.any_eq_false.mp (by simpa using hng) l hl⟩
  · cases p with
    | nil => simp at hhead
    | cons d _ =>
      simp only [List.head?_cons] at hhead
      have : (d == .label entry) = true := hhead
      simp [Profile.eq_of_beq_label this]
  · generalize hc : (code p).reverse = r at hlast
    obtain _ | ⟨d, r⟩ := r
    · simp at hlast
    · have hd : d = retD := Profile.eq_of_isRet (by simpa using hlast)
      subst hd
      refine ⟨r.reverse, ?_⟩
      rw [← List.reverse_reverse (code p), hc]
      simp

theorem admitsRows_of_admits {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat}
    {W : Bool} (h : admits p entry C S K W = true) : admitsRows p entry C S K W = true := by
  simp only [admits, Bool.and_eq_true] at h
  exact h.1

theorem shape_of_admits {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (h : admits p entry C S K W = true) : Shape p entry C S K W :=
  shape_of_admitsRows (admitsRows_of_admits h)

/-! ### Addresses -/

theorem sum_unitSize_tail {t : Program} (ht : ∀ d ∈ t, isTail d = true) :
    (t.map unitSize).sum = dataSize t := by
  induction t with
  | nil => rfl
  | cons d t ih =>
    have ih := ih fun d hd => ht d (List.mem_cons_of_mem _ hd)
    have hd := ht d List.mem_cons_self
    have hc : dataBytes (d :: t) = (match (generalizing := false) d with
        | .byteArray a => a.data.toList | _ => []) ++ dataBytes t := rfl
    unfold dataSize at ih ⊢
    rw [hc, List.length_append, List.map_cons, List.sum_cons, ih]
    cases d with
    | label => simp [unitSize]
    | byteArray a => simp [unitSize]
    | instr => simp [isTail] at hd
    | word => simp [isTail] at hd

theorem getElem?_tail (p : Program) (j : Nat) :
    p[(code p).length + j]? = (tail p)[j]? := by
  have h := List.getElem?_append_right (l₁ := code p) (l₂ := tail p)
    (i := (code p).length + j) (by lia)
  rw [code_append_tail] at h
  simpa using h

theorem getElem?_code (p : Program) {k : Nat} (hk : k < (code p).length) :
    p[k]? = (code p)[k]? := by
  have h := List.getElem?_append_left (l₁ := code p) (l₂ := tail p) hk
  rwa [code_append_tail] at h

theorem dataIdx_eq {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W) :
    dataIdx p = (code p).length + dataIdx (tail p) := by
  have h := List.findIdx_append (p := Directive.isData) (l₁ := code p) (l₂ := tail p)
  rw [code_append_tail] at h
  unfold dataIdx
  rw [h, List.findIdx_eq_length.mpr fun d hd => by
    simp [isData_eq_false_of_code (isLabelOrInstr_of_codeOk hs.code_ok d hd)]]
  simp [Nat.add_comm]

theorem dataBytes_eq {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W) :
    dataBytes p = dataBytes (tail p) := by
  have h := dataBytes_append (code p) (tail p)
  rw [code_append_tail] at h
  rw [h, dataBytes_eq_nil fun d hd => isData_eq_false_of_code
    (isLabelOrInstr_of_codeOk hs.code_ok d hd), List.nil_append]

section
variable {p : Program} [L : WellFormedLayout p]

/-- Across the tail, sizes are data sizes. -/
theorem sizeBefore_tail (j : Nat) (hj : j ≤ (tail p).length) :
    p.toExecutable.sizeBefore ((code p).length + j) =
      p.toExecutable.sizeBefore (code p).length + (((tail p).take j).map unitSize).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjl : j < (tail p).length := by lia
    have hpj : p[(code p).length + j]? = some (tail p)[j] := by
      rw [getElem?_tail]; simp
    have hd := isTail_of_mem_tail (List.getElem_mem hjl)
    rw [← Nat.add_assoc, p.toExecutable.sizeBefore_succ (Profile.program_getElem? _ hpj),
      ih (by lia), List.take_add_one, List.getElem?_eq_getElem hjl]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
    congr 2
    unfold Kraken.Layout.size
    rw [hpj]
    generalize (tail p)[j] = d at hd
    cases d <;> simp_all [isTail, unitSize]

theorem addrOf_tail (j : Nat) (hj : j ≤ (tail p).length) :
    p.toExecutable.addrOf ((code p).length + j) =
      p.toExecutable.addrOf (code p).length + .ofNat (((tail p).take j).map unitSize).sum := by
  unfold Kraken.Executable.addrOf
  rw [sizeBefore_tail j hj, Int64.ofNat_add, Int64.add_assoc]

/-- The constants are fewer than `2^64` bytes. -/
theorem dataSize_tail_lt : dataSize (tail p) < 2 ^ 64 := by
  have h := Kraken.Program.sizeBefore_lt p ((code p).length + (tail p).length)
  rw [sizeBefore_tail _ (Nat.le_refl _), List.take_length,
    sum_unitSize_tail fun _ => isTail_of_mem_tail] at h
  lia

/-- The constants start at the end of the code. -/
theorem addrOf_dataIdx {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W) :
    p.toExecutable.addrOf (dataIdx p) = p.toExecutable.addrOf (code p).length := by
  rw [dataIdx_eq hs]
  refine (Profile.addrOf_eq_of_labels (Nat.le_add_right _ _) fun m h1 h2 => ?_).symm
  have hlt : m - (code p).length < (tail p).length := by
    have := List.findIdx_le_length (p := Directive.isData) (xs := tail p)
    unfold dataIdx at h2; lia
  have hpm : p[m]? = some (tail p)[m - (code p).length] := by
    have := getElem?_tail p (m - (code p).length)
    rw [show (code p).length + (m - (code p).length) = m by lia] at this
    rw [this]; simp
  have hnd := List.not_of_lt_findIdx (p := Directive.isData) (xs := tail p)
    (i := m - (code p).length) (by unfold dataIdx at h2; lia)
  have hd := isTail_of_mem_tail (List.getElem_mem hlt)
  rw [hpm]
  generalize (tail p)[m - (code p).length] = d at hd hnd
  cases d <;> simp_all [isTail, Directive.isData]

omit L in
theorem labels_disjoint {l : Kraken.Label} (hn : (Kraken.Program.labels p).Nodup)
    (hc : (.label l : Directive) ∈ code p) (ht : (.label l : Directive) ∈ tail p) : False := by
  rw [← code_append_tail p] at hn
  unfold Kraken.Program.labels at hn
  rw [List.filterMap_append] at hn
  exact (List.nodup_append.mp hn).2.2 l (List.mem_filterMap.mpr ⟨_, hc, rfl⟩) l
    (List.mem_filterMap.mpr ⟨_, ht, rfl⟩) rfl

/-- **The tail labels are at the constants' base plus their offset.** -/
theorem labelsOK {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W) (ext : List (Kraken.Label × Int64)) :
    @LabelsOK (p.toExecutable.labelsWith ext) (tail p)
      (p.toExecutable.addrOf (dataIdx p)).toBitVec := by
  intro l o ho
  obtain ⟨j, hj, hfirst, hsum⟩ := labelOffset_some ho fun _ => isTail_of_mem_tail
  have hjl : j < (tail p).length := (List.getElem?_eq_some_iff.mp hj).1
  have hk : p.findIdx? (·.isLabel l) = some ((code p).length + j) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    have hpj : p[(code p).length + j]? = some (.label l) := by
      rw [getElem?_tail]; exact hj
    have hplen := (List.getElem?_eq_some_iff.mp hpj).1
    refine ⟨hplen, ?_, fun j' hj' hl => ?_⟩
    · rw [(List.getElem?_eq_some_iff.mp hpj).2]; simp [Kraken.Directive.isLabel]
    · have hj'' : p[j']? = some (.label l) := by
        rw [List.getElem?_eq_getElem (by lia)]
        congr 1
        revert hl
        generalize p[j'] = d
        cases d <;> simp [Kraken.Directive.isLabel]
      rcases Nat.lt_or_ge j' (code p).length with h | h
      · rw [getElem?_code p h] at hj''
        exact labels_disjoint hs.nodup (List.mem_of_getElem? hj'') (List.mem_of_getElem? hj)
      · rw [show j' = (code p).length + (j' - (code p).length) by lia, getElem?_tail] at hj''
        exact hfirst _ (by lia) hj''
  rw [Labels.label!_of_label? (Kraken.label?_labelsWith_eq_some_addrOf hk ext),
    addrOf_tail j (by lia),
    addrOf_dataIdx hs, hsum, Int64.toBitVec_add, Int64.toBitVec_ofNat']

/-- The constant-load facts, in every well-formed layout. -/
theorem constsOK {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W) (ext : List (Kraken.Label × Int64)) :
    @ConstsOK (p.toExecutable.labelsWith ext) (tail p)
      (p.toExecutable.addrOf (dataIdx p)).toBitVec :=
  ⟨labelsOK hs ext, Nat.le_of_lt dataSize_tail_lt⟩

/-- Every label that a gate read names is a gate flag. -/
theorem isGateFlag_of_isGateD {d : Directive} (h : isGateD d = true) :
    ∀ l ∈ d.usedLabels, isGateFlag l = true := by
  unfold isGateD at h
  split at h
  · intro l hl
    simp [Directive.usedLabels, Instr.usedLabels, Operation.usedLabels, RegOrMem.usedLabels,
      AddrExpr.usedLabels, ConstExpr.usedLabels, Operand.usedLabels] at hl
    subst hl
    exact h
  · cases h

omit L in
/-- A label that is not a gate flag, named by a directive of `p`, is one of `namedLabels p`. -/
theorem mem_namedLabels {d : Directive} (hd : d ∈ p) {l : Kraken.Label} (hl : l ∈ d.usedLabels)
    (hg : isGateFlag l = false) : l ∈ namedLabels p := by
  have hnd : isGateD d = false := by
    cases h : isGateD d
    · rfl
    · exact absurd (isGateFlag_of_isGateD h l hl) (by simp [hg])
  exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnd]⟩, hl⟩

omit L in
/-- A label that an integer instruction names (so not a tail label) is defined in the code. -/
theorem code_label {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W)
    {l : Kraken.Label}
    (hl : l ∈ namedLabels p) (hn : labelOffset (tail p) l = none) :
    ∃ k, p.findIdx? (·.isLabel l) = some k ∧ k < (code p).length := by
  have hlab := hs.closed l hl
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show (p.findIdx? (·.isLabel l)).isSome by
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hlab
    cases d <;> simp_all [List.findIdx?_isSome])
  refine ⟨k, hk, Nat.lt_of_not_le fun hge => ?_⟩
  obtain ⟨hklen, hkl, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have hkl' : p[k]? = some (.label l) := by
    rw [List.getElem?_eq_getElem hklen]
    congr 1
    revert hkl
    generalize p[k] = d
    cases d <;> simp [Kraken.Directive.isLabel]
  rw [show k = (code p).length + (k - (code p).length) by lia, getElem?_tail] at hkl'
  exact go_none l _ 0 hn (List.mem_of_getElem? hkl')

end

end AsmExtern.Profile
