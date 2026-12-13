/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.SysV

/-!
# A well-formed layout for a literal program

`Implements` quantifies over `[WellFormedLayout prog]`. If no such layout exists (for example
because a label is defined twice), the quantifier is empty and the statement is vacuous. This file
builds a layout from three facts that the kernel can decide on a literal program: it has no data
directives, it has fewer than `2^64` directives, and its labels are distinct. The first two are
linear in the number of directives. The third is quadratic in the number of labels.

The start address and the instruction sizes do not matter for non-vacuity, since `Implements`
quantifies over all of them, so `unitLayout` places the program at `0` with every instruction one
byte long.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.X64

@[expose] public section

namespace AsmExternal

/-- The layout at address `0` in which every instruction is one byte long. -/
@[reducible] def unitLayout (p : Program) : Layout p where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

/-- Directives that occupy bytes without being instructions. -/
def Directive.isData : Directive → Bool
  | .byteArray _ | .word _ _ => true
  | _ => false

private theorem sum_le_length (l : List Nat) (h : ∀ x ∈ l, x ≤ 1) : l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

/-- Without data directives, the unit layout's size is at most the number of directives. -/
theorem size_unitLayout_le (p : Program) (h : ∀ d ∈ p, Directive.isData d = false) :
    Kraken.Program.size p (layout := unitLayout p) ≤ p.length := by
  unfold Kraken.Program.size
  have hl : (p.mapIdx fun idx _ => (unitLayout p).size idx).length = p.length := by simp
  rw [← hl]
  apply sum_le_length
  intro x hx
  rw [List.mem_mapIdx] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  unfold Kraken.Layout.size
  rw [List.getElem?_eq_getElem hi]
  have hd := h p[i] (List.getElem_mem hi)
  split
  · exact Nat.le_refl 1
  · exact Nat.zero_le _
  · rename_i heq; rw [Option.some.inj heq] at hd; simp [Directive.isData] at hd
  · rename_i heq; rw [Option.some.inj heq] at hd; simp [Directive.isData] at hd
  · exact Nat.zero_le _

/-- A well-formed layout for `p`, from three facts that `decide` checks on a literal program: the
first two in time linear in the number of directives, the third (`Nodup`) in time quadratic in
the number of labels. (Deciding `Program.size p < 2^64` directly is quadratic in the number of
directives, through the indexing in `Layout.size`.) -/
@[instance_reducible] def mkLayout (p : Program)
    (hdata : (p.all fun d => !Directive.isData d) = true) (hlen : p.length < 2 ^ 64)
    (hlabels : (Kraken.Program.labels p).Nodup) : WellFormedLayout p :=
  { unitLayout p with
    no_overflow := Nat.lt_of_le_of_lt (size_unitLayout_le p (by simpa using hdata)) hlen
    unique_labels := hlabels }

end AsmExternal
