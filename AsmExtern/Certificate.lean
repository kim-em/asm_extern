/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Profile

/-!
# The certificate

For `@[asm_extern spec] def foo := P` with `spec : Implements prog entry foo (stack := n)
(stackArgs := k)`, the attribute adds one theorem

```
theorem foo._asm_verified : AsmExtern.Certified lit elit foo n k
```

where `lit` is the frozen literal of the program (`AsmExtern.reifyProgram`), `elit` the entry
label as a string literal, `n` the stack budget and `k` the number of stack argument words of
`foo`'s signature, as raw numerals. The profile check is with the empty capability set: capability
rows stand only in gated in-place routines (`CertifiedInPlace`). Its type mentions nothing else:
the program is a literal, not a constant whose meaning depends on other declarations. It is
everything the build relies on, about the literal.

The layout field is a Boolean the kernel evaluates (`layoutOk`), from which `mkLayout` builds a
well-formed layout in which the constants start at `2^32`. The non-vacuity theorem
(`Implements.exists_run`) uses that layout, and `Certified.firstReturn` is the first-return
theorem for a certified literal.
-/

open Kraken (WellFormedLayout)
open Kraken.X64

universe u

@[expose] public section

namespace AsmExtern

/-- The number of instructions of `p`. -/
def instrCount (p : Program) : Nat := (p.filter fun d => d matches .instr _).length

/-- The facts `mkLayout` needs: no `word` directive, the program and its data shorter than
`2^32` (so the layout below does not wrap), and unique labels. -/
def layoutOk (p : Program) : Bool :=
  (p.all fun d => !(d matches .word _ _)) &&
    decide (p.length + (dataBytes p).length < 2 ^ 32) &&
    decide (Kraken.Program.labels p).Nodup

/-- Everything the build relies on, about the literal program `lit`: it implements `f` with stack
budget `stack` and `stackArgs` stack argument words, it is admitted by the profile with the empty
capability set (the x86-64-v1 baseline: capability rows need a gate, so only an in-place routine
has them), and it has a well-formed layout (`mkLayout`), so `implements` is not vacuous. -/
structure Certified {α : Sort u} [SysVFn α] (lit : Program) (entry : Kraken.Label) (f : α)
    (stack stackArgs : Nat) : Prop where
  implements : Implements lit entry f stack stackArgs
  subset : Profile.admits lit entry [] stack stackArgs = true
  layout : layoutOk lit = true

end AsmExtern

namespace AsmExtern

/-! ### The layout `mkLayout` -/

/-- The size of a directive when every instruction is one byte long. -/
def unitSize : Directive → Nat
  | .instr _ => 1
  | .label _ => 0
  | .byteArray a => a.size
  | .word b _ => b

/-- The number of bytes before the first data directive, when every instruction is one byte. -/
def codeSize (p : Program) : Nat := ((p.take (dataIdx p)).map unitSize).sum

/-- One-byte instructions, placed so that the first data directive is at `2^32`. -/
@[reducible] def unitLayout (p : Program) : Kraken.Layout p where
  start := Int64.ofNat (2 ^ 32) - Int64.ofNat (codeSize p)
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

theorem ByteArray.length_toList (a : ByteArray) : a.toList.length = a.size := by
  suffices ∀ i r, (ByteArray.toList.loop a i r).length = r.length + (a.size - i) by
    simpa [ByteArray.toList] using this 0 []
  intro i r
  fun_induction ByteArray.toList.loop a i r with
  | case1 i r h ih => rw [ih]; simp; lia
  | case2 i r h => simp; lia

theorem unitLayout_size (p : Program) (i : Nat) (hi : i < p.length) :
    (unitLayout p).size i = unitSize p[i] := by
  unfold Kraken.Layout.size
  rw [List.getElem?_eq_getElem hi]
  cases p[i] <;> rfl

theorem unitLayout_map_size (p : Program) :
    (p.toExecutable (l := unitLayout p)).program.map (·.size) = p.map unitSize := by
  apply List.ext_getElem (by simp [Kraken.Layout.apply])
  intro i h1 h2
  simp only [Kraken.Layout.apply, List.getElem_map, List.getElem_mapIdx]
  exact unitLayout_size p i (by simpa using h2)

theorem unitLayout_sizeBefore (p : Program) (n : Nat) :
    (p.toExecutable (l := unitLayout p)).sizeBefore n = ((p.take n).map unitSize).sum := by
  unfold Kraken.Executable.sizeBefore
  rw [List.map_take, unitLayout_map_size, ← List.map_take]

/-- In `unitLayout`, the data starts at `2^32`. -/
theorem unitLayout_addrOf_dataIdx (p : Program) :
    (p.toExecutable (l := unitLayout p)).addrOf (dataIdx p) = Int64.ofNat (2 ^ 32) := by
  unfold Kraken.Executable.addrOf
  rw [unitLayout_sizeBefore]
  show Int64.ofNat (2 ^ 32) - Int64.ofNat (codeSize p) + Int64.ofNat (codeSize p) = _
  exact Int64.sub_add_cancel _ _

private theorem sum_unitSize_le (p : Program) (h : ∀ d ∈ p, !(d matches .word _ _) = true) :
    (p.map unitSize).sum ≤ p.length + (dataBytes p).length := by
  induction p with
  | nil => simp
  | cons d p ih =>
    have ih := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hd := h d List.mem_cons_self
    have hc : dataBytes (d :: p) = (match (generalizing := false) d with | .byteArray a => a.data.toList | _ => []) ++
        dataBytes p := rfl
    rw [hc, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
    cases d with
    | instr => simp only [unitSize, List.length_nil]; lia
    | label => simp only [unitSize, List.length_nil]; lia
    | byteArray a => simp only [unitSize, Array.length_toList, ByteArray.size_data]; lia
    | word => simp at hd

/-- With one-byte instructions and no `word` directive, the size is at most the number of
directives plus the number of data bytes (`size_unitLayout_le`, with data). -/
theorem size_unitLayout_le (p : Program) (h : ∀ d ∈ p, !(d matches .word _ _) = true) :
    Kraken.Program.size p (layout := unitLayout p) ≤ p.length + (dataBytes p).length := by
  rw [← Kraken.Program.map_size_toExecutable_eq, unitLayout_map_size]
  exact sum_unitSize_le p h

/-- A well-formed layout for `p`, from `layoutOk`: one-byte instructions, and the data at
`2^32` (`unitLayout_addrOf_dataIdx`). -/
@[instance_reducible] def mkLayout (p : Program) (h : layoutOk p = true) :
    WellFormedLayout p :=
  have h' := h
  { unitLayout p with
    no_overflow := by
      simp only [layoutOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
      exact Nat.lt_of_le_of_lt (size_unitLayout_le p h'.1.1) (by lia)
    unique_labels := by
      simp only [layoutOk, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.2 }

theorem mkLayout_addrOf_dataIdx (p : Program) (h : layoutOk p = true) :
    (p.toExecutable (l := (mkLayout p h).toLayout)).addrOf (dataIdx p) =
      Int64.ofNat (2 ^ 32) :=
  unitLayout_addrOf_dataIdx p

end AsmExtern
