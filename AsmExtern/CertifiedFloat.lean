/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.FloatProfile

/-!
# The certificate of the float profile

For `@[asm_extern spec] def foo := P` with `spec : ImplementsFloat prog entry foo n`, the attribute
adds

```
theorem foo._asm_verified : AsmExtern.CertifiedFloat lit elit foo n k
```

with `k` the number of stack argument words of `foo`'s signature (`docs/stack.md`).

as `AsmExtern.Certified` does for the integer profile (`docs/floats.md` §8). The layout field is
a Boolean the kernel evaluates (`floatLayoutOk`), from which `mkFloatLayout` builds a well-formed
layout in which the constants start at `2^32`; the non-vacuity theorem
(`ImplementsFloat.exists_run`) uses that layout.
-/

open Kraken (WellFormedLayout)
open Kraken.X64

universe u

@[expose] public section

namespace AsmExtern

/-- The number of instructions of `p`. -/
def instrCount (p : Program) : Nat := (p.filter fun d => d matches .instr _).length

/-- The facts `mkFloatLayout` needs: no `word` directive, the program and its data shorter than
`2^32` (so the layout below does not wrap), and unique labels. -/
def floatLayoutOk (p : Program) : Bool :=
  (p.all fun d => !(d matches .word _ _)) &&
    decide (p.length + (dataBytes p).length < 2 ^ 32) &&
    decide (Kraken.Program.labels p).Nodup

/-- Everything the build relies on, about the literal program `lit` of a `float-v1` routine. -/
structure CertifiedFloat {α : Sort u} [SysVFnF α] (lit : Program) (entry : Kraken.Label) (f : α)
    (stack stackArgs : Nat) : Prop where
  implements : ImplementsFloat lit entry f stack stackArgs
  subset : FloatProfile.admits lit entry stack stackArgs = true
  layout : floatLayoutOk lit = true

end AsmExtern

namespace AsmExtern

/-! ### The layout `mkFloatLayout` -/

/-- The size of a directive when every instruction is one byte long. -/
def unitSize : Directive → Nat
  | .instr _ => 1
  | .label _ => 0
  | .byteArray a => a.size
  | .word b _ => b

/-- The number of bytes before the first data directive, when every instruction is one byte. -/
def codeSize (p : Program) : Nat := ((p.take (dataIdx p)).map unitSize).sum

/-- One-byte instructions, placed so that the first data directive is at `2^32`. -/
@[reducible] def floatLayout (p : Program) : Kraken.Layout p where
  start := Int64.ofNat (2 ^ 32) - Int64.ofNat (codeSize p)
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

theorem ByteArray.length_toList (a : ByteArray) : a.toList.length = a.size := by
  suffices ∀ i r, (ByteArray.toList.loop a i r).length = r.length + (a.size - i) by
    simpa [ByteArray.toList] using this 0 []
  intro i r
  fun_induction ByteArray.toList.loop a i r with
  | case1 i r h ih => rw [ih]; simp; omega
  | case2 i r h => simp; omega

theorem floatLayout_size (p : Program) (i : Nat) (hi : i < p.length) :
    (floatLayout p).size i = unitSize p[i] := by
  unfold Kraken.Layout.size
  rw [List.getElem?_eq_getElem hi]
  cases p[i] <;> rfl

theorem floatLayout_map_size (p : Program) :
    (p.toExecutable (l := floatLayout p)).program.map (·.size) = p.map unitSize := by
  apply List.ext_getElem (by simp [Kraken.Layout.apply])
  intro i h1 h2
  simp only [Kraken.Layout.apply, List.getElem_map, List.getElem_mapIdx]
  exact floatLayout_size p i (by simpa using h2)

theorem floatLayout_sizeBefore (p : Program) (n : Nat) :
    (p.toExecutable (l := floatLayout p)).sizeBefore n = ((p.take n).map unitSize).sum := by
  unfold Kraken.Executable.sizeBefore
  rw [List.map_take, floatLayout_map_size, ← List.map_take]

/-- In `floatLayout`, the data starts at `2^32`. -/
theorem floatLayout_addrOf_dataIdx (p : Program) :
    (p.toExecutable (l := floatLayout p)).addrOf (dataIdx p) = Int64.ofNat (2 ^ 32) := by
  unfold Kraken.Executable.addrOf
  rw [floatLayout_sizeBefore]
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
    | instr => simp only [unitSize, List.length_nil]; omega
    | label => simp only [unitSize, List.length_nil]; omega
    | byteArray a => simp only [unitSize, Array.length_toList, ByteArray.size_data]; omega
    | word => simp at hd

/-- With one-byte instructions and no `word` directive, the size is at most the number of
directives plus the number of data bytes (`size_unitLayout_le`, with data). -/
theorem size_floatLayout_le (p : Program) (h : ∀ d ∈ p, !(d matches .word _ _) = true) :
    Kraken.Program.size p (layout := floatLayout p) ≤ p.length + (dataBytes p).length := by
  rw [← Kraken.Program.map_size_toExecutable_eq, floatLayout_map_size]
  exact sum_unitSize_le p h

/-- A well-formed layout for `p`, from `floatLayoutOk`: one-byte instructions, and the data at
`2^32` (`floatLayout_addrOf_dataIdx`). -/
@[instance_reducible] def mkFloatLayout (p : Program) (h : floatLayoutOk p = true) :
    WellFormedLayout p :=
  have h' := h
  { floatLayout p with
    no_overflow := by
      simp only [floatLayoutOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
      exact Nat.lt_of_le_of_lt (size_floatLayout_le p h'.1.1) (by omega)
    unique_labels := by
      simp only [floatLayoutOk, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.2 }

theorem mkFloatLayout_addrOf_dataIdx (p : Program) (h : floatLayoutOk p = true) :
    (p.toExecutable (l := (mkFloatLayout p h).toLayout)).addrOf (dataIdx p) =
      Int64.ofNat (2 ^ 32) :=
  floatLayout_addrOf_dataIdx p

end AsmExtern
