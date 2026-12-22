/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Limbs

/-!
# Limb loops with a word of carry, for `mul1` and `addmul1`

The prototypes of `mul1` (`Mul1.lean`) and `addmul1` (`AddMul1.lean`) are `proto op` for a limb
operation `op i c`, which gives limb `i` of the result and the carry out of it from the carry `c`
into it. Unlike in `addN` and `subN` (`Limbs.lean`), the carry is a word: the high word of a
product plus the carries of the additions. This module has what the proofs share: the limbs of
the result as bytes (`upTo`, `proto_eq`) and the read span of the body (`rdS`).
-/

open Kraken.X64 AsmExtern
open AsmExternTests.Limbs hiding go upTo length_upTo go_upTo proto_eq proto_size

@[expose] public section

namespace AsmExternTests.WordLimbs

/-- A limb operation: from the index `i` of a limb and the carry `c` into it, the limb of the
result and the carry out. -/
abbrev LimbOp := Nat → UInt64 → UInt64 × UInt64

/-- Limbs `i` to `n - 1` of the result of `op`, with the carry `c` into limb `i`, written into
`r`, and the carry out of limb `n - 1` written into limb `n`. -/
def go (op : LimbOp) (n i : Nat) (c : UInt64) (r : ByteArray) : ByteArray :=
  if i < n then
    let q := op i c
    go op n (i + 1) q.2 (setLimb r i q.1)
  else setLimb r n c
termination_by n - i

/-- `r` holds `n + 1` limbs, `n = r.size / 8 - 1`: limbs `0` to `n - 1` of the result of `op`,
with no carry into limb 0, and the carry out in limb `n`. The prototype works on a copy of `r`
(`extract` allocates), so the fallback never returns its argument. -/
def proto (op : LimbOp) (r : ByteArray) : ByteArray :=
  go op (r.size / 8 - 1) 0 0 (r.extract 0 r.size)

/-- The bytes of limbs `0` to `i - 1` of the result of `op`, and the carry out of limb `i - 1`. -/
def upTo (op : LimbOp) : Nat → List UInt8 × UInt64
  | 0 => ([], 0)
  | i + 1 =>
    let p := upTo op i
    let q := op i p.2
    (p.1 ++ leBytes 8 q.1, q.2)

theorem length_upTo (op : LimbOp) (i : Nat) : (upTo op i).1.length = 8 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [upTo, ih, length_leBytes]; lia

/-- `go` from limb `i`, with the limbs below `i` already written, is the whole result. -/
theorem go_upTo (op : LimbOp) (n : Nat) (rb : List UInt8) (hrb : rb.length = 8 * (n + 1))
    (i : Nat) (hi : i ≤ n) :
    go op n i (upTo op i).2 ⟨((upTo op i).1 ++ rb.drop (8 * i)).toArray⟩ =
      ⟨((upTo op n).1 ++ leBytes 8 (upTo op n).2).toArray⟩ := by
  have hl := length_upTo op i
  induction h : n - i generalizing i with
  | zero =>
    obtain rfl : i = n := by lia
    rw [go]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [setLimb_data _ _ (by simp [hl]; lia)]
    simp [hl, List.drop_append, hrb]
    lia
  | succ k ih =>
    rw [go]
    simp only [show i < n by lia, ↓reduceIte]
    rw [setLimb_data _ _ (by simp [hl]; lia),
      ← ih (i + 1) (by lia) (length_upTo op (i + 1)) (by lia)]
    have h8 : 8 * (i + 1) = 8 * i + 8 := by lia
    simp [hl, List.drop_append, upTo, List.drop_eq_nil_of_le, h8]

/-- The prototype's result, when `r` holds `n + 1` limbs. -/
theorem proto_eq (op : LimbOp) (r : ByteArray) (n : Nat) (hr : r.size = 8 * (n + 1)) :
    (proto op r).data.toList = (upTo op n).1 ++ leBytes 8 (upTo op n).2 := by
  obtain ⟨⟨rb⟩⟩ := r
  have hn : (8 * (n + 1)) / 8 - 1 = n := by lia
  simp only [ByteArray.size, Array.size] at hr
  have := go_upTo op n rb hr 0 (Nat.zero_le _)
  simp only [upTo, List.nil_append, Nat.mul_zero, List.drop_zero] at this
  rw [proto, ByteArray.extract_zero_size]
  simp only [ByteArray.size, Array.size, hr, hn, this]

theorem proto_size (op : LimbOp) (r : ByteArray) (n : Nat) (hr : r.size = 8 * (n + 1)) :
    (proto op r).size = r.size := by
  have := congrArg List.length (proto_eq op r n hr)
  simp only [Array.length_toList, ByteArray.size_data, List.length_append, length_upTo,
    length_leBytes] at this
  lia

/-- The read span of the body: `m_size` of `r` and `x`, and the data of `x`. -/
abbrev rdS (p px : BitVec 64) (x : ByteArray) : BitVec 64 → Prop := fun a =>
  Region (p + 8) 8 a ∨ Region (px + 8) 8 a ∨ Region (px + 24) x.size a

end AsmExternTests.WordLimbs
