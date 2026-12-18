/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import AsmExtern.Access.Reads
public import LeanFFICore
import all Kraken.Separation
import all Kraken.Mem
import all Kraken.X64.Semantics
import all Kraken.X64.BitVec

/-!
# Borrowed Lean objects

An `@&` argument of a type that Lean passes as an object (`ByteArray`, `FloatArray`, `String`,
`Array UInt64`, …) is a pointer `p : lean_object*`, in the next INTEGER register (or stack word).
The callee may only read the object, so the model is a read-only fact about the entry memory, not
owned memory. It is stated with the definitions of `leanffi_core` (the library `LeanFFICore` of
kim-em/lean-ffi-proofs), the model of Lean objects that the other FFI proofs share:

* `memReader m`, the byte reader of a Kraken memory `m`: the byte at each address below `2 ^ 64`
  that `m` holds.
* `ByteArray.At p b m`, `FloatArray.At`, `String.At` and `Array.At`: `p.toNat ⇝[memReader m] b`,
  `leanffi_core`'s assertion (`ValueAt`) that some heap `H` (`LeanHeap`) holds a representation of
  `b` at `p` (`IsByteArray H p b`, `IsFloatArray`, `IsString`, `IsArray`), and that `memReader m`
  is a view of `H` from the root `p` (`EncodesView H (· = p) (memReader m)`): it agrees with a
  byte encoding of `H` on the footprint of every object reached from `p` through array elements.
  The footprint (`Obj.footprint`) is `m_size` at `p + 8`, `m_length` at `p + 24` for a string, the
  data (at `p + 24`, or `p + 32` for a string), and the payload at offset 8 of each box an array
  element points to. It leaves out every header byte (in particular the reference count `m_rc`,
  which other threads may change), `m_capacity`, the bytes after the last element, and the NUL
  after a string's bytes. Outside the footprint the memory need hold nothing. The facts do not
  separate: two arguments may be the same object.
* The API of each fact: `.part`, the same fact about a memory that a part of it holds; `.unique`,
  at most one value at `p`; and `.foot`, the footprint as separating facts about Kraken's memory
  (`m =⋆ Eq (bs.At a) ⋆ R`) and the bounds of the address, which is what `kstep` reads. For a
  `ByteArray` with bytes `bs`: `p` is not zero, 8-aligned, and `p + 24 + bs.length ≤ 2 ^ 64`; the
  eight little-endian bytes of `bs.length` are at `p + 8` and `bs` at `p + 24`. A `FloatArray`
  has words `ws` there, one binary64 encoding of each element (any NaN encoding may be stored, as
  for a `Float` argument); a `String` has `m_size` (the number of bytes plus one) at `p + 8`,
  `m_length` at `p + 24` and its UTF-8 bytes at `p + 32`; an `Array` has one word per element at
  `p + 24`, the boxed element (`SysVBoxed.Foot`): `2 * x + 1` for a `UInt8` or a `UInt32`, and
  for a `UInt64` or a `Float` a pointer to a box whose eight bytes at offset 8 are the value (for
  a `Float`, one of its encodings). The read lemmas of `leanffi_core` (`ValueAt.byteArray_size`,
  …) state the same footprint over `memReader m`.
* `SysVObj` and `SysVObj.Lawful`, the ABI's dispatch from an argument type to its fact and its
  API, used by `SysVFn` and `asm_exec`.

An object argument contributes to both parts of `SysVFn`: `Pre` asks that the caller's frame
holds some value of the type at the pointer, and `Spec` holds for every value the entry memory
holds there.
-/

open Kraken.X64
open LeanFFI (ByteReader BytesAt WordAt EncodesView IsByteArray IsFloatArray IsString IsArray
  LeanHeap LeanRepr ValueAt leBytes)

universe u

@[expose] public section

namespace AsmExtern

/-! ### The byte reader of a Kraken memory -/

/-- The byte reader of the memory `m`: the byte `m` holds at each address below `2 ^ 64`. This is
the reader that `ByteArray.At` and the other object facts give to `leanffi_core`'s `ValueAt`. -/
def memReader (m : Mem 64) : ByteReader := fun a =>
  if a < 2 ^ 64 then m[BitVec.ofNat 64 a]? else none

/-- The memory `m'` is a part of `m`. -/
def Part (m' m : Mem 64) : Prop := ∃ F : Mem 64 → Prop, m =⋆ Eq m' ⋆ F

theorem Part.right {P Q : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ Q) :
    ∃ m', Q m' ∧ Part m' m := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := h
  refine ⟨y, hy, P, ?_⟩
  rw [Std.ExtHashMap.sep_comm]
  exact ⟨x, y, hu, hd, hx, rfl⟩

theorem Part.trans {a b c : Mem 64} (h1 : Part a b) (h2 : Part b c) : Part a c := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨G, hG⟩ := h2
  refine ⟨F ⋆ G, ?_⟩
  rw [← Std.ExtHashMap.sep_assoc]
  exact Std.ExtHashMap.sep_mono (fun m0 (h : b = m0) => h ▸ hF) (fun _ h => h) hG

/-- A memory holds every byte that one of its parts holds. -/
theorem Part.get? {m' m : Mem 64} (hp : Part m' m) {k : BitVec 64} {b : UInt8}
    (h : m'[k]? = some b) : m[k]? = some b := by
  obtain ⟨F, x, y, hu, hd, hx, -⟩ := hp
  subst hu hx
  have hk : k ∈ m' := by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, h]; rfl
  have hy : k ∉ y := fun hy =>
    Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hy⟩)
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_right hy, h]

theorem memReader_part {m' m : Mem 64} (hp : Part m' m) :
    ∀ a b, memReader m' a = some b → memReader m a = some b := by
  intro a b h
  unfold memReader at h ⊢
  split at h
  · rw [ite_eq_left ‹_›]; exact hp.get? h
  · cases h

/-- The bytes of a little-endian word, as `leanffi_core` and Kraken write them. -/
theorem leBytes_eq_toBytes (n v : Nat) : leBytes n v = Int.toBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [leBytes, Int.toBytes, ih]
    congr 1

/-- The address `a + i`, below `2 ^ 64`, as a `BitVec`. -/
theorem ofNat_add_toNat (a : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  lia

/-- The bytes that a separating fact puts at `a`, read back. -/
theorem bytesAt_of_sep {bs : List UInt8} {a : BitVec 64} {m : Mem 64} {R : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (hn : a.toNat + bs.length ≤ 2 ^ 64) :
    BytesAt (memReader m) a.toNat bs := by
  intro i hi
  obtain ⟨x, y, hu, hd, rfl, -⟩ := h
  subst hu
  have hx := get?_At_idx bs a i (by lia) (by lia)
  rw [List.getElem?_eq_getElem hi, Std.ExtHashMap.get?_eq_getElem?] at hx
  have hmem : a + BitVec.ofNat 64 i ∈ bs.At a := by
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hx]; rfl
  have hy : a + BitVec.ofNat 64 i ∉ y := fun hy =>
    Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem, hy⟩)
  simp only [memReader, ite_eq_left (show a.toNat + i < 2 ^ 64 by lia), ofNat_add_toNat]
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union_of_not_mem_right hy, hx]

/-- Bytes that the reader of `m` holds at `a`, without wrapping around the address space, as a
separating fact: `m` is the bytes and the rest of `m`. -/
theorem sep_of_bytesAt {bs : List UInt8} {a : BitVec 64} {m : Mem 64}
    (h : BytesAt (memReader m) a.toNat bs) (hn : a.toNat + bs.length ≤ 2 ^ 64) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (bs.At a) ⋆ R := by
  have hlen : bs.length ≤ 2 ^ 64 := by lia
  -- A key of `bs.At a` is `a + i` for an index `i` of `bs`, whose byte `m` holds.
  have key : ∀ k ∈ bs.At a, m[k]? = (bs.At a)[k]? := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a k).mp hk
    have e := h i hi
    simp only [memReader, ite_eq_left (show a.toNat + i < 2 ^ 64 by lia), ofNat_add_toNat] at e
    rw [e, get?_At bs a _ hlen, BitVec.add_comm a, BitVec.add_sub_cancel]
    have : (BitVec.ofNat 64 i).toNat = i := by simp only [BitVec.toNat_ofNat]; lia
    rw [this, List.getElem?_eq_getElem hi]
  refine ⟨Eq (m.filter fun k _ => !(bs.At a).contains k), bs.At a, _, ?_, ?_, rfl, rfl⟩
  · apply Std.ExtHashMap.ext_getElem?
    intro k
    rw [Std.ExtHashMap.union_eq]
    by_cases hk : k ∈ bs.At a
    · have hnf : k ∉ m.filter fun k _ => !(bs.At a).contains k := by
        rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_filter']
        simp [Std.ExtHashMap.contains_iff_mem.mpr hk]
      rw [Std.ExtHashMap.getElem?_union_of_not_mem_right hnf, key k hk]
    · rw [Std.ExtHashMap.getElem?_union_of_not_mem_left hk, Std.ExtHashMap.getElem?_filter']
      have : (bs.At a).contains k = false := by
        rw [Bool.eq_false_iff]; intro hc; exact hk (Std.ExtHashMap.contains_iff_mem.mp hc)
      cases m[k]? <;> simp [this]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
    rintro ⟨hk, h2⟩
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_filter'] at h2
    simp [Std.ExtHashMap.contains_iff_mem.mpr hk] at h2

/-- No bytes, as a separating fact. -/
theorem sep_nil (a : BitVec 64) (m : Mem 64) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (([] : List UInt8).At a) ⋆ R := by
  have h0 : ([] : List UInt8).At a = ∅ := by simp [List.At]
  have he : (Eq (∅ : Mem 64)) = Std.ExtHashMap.emp :=
    funext fun _ => propext ⟨fun h => h.symm, fun h => h.symm⟩
  exact ⟨Eq m, by rw [h0, he, Std.ExtHashMap.emp_sep]⟩

/-- A memory holds the bytes that one of its parts holds. -/
theorem sep_of_sep_right {bs : List UInt8} {a : BitVec 64} {m : Mem 64} {P Q : Mem 64 → Prop}
    (hm : m =⋆ P ⋆ Q) (hq : ∀ m', Q m' → ∃ R : Mem 64 → Prop, m' =⋆ Eq (bs.At a) ⋆ R) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (bs.At a) ⋆ R := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := hm
  obtain ⟨R, hR⟩ := hq y hy
  refine ⟨P ⋆ R, ?_⟩
  have h1 : m =⋆ P ⋆ (Eq (bs.At a) ⋆ R) :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun m0 (h : y = m0) => h ▸ hR) ⟨x, y, hu, hd, hx, rfl⟩
  rwa [Std.ExtHashMap.sep_comm_l] at h1

/-- `sep_of_bytesAt` at an offset `k < 2 ^ 64` from `p`. -/
theorem sep_of_bytesAt_off {bs : List UInt8} {p : BitVec 64} {k : Nat} {m : Mem 64}
    (h : BytesAt (memReader m) (p.toNat + k) bs) (hn : p.toNat + k + bs.length ≤ 2 ^ 64)
    (hk : k < 2 ^ 64 := by decide) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (bs.At (p + BitVec.ofNat 64 k)) ⋆ R := by
  cases bs with
  | nil => exact sep_nil _ m
  | cons b bs =>
    have e : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
      simp only [List.length_cons] at hn
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) hk,
        Nat.mod_eq_of_lt (by lia)]
    exact sep_of_bytesAt (e ▸ h) (by rw [e]; exact hn)

/-- The words `ws` as bytes (`leanffi_core`'s `wordBytes`), with one word. -/
theorem wordBytes_cons (w : UInt64) (ws : List UInt64) :
    LeanFFI.wordBytes ((w :: ws).map UInt64.toNat) =
      Int.toBytes 8 w.toNat ++ LeanFFI.wordBytes (ws.map UInt64.toNat) := by
  simp [LeanFFI.wordBytes, leBytes_eq_toBytes]

/-- The eight bytes of word `i`. -/
theorem wordBytes_slice (ws : List UInt64) (i : Nat) (hi : i < ws.length) :
    ((LeanFFI.wordBytes (ws.map UInt64.toNat)).drop (8 * i)).take 8 = Int.toBytes 8 ws[i].toNat := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    rw [wordBytes_cons]
    cases i with
    | zero => simp [Int.toBytes_length]
    | succ i =>
      rw [show 8 * (i + 1) = 8 + 8 * i by lia, ← List.drop_drop,
        List.drop_left' (Int.toBytes_length _ _)]
      exact ih i (by simp at hi; lia)

/-! ### Object representations -/

/-- The representation of an element of an `Array` (`lean_array_object`, whose elements are
`lean_object*` words), as `asm_exec` reads it: `Foot w x m` says what the memory `m` holds for the
word `w` that stands for `x`. `SysVBoxed.Lawful.foot` proves it from `leanffi_core`'s
`LeanRepr.boxed`. -/
class SysVBoxed (α : Type) where
  Foot : UInt64 → α → Mem 64 → Prop

/-- A `UInt8` element is a boxed scalar (`lean_box`): the word is `2 * x + 1`. -/
instance instSysVBoxedUInt8 : SysVBoxed UInt8 := ⟨fun w x _ => w.toNat = 2 * x.toNat + 1⟩

/-- A `UInt32` element is a boxed scalar (`lean_box_uint32`): the word is `2 * x + 1`. -/
instance instSysVBoxedUInt32 : SysVBoxed UInt32 := ⟨fun w x _ => w.toNat = 2 * x.toNat + 1⟩

/-- A `UInt64` element is a pointer `w` to a box (`lean_box_uint64`) whose eight bytes at `w + 8`
are the value: `w` is not zero, 8-aligned, and the box's sixteen bytes do not wrap around the
address space. -/
instance instSysVBoxedUInt64 : SysVBoxed UInt64 :=
  ⟨fun w v m => (w.toBitVec ≠ 0 ∧ w.toBitVec.toNat % 8 = 0 ∧ w.toBitVec.toNat + 16 ≤ 2 ^ 64) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 v.toNat).At (w.toBitVec + 8)) ⋆ R⟩

/-- A `Float` element is a pointer to a box (`lean_box_float`) holding one of its binary64
encodings: as for a `Float` argument, a NaN may be stored with any sign and payload. -/
instance instSysVBoxedFloat : SysVBoxed Float :=
  ⟨fun w x m => ∃ v : UInt64, Float.ofBits v = x ∧
    (w.toBitVec ≠ 0 ∧ w.toBitVec.toNat % 8 = 0 ∧ w.toBitVec.toNat + 16 ≤ 2 ^ 64) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 v.toNat).At (w.toBitVec + 8)) ⋆ R⟩

/-- What a proof needs of an element type: `SysVBoxed.Foot` holds of every word that represents
an element in a heap that the memory is a view of, and a view determines the element
(`LeanRepr.ViewUnique`). -/
structure SysVBoxed.Lawful (α : Type) [LeanRepr α] [SysVBoxed α] : Prop where
  foot : ∀ {H : LeanHeap} {roots : Nat → Prop} {m : Mem 64} {w : Nat} {x : α},
    EncodesView H roots (memReader m) → H.Reaches roots w → w < 2 ^ 64 → LeanRepr.boxed H x w →
      SysVBoxed.Foot (UInt64.ofNat w) x m
  unique : LeanRepr.ViewUnique α

/-! ### The object facts -/

/-- The memory `m` holds a `ByteArray` `b` at `p`: `p.toNat ⇝[memReader m] b`, `leanffi_core`'s
assertion that the reader of `m` is a view, from `p`, of a heap holding `b` there. -/
def _root_.ByteArray.At (p : BitVec 64) (b : ByteArray) (m : Mem 64) : Prop :=
  p.toNat ⇝[memReader m] b

/-- The memory `m` holds a `FloatArray` `a` at `p` (`p.toNat ⇝[memReader m] a`). -/
def _root_.FloatArray.At (p : BitVec 64) (a : FloatArray) (m : Mem 64) : Prop :=
  p.toNat ⇝[memReader m] a

/-- The memory `m` holds a `String` `s` at `p` (`p.toNat ⇝[memReader m] s`). -/
def _root_.String.At (p : BitVec 64) (s : String) (m : Mem 64) : Prop :=
  p.toNat ⇝[memReader m] s

/-- The memory `m` holds an `Array` `xs` at `p` (`p.toNat ⇝[memReader m] xs`): its elements as
`LeanRepr` represents them, a boxed scalar or a pointer to a box. -/
def _root_.Array.At {α : Type} [LeanRepr α] (p : BitVec 64) (xs : Array α) (m : Mem 64) : Prop :=
  p.toNat ⇝[memReader m] xs

/-- A word at `p + k`, of an object whose footprint ends below `2 ^ 64`, as a separating fact. -/
theorem sep_of_wordAt {p : BitVec 64} {n k : Nat} {m : Mem 64}
    (h : WordAt (memReader m) (p.toNat + k) n) (hn : p.toNat + k + 8 ≤ 2 ^ 64)
    (hk : k < 2 ^ 64 := by decide) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 n).At (p + BitVec.ofNat 64 k)) ⋆ R := by
  unfold WordAt at h
  rw [leBytes_eq_toBytes] at h
  exact sep_of_bytesAt_off h (by rw [Int.toBytes_length]; exact hn) hk

section
variable {p : BitVec 64} {m m' : Mem 64}

/-- A memory holds the `ByteArray` that one of its parts holds. -/
theorem _root_.ByteArray.At.part {b : ByteArray} (h : ByteArray.At p b m') (hp : Part m' m) :
    ByteArray.At p b m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `ByteArray` at `p`. -/
theorem _root_.ByteArray.At.unique {b c : ByteArray} (h : ByteArray.At p b m)
    (h' : ByteArray.At p c m) : b = c :=
  ValueAt.byteArray_unique h h'

/-- The footprint of a `ByteArray` with bytes `bs = b.data.toList`, as separating facts: `p` is
not zero, 8-aligned, and `p + 24 + bs.length ≤ 2 ^ 64`; the eight little-endian bytes of
`bs.length` are at `p + 8`, and `bs` at `p + 24`. -/
theorem _root_.ByteArray.At.foot {b : ByteArray} (h : ByteArray.At p b m) :
    (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (24 + b.data.toList.length) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 b.data.toList.length).At (p + 8)) ⋆ R) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq (b.data.toList.At (p + 24)) ⋆ R := by
  obtain ⟨h0, h8, hn⟩ := ValueAt.byteArray_addr h
  have hsz := ValueAt.byteArray_size h
  have hd := ValueAt.byteArray_bytes h
  simp only [LeanFFI.Layout.sarrayDataOff, LeanFFI.Layout.offSize, LeanFFI.addrSpace] at hn hsz hd
  have hs : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
  rw [← hs] at hn hsz
  exact ⟨⟨fun e => h0 (by rw [e]; rfl), h8, hn⟩, sep_of_wordAt hsz (by lia),
    sep_of_bytesAt_off hd (by lia)⟩

/-- A memory holds the `FloatArray` that one of its parts holds. -/
theorem _root_.FloatArray.At.part {a : FloatArray} (h : FloatArray.At p a m') (hp : Part m' m) :
    FloatArray.At p a m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `FloatArray` at `p`. -/
theorem _root_.FloatArray.At.unique {a c : FloatArray} (h : FloatArray.At p a m)
    (h' : FloatArray.At p c m) : a = c :=
  ValueAt.floatArray_unique h h'

/-- The footprint of a `FloatArray`, as separating facts: the bounds of `p`, `m_size` at `p + 8`,
and at `p + 24` words `ws`, one binary64 encoding of each element (any NaN encoding included). -/
theorem _root_.FloatArray.At.foot {a : FloatArray} (h : FloatArray.At p a m) :
    (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (24 + 8 * a.data.toList.length) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 a.data.toList.length).At (p + 8)) ⋆ R) ∧
    ∃ ws : List UInt64, ws.map Float.ofBits = a.data.toList ∧
      ∃ R : Mem 64 → Prop, m =⋆ Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (p + 24)) ⋆ R := by
  obtain ⟨ws, hl, hws, ⟨h0, h8, hn⟩, hsz, hd⟩ := ValueAt.floatArray_words h
  simp only [LeanFFI.Layout.sarrayDataOff, LeanFFI.Layout.offSize, LeanFFI.addrSpace,
    LeanFFI.WordsAt] at hn hsz hd
  have hs : a.data.toList.length = a.data.size := Array.length_toList
  rw [← hs] at hn hsz hl
  refine ⟨⟨fun e => h0 (by rw [e]; rfl), h8, hn⟩, sep_of_wordAt hsz (by lia), ws, hws,
    sep_of_bytesAt_off hd (by simp only [LeanFFI.wordBytes_length, List.length_map]; lia)⟩

/-- A memory holds the `String` that one of its parts holds. -/
theorem _root_.String.At.part {s : String} (h : String.At p s m') (hp : Part m' m) :
    String.At p s m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `String` at `p`. -/
theorem _root_.String.At.unique {s t : String} (h : String.At p s m) (h' : String.At p t m) :
    s = t :=
  ValueAt.string_unique h h'

/-- The footprint of a `String`, as separating facts: the bounds of `p`, `m_size` (the bytes and
the NUL) at `p + 8`, `m_length` at `p + 24` and the UTF-8 bytes at `p + 32`. -/
theorem _root_.String.At.foot {s : String} (h : String.At p s m) :
    (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (32 + s.toByteArray.size) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 (s.toByteArray.size + 1)).At (p + 8)) ⋆ R) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 s.length).At (p + 24)) ⋆ R) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq (s.toByteArray.data.toList.At (p + 32)) ⋆ R := by
  obtain ⟨h0, h8, hn⟩ := ValueAt.string_addr h
  have hsz := ValueAt.string_size h
  have hlen := ValueAt.string_length h
  have hd := ValueAt.string_bytes h
  simp only [LeanFFI.Layout.stringDataOff, LeanFFI.Layout.offSize, LeanFFI.Layout.offLength,
    LeanFFI.addrSpace, String.toUTF8_eq_toByteArray] at hn hsz hlen hd
  have hs : s.toByteArray.data.toList.length = s.toByteArray.size := Array.length_toList
  exact ⟨⟨fun e => h0 (by rw [e]; rfl), h8, hn⟩, sep_of_wordAt hsz (by lia),
    sep_of_wordAt hlen (by lia), sep_of_bytesAt_off hd (by rw [hs]; lia)⟩

/-- A memory holds the `Array` that one of its parts holds. -/
theorem _root_.Array.At.part {α : Type} [LeanRepr α] {xs : Array α} (h : Array.At p xs m')
    (hp : Part m' m) : Array.At p xs m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `Array` at `p`, of an element type that a view determines. -/
theorem _root_.Array.At.unique {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α)
    {xs ys : Array α} (h : Array.At p xs m) (h' : Array.At p ys m) : xs = ys :=
  ValueAt.unique (LeanFFI.viewUnique_array hα) h h'

/-- The footprint of an `Array`, as separating facts: the bounds of `p`, `m_size` at `p + 8`, and
at `p + 24` one word per element, the boxed element (`SysVBoxed.Foot`). -/
theorem _root_.Array.At.foot {α : Type} [LeanRepr α] [SysVBoxed α] (L : SysVBoxed.Lawful α)
    {xs : Array α} (h : Array.At p xs m) :
    (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (24 + 8 * xs.toList.length) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 xs.toList.length).At (p + 8)) ⋆ R) ∧
    ∃ ws : List UInt64, ws.length = xs.toList.length ∧
      (∃ R : Mem 64 → Prop, m =⋆ Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (p + 24)) ⋆ R) ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.toList.length),
        SysVBoxed.Foot ws[i] xs.toList[i] m := by
  obtain ⟨H, hV, hb⟩ := h
  obtain ⟨hp0, hdr, cap, ws, hH, htag, hl, hel⟩ := hb
  have h' : IsArray H p.toNat xs := ⟨hp0, hdr, cap, ws, hH, htag, hl, hel⟩
  obtain ⟨_, _, ⟨h0, h8, hn⟩, hsz, -, -⟩ := h'.footprintView hV .self
  have hf := hV.footAt .self hH
  simp only [LeanFFI.FootAt, LeanFFI.Obj.footprint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hf
  have hd := hf.2
  obtain ⟨rd, hE⟩ := hV.encodes
  have hlt : ∀ w ∈ ws, w < 2 ^ 64 := (hE.objAt hH).2.1.2.2.2.2.2.1
  simp only [LeanFFI.Layout.arrayDataOff, LeanFFI.Layout.offSize, LeanFFI.addrSpace] at hn hsz hd
  have hxs : xs.toList.length = xs.size := Array.length_toList
  rw [← hxs] at hn hsz
  have hmap : (ws.map UInt64.ofNat).map UInt64.toNat = ws := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id ws]
    exact List.map_congr_left fun w hw => by
      simp only [Function.comp, UInt64.toNat_ofNat', id]; exact Nat.mod_eq_of_lt (hlt w hw)
  refine ⟨⟨fun e => h0 (by rw [e]; rfl), h8, hn⟩, sep_of_wordAt hsz (by lia),
    ws.map UInt64.ofNat, by simp [hl, hxs], ?_, fun i hw hx => ?_⟩
  · rw [hmap]
    exact sep_of_bytesAt_off hd (by rw [LeanFFI.wordBytes_length, hl, ← hxs]; lia)
  · simp only [List.length_map] at hw
    simp only [List.getElem_map, Array.getElem_toList]
    exact L.foot hV (LeanHeap.Reaches.self.elem hH hw) (hlt _ (List.getElem_mem hw))
      (hel i hw (by rw [← hxs]; exact hx))

end

/-- A boxed scalar, `lean_box x` for `x < 2 ^ 32`, is the word `2 * x + 1`. -/
theorem foot_boxScalar {w n : Nat} (hn : n < 2 ^ 32) (h : w = LeanFFI.box n) :
    (UInt64.ofNat w).toNat = 2 * n + 1 := by
  subst h
  rw [LeanFFI.box_of_lt (by lia), UInt64.toNat_ofNat']
  lia

/-- The box of a 64-bit value (`lean_box_uint64`, `lean_box_float`) as `asm_exec` reads it. -/
theorem foot_boxWord {H : LeanHeap} {roots : Nat → Prop} {m : Mem 64} {w : Nat} {v : Nat}
    (hV : EncodesView H roots (memReader m)) (hr : H.Reaches roots w) (hw : w < 2 ^ 64)
    (h : LeanFFI.BoxedBytes H w (leBytes 8 v)) :
    ((UInt64.ofNat w).toBitVec ≠ 0 ∧ (UInt64.ofNat w).toBitVec.toNat % 8 = 0 ∧
      (UInt64.ofNat w).toBitVec.toNat + 16 ≤ 2 ^ 64) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 v).At ((UInt64.ofNat w).toBitVec + 8)) ⋆ R := by
  obtain ⟨⟨h0, h8, hn⟩, hwd⟩ := h.word_footprintView hV hr
  have e : (UInt64.ofNat w).toBitVec.toNat = w := by
    simp only [UInt64.toNat_toBitVec, UInt64.toNat_ofNat']; lia
  simp only [LeanFFI.Layout.ctorObjsOff, LeanFFI.addrSpace] at hn hwd
  rw [← e] at hn hwd h8
  refine ⟨⟨fun e' => h0 ?_, h8, hn⟩, sep_of_wordAt hwd (by lia)⟩
  rw [← e, e']; rfl

theorem SysVBoxed.lawfulUInt8 : SysVBoxed.Lawful UInt8 :=
  ⟨fun {_ _ _ _ x} _ _ _ h => foot_boxScalar (by have := x.toNat_lt; lia) h,
    LeanFFI.viewUnique_uint8⟩

theorem SysVBoxed.lawfulUInt32 : SysVBoxed.Lawful UInt32 :=
  ⟨fun {_ _ _ _ x} _ _ _ h => foot_boxScalar (by have := x.toNat_lt; lia) h,
    LeanFFI.viewUnique_uint32⟩

theorem SysVBoxed.lawfulUInt64 : SysVBoxed.Lawful UInt64 :=
  ⟨fun hV hr hw h => foot_boxWord hV hr hw h, LeanFFI.viewUnique_uint64⟩

theorem SysVBoxed.lawfulFloat : SysVBoxed.Lawful Float :=
  ⟨fun hV hr hw ⟨v, hv, h⟩ => ⟨v, hv, foot_boxWord hV hr hw h⟩, LeanFFI.viewUnique_float⟩

/-! ### The type dispatch of the ABI

`SysVObj` and `SysVObj.Lawful` are how `SysVFn` and `asm_exec` find the object fact of an
argument type and its API; proofs use the facts (`ByteArray.At`, …) and their lemmas directly. -/

/-- The object fact of a Lean type that is passed as a borrowed object (`At`, such as
`ByteArray.At`), and the footprint that `asm_exec` reads from it (`Foot`, the conclusion of
`ByteArray.At.foot`, …). -/
class SysVObj (α : Type) where
  At : BitVec 64 → α → Mem 64 → Prop
  Foot : BitVec 64 → α → Mem 64 → Prop

instance instSysVObjByteArray : SysVObj ByteArray where
  At := ByteArray.At
  Foot p x m := (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (24 + x.data.toList.length) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 x.data.toList.length).At (p + 8)) ⋆ R) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq (x.data.toList.At (p + 24)) ⋆ R

instance instSysVObjFloatArray : SysVObj FloatArray where
  At := FloatArray.At
  Foot p x m :=
    (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (24 + 8 * x.data.toList.length) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 x.data.toList.length).At (p + 8)) ⋆ R) ∧
    ∃ ws : List UInt64, ws.map Float.ofBits = x.data.toList ∧
      ∃ R : Mem 64 → Prop, m =⋆ Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (p + 24)) ⋆ R

instance instSysVObjString : SysVObj String where
  At := String.At
  Foot p s m := (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (32 + s.toByteArray.size) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 (s.toByteArray.size + 1)).At (p + 8)) ⋆ R) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 s.length).At (p + 24)) ⋆ R) ∧
    ∃ R : Mem 64 → Prop, m =⋆ Eq (s.toByteArray.data.toList.At (p + 32)) ⋆ R

/-- `SysVObj` for an `Array α` (`Array.At`). -/
@[reducible] def SysVObj.array (α : Type) [LeanRepr α] [SysVBoxed α] : SysVObj (Array α) where
  At := Array.At
  Foot p x m := (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + (24 + 8 * x.toList.length) ≤ 2 ^ 64) ∧
    (∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 x.toList.length).At (p + 8)) ⋆ R) ∧
    ∃ ws : List UInt64, ws.length = x.toList.length ∧
      (∃ R : Mem 64 → Prop, m =⋆ Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (p + 24)) ⋆ R) ∧
      ∀ i (hw : i < ws.length) (hx : i < x.toList.length), SysVBoxed.Foot ws[i] x.toList[i] m

instance instSysVObjArrayUInt8 : SysVObj (Array UInt8) := SysVObj.array UInt8
instance instSysVObjArrayUInt32 : SysVObj (Array UInt32) := SysVObj.array UInt32
instance instSysVObjArrayUInt64 : SysVObj (Array UInt64) := SysVObj.array UInt64
instance instSysVObjArrayFloat : SysVObj (Array Float) := SysVObj.array Float

/-- A borrowed object argument: the pointer in the next general-purpose argument register, or,
when none is left, the next stack word. The caller's frame holds an object at it (`Pre`), and the
result is `f` applied to the value the entry memory holds there (`Spec`). -/
instance instSysVFnArgObj {α : Type} {β : Sort u} [SysVObj α] [SysVFn β] : SysVFn (α → β) :=
  ⟨fun f a s => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, SysVObj.At r.toBitVec x a.mem → SysVFn.Spec (f x) { a with gpr := rs } s
    | [], w :: ws => ∀ x : α, SysVObj.At w.toBitVec x a.mem → SysVFn.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.gpr, a.stk with
    | r :: rs, _ => (∃ x : α, SysVObj.At r.toBitVec x m) ∧ SysVFn.Pre β { a with gpr := rs } m
    | [], w :: ws => (∃ x : α, SysVObj.At w.toBitVec x m) ∧ SysVFn.Pre β { a with stk := ws } m
    | [], [] => True⟩

/-- A borrowed object argument on which the rest of the type depends: as `instSysVFnArgObj`. -/
instance (priority := low) instSysVFnArgObjPi {α : Type} {β : α → Sort u} [SysVObj α]
    [∀ x, SysVFn (β x)] : SysVFn ((x : α) → β x) :=
  ⟨fun f a s => match a.gpr, a.stk with
    | r :: rs, _ => ∀ x : α, SysVObj.At r.toBitVec x a.mem → SysVFn.Spec (f x) { a with gpr := rs } s
    | [], w :: ws => ∀ x : α, SysVObj.At w.toBitVec x a.mem → SysVFn.Spec (f x) { a with stk := ws } s
    | [], [] => False,
   fun a m => match a.gpr, a.stk with
    | r :: rs, _ => (∃ x : α, SysVObj.At r.toBitVec x m) ∧
        ∀ x : α, SysVObj.At r.toBitVec x m → SysVFn.Pre (β x) { a with gpr := rs } m
    | [], w :: ws => (∃ x : α, SysVObj.At w.toBitVec x m) ∧
        ∀ x : α, SysVObj.At w.toBitVec x m → SysVFn.Pre (β x) { a with stk := ws } m
    | [], [] => True⟩

/-- The API of an object fact that `asm_exec` uses: to carry the objects of `SysVFn.Pre` to the
entry memory (`part`), to identify each argument with the value that memory holds (`unique`), and
to read the object's fields (`foot`). -/
class SysVObj.Lawful (α : Type) [SysVObj α] : Prop where
  part : ∀ {p : BitVec 64} {x : α} {m m' : Mem 64}, SysVObj.At p x m' → Part m' m →
    SysVObj.At p x m
  unique : ∀ {p : BitVec 64} {x y : α} {m : Mem 64}, SysVObj.At p x m → SysVObj.At p y m → x = y
  foot : ∀ {p : BitVec 64} {x : α} {m : Mem 64}, SysVObj.At p x m → SysVObj.Foot p x m

instance : SysVObj.Lawful ByteArray := ⟨ByteArray.At.part, ByteArray.At.unique, ByteArray.At.foot⟩
instance : SysVObj.Lawful FloatArray :=
  ⟨FloatArray.At.part, FloatArray.At.unique, FloatArray.At.foot⟩
instance : SysVObj.Lawful String := ⟨String.At.part, String.At.unique, String.At.foot⟩

/-- `SysVObj.Lawful` of an array of a lawful element type. -/
theorem SysVObj.lawful_array (α : Type) [LeanRepr α] [SysVBoxed α] (L : SysVBoxed.Lawful α) :
    @SysVObj.Lawful (Array α) (SysVObj.array α) :=
  @SysVObj.Lawful.mk _ (SysVObj.array α) Array.At.part (Array.At.unique L.unique) (Array.At.foot L)

instance : SysVObj.Lawful (Array UInt8) := SysVObj.lawful_array UInt8 SysVBoxed.lawfulUInt8
instance : SysVObj.Lawful (Array UInt32) := SysVObj.lawful_array UInt32 SysVBoxed.lawfulUInt32
instance : SysVObj.Lawful (Array UInt64) := SysVObj.lawful_array UInt64 SysVBoxed.lawfulUInt64
instance : SysVObj.Lawful (Array Float) := SysVObj.lawful_array Float SysVBoxed.lawfulFloat


/-- What the arguments require of the caller's frame (`SysVFn.Pre`) holds in a part of the entry
memory. -/
theorem SysV.Call.pre {d : Nat} {C S R P : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (h : SysV.Call d (C ⋆ (S ⋆ WithPre R P)) ra t) : ∃ m', P m' ∧ Part m' t.dmem := by
  obtain ⟨m1, h1, p1⟩ := Part.right h.2.2
  obtain ⟨m2, h2, p2⟩ := Part.right h1
  obtain ⟨m3, h3, p3⟩ := Part.right h2
  obtain ⟨m4, h4, p4⟩ := Part.right h3
  exact ⟨m4, h4.2, p4.trans (p3.trans (p2.trans p1))⟩


/-- `Implements` for a routine with object arguments and no stack arguments: in every layout in
which the constants are aligned, the frame is `Consts prog ⋆ R`, and a part of the entry memory
holds what the arguments require (`SysVFn.Pre`). -/
theorem Implements.introObjAligned {α : Sort u} [SysVFn α] {prog : Program}
    {entry : Kraken.Label} {f : α} {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [Kraken.WellFormedLayout prog], ConstsAligned prog →
      ∀ (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ R) ra t ∧
          ∃ m', SysVFn.Pre α (entryArgs t) m' ∧ Part m' t.dmem)
        (fun t s => SysV.Ret stack (Consts prog ⋆ R) ra t s ∧ SysVFn.Spec f (entryArgs t) s) h) :
    Implements prog entry f stack 0 :=
  Implements.introAligned hd (Nat.zero_le _) h fun hal R ra sa hsa t ht => by
    obtain rfl := List.eq_nil_of_length_eq_zero hsa
    have hpre := SysV.Call.pre ht
    simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at ht ⊢
    exact eventually_weaken _ _ _ _ (fun _ hst => ⟨hst.1, SysV.Ret.frame_mono (fun _ =>
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ (h : WithPre R _ _) => h.1)) hst.2.1,
        hst.2.2⟩)
      (spec hal (WithPre R (SysVFn.Pre α (entryArgs t))) ra t ⟨ht, hpre⟩)

/-- `Implements.introObjAligned`, for a proof that holds in every layout. This is the form
`asm_exec` starts from, unless the program's constants need alignment. -/
theorem Implements.introObj {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [Kraken.WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ R) ra t ∧
          ∃ m', SysVFn.Pre α (entryArgs t) m' ∧ Part m' t.dmem)
        (fun t s => SysV.Ret stack (Consts prog ⋆ R) ra t s ∧ SysVFn.Spec f (entryArgs t) s) h) :
    Implements prog entry f stack 0 :=
  Implements.introObjAligned hd h fun _ => spec

/-! ### Byte registers

A byte load `movb …, %r8b` replaces the low byte of the register (`BitVec.replaceLow`), and an
8-bit ALU row such as `xorb` combines the low bytes and replaces the low byte of the destination. -/

/-- The low byte of a register after a byte write is the byte written. -/
theorem setWidth_replaceLow8 (r : BitVec 64) (b : BitVec 8) :
    BitVec.setWidth 8 (r.replaceLow b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, show j < 64 by lia,
    decide_true, Bool.true_and]
  rw [show (r.drop 8).append b = r.drop 8 ++ b from rfl, BitVec.getLsbD_append]
  simp [hj]

/-- `xorb` of a byte into the low byte of a register: the register xor the zero-extended byte. -/
theorem replaceLow_xor8 (r : BitVec 64) (b : BitVec 8) :
    r.replaceLow (r.setWidth 8 ^^^ b) = r ^^^ b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    show j < 64 from hj, decide_true, Bool.true_and]
  rw [show (r.drop 8).append (r.setWidth 8 ^^^ b) =
    r.drop 8 ++ (r.setWidth 8 ^^^ b) from rfl, BitVec.getLsbD_append]
  by_cases h8 : j < 8
  · simp [h8]
  · simp [h8, BitVec.drop, BitVec.getLsbD_extractLsb']
    rw [show 8 + (j - 8) = j by lia, BitVec.getLsbD_of_ge b j (by lia)]
    simp only [Bool.xor_false, show j - 8 < 56 by lia, decide_true, Bool.true_and]

end AsmExtern
