/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.ABI.Object
import all Kraken.Separation
import all Kraken.Mem
import all Kraken.ToBytes
import all Kraken.X64.Semantics
import all Kraken.X64.BitVec

/-!
# Reading borrowed objects

The fields of an object fact (`ByteArray.At`, `String.At`, `FloatArray.At`, `Array.At`), as
separating facts about Kraken's memory whose bytes are the fields' values, from
`lean_object_model`'s read lemmas (`ValueAt.byteArray_size`, …). `asm_exec` reads a load from an
object from them, and then writes the value it read in terms of the object:

* `bounds`: the pointer is not zero, 8-aligned, and the object's data ends below `2 ^ 47`, the
  top of the address profile `AddrProfile.x86_64_4level`;
* `size_sep`: `m_size` at `p + 8`, the eight bytes of `b.size` (for a `String`,
  `s.utf8ByteSize + 1`; for a `FloatArray`, `a.data.size`);
* `length_sep`, for a `String`: `m_length` at `p + 24`, the eight bytes of `s.length`;
* `data_sep`: the data at `p + 24` (`p + 32` for a `String`): the bytes `b.data.toList`, or the
  words `h.words` that memory holds for the elements of a `FloatArray` (one binary64 encoding of
  each, `FloatArray.At.ofBits_words`) or an `Array` (`Array.At.words`, each the element's boxed
  representation);
* `box_sep`, for an element of an `Array UInt64` or `Array Float`: the eight bytes at offset 8 of
  the box that its word points to, the element (for a `Float`, one of its encodings,
  `Array.At.boxBits`).

An eight-byte load of a header field reads back as the number it holds (`ofInt_ofBytes_nat`), a
one-byte load from the data of a `ByteArray` or a `String` as `b[i]` (`ofInt_ofBytes_byte`), and
an eight-byte load of an element word as `h.words[i]` (`ofInt_ofBytes_word`).
-/

open Kraken.X64
open LeanObjectModel (AddrProfile ValueAt WordAt BytesAt LeanRepr leBytes)

@[expose] public section

namespace AsmExtern

/-! ### Bytes of a reader as separating facts -/

/-- The bytes of a little-endian word, as `lean_object_model` and Kraken write them. -/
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

/-- The words `ws` as bytes (`lean_object_model`'s `wordBytes`), with one word. -/
theorem wordBytes_cons (w : UInt64) (ws : List UInt64) :
    LeanObjectModel.wordBytes ((w :: ws).map UInt64.toNat) =
      Int.toBytes 8 w.toNat ++ LeanObjectModel.wordBytes (ws.map UInt64.toNat) := by
  simp [LeanObjectModel.wordBytes, leBytes_eq_toBytes]

/-- The eight bytes of word `i`. -/
theorem wordBytes_slice (ws : List UInt64) (i : Nat) (hi : i < ws.length) :
    ((LeanObjectModel.wordBytes (ws.map UInt64.toNat)).drop (8 * i)).take 8 =
      Int.toBytes 8 ws[i].toNat := by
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

/-- A word at `p + k`, of an object whose footprint ends below `2 ^ 64`, as a separating fact. -/
theorem sep_of_wordAt {p : BitVec 64} {n k : Nat} {m : Mem 64}
    (h : WordAt (memReader m) (p.toNat + k) n) (hn : p.toNat + k + 8 ≤ 2 ^ 64)
    (hk : k < 2 ^ 64 := by decide) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 n).At (p + BitVec.ofNat 64 k)) ⋆ R := by
  unfold WordAt at h
  rw [leBytes_eq_toBytes] at h
  exact sep_of_bytesAt_off h (by rw [Int.toBytes_length]; exact hn) hk

/-- The top of the address profile of the object facts. -/
@[simp] theorem x86_64_4level_top : AddrProfile.x86_64_4level.top = 2 ^ 47 := rfl

section
variable {p : BitVec 64} {m : Mem 64}

/-! ### `ByteArray` -/

/-- The pointer of a `ByteArray` is not zero, 8-aligned, and its bytes end below `2 ^ 47`. -/
theorem _root_.ByteArray.At.bounds {b : ByteArray} (h : ByteArray.At p b m) :
    p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + 24 + b.size ≤ 2 ^ 47 := by
  obtain ⟨h0, h8, hn⟩ := ValueAt.byteArray_addr h
  simp only [LeanObjectModel.Layout.sarrayDataOff, x86_64_4level_top] at hn
  exact ⟨fun e => h0 (by rw [e]; rfl), h8, by lia⟩

/-- `m_size`, at `p + 8`: the eight bytes of `b.size`. -/
theorem _root_.ByteArray.At.size_sep {b : ByteArray} (h : ByteArray.At p b m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 b.size).At (p + 8)) ⋆ R := by
  have hsz := ValueAt.byteArray_size h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.offSize] at hsz
  exact sep_of_wordAt hsz (by lia)

/-- The bytes, at `p + 24`. -/
theorem _root_.ByteArray.At.data_sep {b : ByteArray} (h : ByteArray.At p b m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (b.data.toList.At (p + 24)) ⋆ R := by
  have hd := ValueAt.byteArray_bytes h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.sarrayDataOff] at hd
  exact sep_of_bytesAt_off hd (by simp only [Array.length_toList, ByteArray.size_data]; lia)

/-! ### `String` -/

/-- The pointer of a `String` is not zero, 8-aligned, and its bytes end below `2 ^ 47`. -/
theorem _root_.String.At.bounds {s : String} (h : String.At p s m) :
    p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 + s.utf8ByteSize ≤ 2 ^ 47 := by
  obtain ⟨h0, h8, hn⟩ := ValueAt.string_addr h
  simp only [LeanObjectModel.Layout.stringDataOff, x86_64_4level_top,
    String.toUTF8_eq_toByteArray, String.size_toByteArray] at hn
  exact ⟨fun e => h0 (by rw [e]; rfl), h8, by lia⟩

/-- `m_size`, at `p + 8`: the eight bytes of `s.utf8ByteSize + 1`, the bytes and the NUL. -/
theorem _root_.String.At.size_sep {s : String} (h : String.At p s m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 (s.utf8ByteSize + 1)).At (p + 8)) ⋆ R := by
  have hsz := ValueAt.string_utf8ByteSize h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.offSize] at hsz
  exact sep_of_wordAt hsz (by lia)

/-- `m_length`, at `p + 24`: the eight bytes of `s.length`. -/
theorem _root_.String.At.length_sep {s : String} (h : String.At p s m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 s.length).At (p + 24)) ⋆ R := by
  have hl := ValueAt.string_length h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.offLength] at hl
  exact sep_of_wordAt hl (by lia)

/-- The UTF-8 bytes, at `p + 32`. -/
theorem _root_.String.At.data_sep {s : String} (h : String.At p s m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (s.toByteArray.data.toList.At (p + 32)) ⋆ R := by
  have hd := ValueAt.string_toByteArray h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.stringDataOff] at hd
  exact sep_of_bytesAt_off hd (by
    simp only [Array.length_toList, ByteArray.size_data, String.size_toByteArray]; lia)

/-! ### `FloatArray` -/

/-- The words that memory holds for the elements of a `FloatArray`: one binary64 encoding of each
element, any NaN encoding included (`FloatArray.At.ofBits_words`). -/
noncomputable def _root_.FloatArray.At.words {a : FloatArray} (h : FloatArray.At p a m) :
    List UInt64 :=
  Classical.choose (ValueAt.floatArray_words h)

theorem _root_.FloatArray.At.words_spec {a : FloatArray} (h : FloatArray.At p a m) :
    h.words.length = a.data.size ∧ h.words.map Float.ofBits = a.data.toList ∧
      LeanObjectModel.ObjAddrOK .x86_64_4level p.toNat (LeanObjectModel.Layout.sarrayDataOff + 8 * a.data.size) ∧
      WordAt (memReader m) (p.toNat + LeanObjectModel.Layout.offSize) a.data.size ∧
      LeanObjectModel.WordsAt (memReader m) (p.toNat + LeanObjectModel.Layout.sarrayDataOff)
        (h.words.map UInt64.toNat) :=
  Classical.choose_spec (ValueAt.floatArray_words h)

@[simp] theorem _root_.FloatArray.At.length_words {a : FloatArray} (h : FloatArray.At p a m) :
    h.words.length = a.data.size :=
  h.words_spec.1

/-- The word of element `i` is a binary64 encoding of the element. -/
theorem _root_.FloatArray.At.ofBits_words {a : FloatArray} (h : FloatArray.At p a m) {i : Nat}
    (hi : i < h.words.length) :
    Float.ofBits h.words[i] = a.data[i]'(by rw [← h.length_words]; exact hi) := by
  have e := h.words_spec.2.1
  have := List.getElem_of_eq e (i := i) (by simpa using hi)
  simpa only [List.getElem_map, Array.getElem_toList] using this

/-- The pointer of a `FloatArray` is not zero, 8-aligned, and its elements end below `2 ^ 47`. -/
theorem _root_.FloatArray.At.bounds {a : FloatArray} (h : FloatArray.At p a m) :
    p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + 24 + 8 * a.data.size ≤ 2 ^ 47 := by
  obtain ⟨h0, h8, hn⟩ := ValueAt.floatArray_addr h
  simp only [LeanObjectModel.Layout.sarrayDataOff, x86_64_4level_top] at hn
  exact ⟨fun e => h0 (by rw [e]; rfl), h8, by lia⟩

/-- `m_size`, at `p + 8`: the eight bytes of `a.data.size`. -/
theorem _root_.FloatArray.At.size_sep {a : FloatArray} (h : FloatArray.At p a m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 a.data.size).At (p + 8)) ⋆ R := by
  have hsz := ValueAt.floatArray_size h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.offSize] at hsz
  exact sep_of_wordAt hsz (by lia)

/-- The words of the elements (`FloatArray.At.words`), at `p + 24`. -/
theorem _root_.FloatArray.At.data_sep {a : FloatArray} (h : FloatArray.At p a m) :
    ∃ R : Mem 64 → Prop,
      m =⋆ Eq ((LeanObjectModel.wordBytes (h.words.map UInt64.toNat)).At (p + 24)) ⋆ R := by
  have hd := h.words_spec.2.2.2.2
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.sarrayDataOff, LeanObjectModel.WordsAt] at hd
  exact sep_of_bytesAt_off hd (by
    simp only [LeanObjectModel.wordBytes_length, List.length_map, h.length_words]; lia)

/-! ### `Array` -/

section Array
variable {α : Type} [LeanRepr α]

/-- The words that memory holds for the elements of an `Array`: each the element's boxed
representation, a scalar `2 * x + 1` or a pointer to a box (`Array.At.elem`). -/
noncomputable def _root_.Array.At.words {xs : Array α} (h : Array.At p xs m) : List UInt64 :=
  (Classical.choose (ValueAt.array_words h)).map UInt64.ofNat

theorem _root_.Array.At.words_spec {xs : Array α} (h : Array.At p xs m) :
    ∃ ws : List Nat, h.words = ws.map UInt64.ofNat ∧ ws.length = xs.size ∧
      LeanObjectModel.ObjAddrOK .x86_64_4level p.toNat (LeanObjectModel.Layout.arrayDataOff + 8 * xs.size) ∧
      WordAt (memReader m) (p.toNat + LeanObjectModel.Layout.offSize) xs.size ∧
      LeanObjectModel.WordsAt (memReader m) (p.toNat + LeanObjectModel.Layout.arrayDataOff) ws ∧
      (∀ w ∈ ws, w < 2 ^ 64) ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), ws[i] ⇝[.x86_64_4level; memReader m] xs[i] :=
  ⟨_, rfl, Classical.choose_spec (ValueAt.array_words h)⟩

@[simp] theorem _root_.Array.At.length_words {xs : Array α} (h : Array.At p xs m) :
    h.words.length = xs.size := by
  obtain ⟨ws, e, hl, -⟩ := h.words_spec
  rw [e, List.length_map, hl]

/-- The words as numbers: those that memory holds. -/
theorem _root_.Array.At.map_toNat_words {xs : Array α} (h : Array.At p xs m) :
    ∃ ws : List Nat, h.words.map UInt64.toNat = ws ∧
      LeanObjectModel.WordsAt (memReader m) (p.toNat + LeanObjectModel.Layout.arrayDataOff) ws ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), ws[i] ⇝[.x86_64_4level; memReader m] xs[i] := by
  obtain ⟨ws, e, -, -, -, hws, hlt, hel⟩ := h.words_spec
  refine ⟨ws, ?_, hws, hel⟩
  rw [e, List.map_map]
  conv => rhs; rw [← List.map_id ws]
  exact List.map_congr_left fun w hw => by
    simp only [Function.comp, UInt64.toNat_ofNat', id]; exact Nat.mod_eq_of_lt (hlt w hw)

/-- The word of element `i` holds the element. -/
theorem _root_.Array.At.elem {xs : Array α} (h : Array.At p xs m) {i : Nat}
    (hi : i < h.words.length) :
    h.words[i].toNat ⇝[.x86_64_4level; memReader m] xs[i]'(by rw [← h.length_words]; exact hi) := by
  obtain ⟨ws, e, hws, hel⟩ := h.map_toNat_words
  have hw : i < ws.length := by rw [← e, List.length_map]; exact hi
  have := hel i hw (by rw [← h.length_words]; exact hi)
  have ei : h.words[i].toNat = ws[i] := by
    have := List.getElem_of_eq e (i := i) (by simpa using hi)
    simpa only [List.getElem_map] using this
  rw [ei]; exact this

/-- The pointer of an `Array` is not zero, 8-aligned, and its element words end below
`2 ^ 47`. -/
theorem _root_.Array.At.bounds {xs : Array α} (h : Array.At p xs m) :
    p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + 24 + 8 * xs.size ≤ 2 ^ 47 := by
  obtain ⟨h0, h8, hn⟩ := ValueAt.array_addr h
  simp only [LeanObjectModel.Layout.arrayDataOff, x86_64_4level_top] at hn
  exact ⟨fun e => h0 (by rw [e]; rfl), h8, by lia⟩

/-- `m_size`, at `p + 8`: the eight bytes of `xs.size`. -/
theorem _root_.Array.At.size_sep {xs : Array α} (h : Array.At p xs m) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 xs.size).At (p + 8)) ⋆ R := by
  have hsz := ValueAt.array_size h
  have hn := h.bounds.2.2
  simp only [LeanObjectModel.Layout.offSize] at hsz
  exact sep_of_wordAt hsz (by lia)

/-- The element words (`Array.At.words`), at `p + 24`. -/
theorem _root_.Array.At.data_sep {xs : Array α} (h : Array.At p xs m) :
    ∃ R : Mem 64 → Prop,
      m =⋆ Eq ((LeanObjectModel.wordBytes (h.words.map UInt64.toNat)).At (p + 24)) ⋆ R := by
  obtain ⟨ws, e, hws, -⟩ := h.map_toNat_words
  have hn := h.bounds.2.2
  have hl : ws.length = xs.size := by rw [← e, List.length_map, h.length_words]
  rw [e]
  simp only [LeanObjectModel.Layout.arrayDataOff, LeanObjectModel.WordsAt] at hws
  exact sep_of_bytesAt_off hws (by simp only [LeanObjectModel.wordBytes_length, hl]; lia)

end Array

/-- The word of element `i` of an `Array UInt8` is the boxed scalar `2 * xs[i] + 1`. -/
theorem _root_.Array.At.toNat_words_uint8 {xs : Array UInt8} (h : Array.At p xs m) {i : Nat}
    (hi : i < h.words.length) :
    h.words[i].toNat = 2 * (xs[i]'(by rw [← h.length_words]; exact hi)).toNat + 1 := by
  have hx : i < xs.size := by rw [← h.length_words]; exact hi
  have e := h.elem hi
  rw [LeanObjectModel.valueAt_uint8,
    LeanObjectModel.box_of_lt (by have := xs[i].toNat_lt; lia)] at e
  exact e

/-- The word of element `i` of an `Array UInt32` is the boxed scalar `2 * xs[i] + 1`. -/
theorem _root_.Array.At.toNat_words_uint32 {xs : Array UInt32} (h : Array.At p xs m) {i : Nat}
    (hi : i < h.words.length) :
    h.words[i].toNat = 2 * (xs[i]'(by rw [← h.length_words]; exact hi)).toNat + 1 := by
  have hx : i < xs.size := by rw [← h.length_words]; exact hi
  have e := h.elem hi
  rw [LeanObjectModel.valueAt_uint32,
    LeanObjectModel.box_of_lt (by have := xs[i].toNat_lt; lia)] at e
  exact e

/-- The box of element `i` of an `Array UInt64`: the eight bytes of the element at offset 8 of
the box that its word points to. -/
theorem _root_.Array.At.box_sep {xs : Array UInt64} (h : Array.At p xs m) {i : Nat}
    (hi : i < h.words.length) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 (xs[i]'(by rw [← h.length_words]; exact hi)).toNat).At
      (h.words[i].toBitVec + 8)) ⋆ R := by
  have e := h.elem hi
  have hok : LeanObjectModel.ObjAddrOK .x86_64_4level h.words[i].toBitVec.toNat 16 := e.uint64_addr
  have hw : WordAt (memReader m) (h.words[i].toBitVec.toNat + 8) _ := e.uint64_payload
  exact sep_of_wordAt hw (by have := hok.end_le; simp only [x86_64_4level_top] at this; lia)

/-- The binary64 encoding of element `i` of an `Array Float` that its box holds. -/
noncomputable def _root_.Array.At.boxBits {xs : Array Float} (h : Array.At p xs m) (i : Nat)
    (hi : i < h.words.length) : UInt64 :=
  Classical.choose (h.elem hi).float_payload

/-- The encoding that the box of element `i` holds is one of the element. -/
theorem _root_.Array.At.ofBits_boxBits {xs : Array Float} (h : Array.At p xs m) {i : Nat}
    (hi : i < h.words.length) :
    Float.ofBits (h.boxBits i hi) = xs[i]'(by rw [← h.length_words]; exact hi) :=
  (Classical.choose_spec (h.elem hi).float_payload).1

/-- The box of element `i` of an `Array Float`: the eight bytes of the encoding `h.boxBits i` at
offset 8 of the box that its word points to. -/
theorem _root_.Array.At.box_sep_float {xs : Array Float} (h : Array.At p xs m) {i : Nat}
    (hi : i < h.words.length) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 (h.boxBits i hi).toNat).At
      (h.words[i].toBitVec + 8)) ⋆ R := by
  have e := h.elem hi
  have hok : LeanObjectModel.ObjAddrOK .x86_64_4level h.words[i].toBitVec.toNat 16 := e.float_addr
  have hw : WordAt (memReader m) (h.words[i].toBitVec.toNat + 8) (h.boxBits i hi).toNat :=
    (Classical.choose_spec e.float_payload).2
  exact sep_of_wordAt hw (by have := hok.end_le; simp only [x86_64_4level_top] at this; lia)

end

/-! ### The values read back -/

/-- A one-byte load at index `N` of a list of bytes: the byte `bs[N]`. -/
theorem ofInt_ofBytes_getElem (bs : List UInt8) {N : Nat} (hN : N < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop N).take 1)) = bs[N].toBitVec := by
  rw [List.drop_eq_getElem_cons hN, List.take_succ_cons, List.take_zero, Int.ofBytes_cons,
    show Int.ofBytes [] = 0 from rfl, Int.zero_mul, Int.zero_add]
  apply BitVec.eq_of_toNat_eq
  have := bs[N].toNat_lt
  simp only [BitVec.toNat_ofInt, UInt8.toNat_toBitVec]
  lia

/-- An eight-byte load of a header field that holds the number `n`: the word `n`. -/
theorem ofInt_ofBytes_nat (n : Nat) {N : Nat} (hN : N = 0) :
    BitVec.ofInt 64 (Int.ofBytes (((Int.toBytes 8 (n : Int)).drop N).take 8)) = BitVec.ofNat 64 n := by
  rw [hN, List.drop_zero, List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl _),
    ofBytes_toBytes, Int.take]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  lia

/-- A one-byte load at index `N` of the bytes of `b`: the byte `b[N]`. -/
theorem ofInt_ofBytes_byte (b : ByteArray) {N : Nat} (hN : N + 1 ≤ b.data.toList.length) :
    BitVec.ofInt 8 (Int.ofBytes ((b.data.toList.drop N).take 1)) =
      (b[N]'(by simp only [Array.length_toList, ByteArray.size_data] at hN; lia)).toBitVec := by
  rw [ofInt_ofBytes_getElem _ (by lia), Array.getElem_toList, ByteArray.getElem_eq_getElem_data]

/-- An eight-byte load at offset `N = 8 * j` of the words `ws`: the word `ws[j]`. -/
theorem ofInt_ofBytes_word (ws : List UInt64) {N j : Nat} (hj : 8 * j = N)
    (hN : N + 8 ≤ (LeanObjectModel.wordBytes (ws.map UInt64.toNat)).length) :
    BitVec.ofInt 64
        (Int.ofBytes (((LeanObjectModel.wordBytes (ws.map UInt64.toNat)).drop N).take 8)) =
      (ws[j]'(by
        simp only [LeanObjectModel.wordBytes_length, List.length_map] at hN; lia)).toBitVec := by
  subst hj
  have hj : j < ws.length := by
    simp only [LeanObjectModel.wordBytes_length, List.length_map] at hN; lia
  rw [wordBytes_slice ws j hj, ofBytes_toBytes, Int.take]
  apply BitVec.eq_of_toNat_eq
  have := ws[j].toNat_lt
  simp only [BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
  lia

end AsmExtern
