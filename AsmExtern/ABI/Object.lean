/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import AsmExtern.Access.Reads
import all Kraken.Separation
import all Kraken.Mem
import all Kraken.X64.Semantics
import all Kraken.X64.BitVec

/-!
# Borrowed Lean objects

An `@&` argument of a type that Lean passes as an object (`ByteArray`, `FloatArray`, `String`, `Array UInt64`, …)
is a pointer `p : lean_object*`, in the next INTEGER register (or stack word). The callee may only
read the object, so the model is a read-only permission, not owned memory:

* `Readable bs a m`: the memory `m` holds the bytes `bs` at `a`. It does not separate: two
  `Readable` facts about the same memory may overlap, so two arguments may be the same object.
* `leanByteArray p bs m`: a `ByteArray` holding `bs` at `p` (`lean_sarray_object`, lean.h): its
  `m_size` at `p + 8` is `bs.length`, as a little-endian `size_t`, and its bytes are at `p + 24`.
  That is the *readable footprint*: not the header at `p` (in particular not the reference count
  `m_rc`, which other threads may change), not `m_capacity` at `p + 16`, and not the bytes after
  the last element. The pointer is 8-byte aligned, not null, and the footprint does not wrap
  around the address space.
* `leanFloatArray p xs m`: a `FloatArray` with elements `xs` at `p` (`lean_sarray_object` with
  eight-byte elements): `m_size` at `p + 8` is `xs.length`, and at `p + 24` are words `ws`, eight
  little-endian bytes each, with `ws.map Float.ofBits = xs`. As for a `Float` argument (manual,
  "Float results and the canonical NaN"), any binary64 encoding of an element may be stored, in
  particular a NaN with any sign and payload, so a routine must give the same result for all of
  them.
* `leanString p s m`: a `String` with value `s` at `p` (`lean_string_object`): `m_size` at `p + 8`
  is the number of bytes plus one (the terminating NUL), `m_length` at `p + 24` is `s.length`,
  the number of characters, and the UTF-8 bytes `s.toByteArray` are at `p + 32`. The NUL itself
  is not part of the footprint.
* `leanArray p xs m`: an `Array` with elements `xs` at `p` (`lean_array_object`): `m_size` at
  `p + 8` is `xs.length`, and at `p + 24` is one `lean_object*` word per element, each the boxed
  element (`SysVBoxed`): `2 * x + 1` for a `UInt8` or a `UInt32` (`lean_box`), and for a `UInt64`
  or a `Float` a pointer to a box whose eight bytes at offset 8 are the value, or for a `Float`
  any binary64 encoding of it (`lean_box_uint64`, `lean_box_float`). The headers of the array and
  of the boxes are not part of the footprint.
* `SysVObj α`: the representation of an object type, `At p x m`. For `ByteArray` it is
  `leanByteArray p x.data.toList m`, for `FloatArray` `leanFloatArray p x.data.toList m`, for
  `String` `leanString p x m`, and for `Array UInt8`, `Array UInt32`, `Array UInt64` and
  `Array Float` `leanArray p x.toList m`.

An object argument contributes to both parts of `SysVFn`: `Pre` asks that the caller's frame
holds some value of the type at the pointer, and `Spec` holds for every value the entry memory
holds there.
-/

open Kraken.X64

universe u

@[expose] public section

namespace AsmExtern

/-- The memory `m` holds the bytes `bs` at `a` (addresses modulo `2^64`). A read-only fact: it
does not separate from anything. -/
def Readable (bs : List UInt8) (a : BitVec 64) (m : Mem 64) : Prop :=
  ∃ R : Mem 64 → Prop, m =⋆ Eq (bs.At a) ⋆ R

/-- `p` is a plausible object address for a footprint that ends `n` bytes after it: not null,
8-byte aligned (Lean's allocators and the compactor align every object to 8 bytes), and the
footprint does not wrap around the address space. -/
def ObjAddr (p : BitVec 64) (n : Nat) : Prop :=
  p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + n ≤ 2 ^ 64

/-- The memory holds a Lean `ByteArray` at `p` whose bytes are `bs` (`lean_sarray_object` with
element size 1): `m_size = bs.length` at `p + 8` and the bytes at `p + 24`. -/
def leanByteArray (p : BitVec 64) (bs : List UInt8) (m : Mem 64) : Prop :=
  ObjAddr p (24 + bs.length) ∧ Readable (Int.toBytes 8 bs.length) (p + 8) m ∧
    Readable bs (p + 24) m

/-- 64-bit words as bytes, eight little-endian bytes each. -/
def wordBytes (ws : List UInt64) : List UInt8 :=
  ws.flatMap fun w => Int.toBytes 8 w.toNat

/-- The memory holds a Lean `FloatArray` at `p` whose elements are `xs` (`lean_sarray_object` with
element size 8): `m_size = xs.length` at `p + 8` and, at `p + 24`, one binary64 encoding of each
element (as for a `Float` argument): words `ws` with
`Float.ofBits ws[i] = xs[i]`. A NaN element may be stored with any sign and payload. -/
def leanFloatArray (p : BitVec 64) (xs : List Float) (m : Mem 64) : Prop :=
  ObjAddr p (24 + 8 * xs.length) ∧ Readable (Int.toBytes 8 xs.length) (p + 8) m ∧
    ∃ ws : List UInt64, ws.map Float.ofBits = xs ∧ Readable (wordBytes ws) (p + 24) m

/-- The memory holds a Lean `String` at `p` whose value is `s` (`lean_string_object`): `m_size`,
the number of bytes with the terminating NUL, at `p + 8`; `m_length`, the number of characters
(`String.length`), at `p + 24`; and the UTF-8 bytes (`String.toByteArray`) at `p + 32`. The NUL
after the bytes, `m_capacity` and the header are not part of it. -/
def leanString (p : BitVec 64) (s : String) (m : Mem 64) : Prop :=
  ObjAddr p (32 + s.toByteArray.size) ∧
    Readable (Int.toBytes 8 (s.toByteArray.size + 1)) (p + 8) m ∧
    Readable (Int.toBytes 8 s.length) (p + 24) m ∧
    Readable s.toByteArray.data.toList (p + 32) m

/-- The representation of an element of an `Array` (`lean_array_object`, whose elements are
`lean_object*` words): `Boxed w x m` says that the word `w` stands for `x` in the memory `m`. -/
class SysVBoxed (α : Type) where
  Boxed : UInt64 → α → Mem 64 → Prop

/-- A boxed scalar (`lean_box`, lean.h): the word is `2 * x + 1`. On a 64-bit platform this is how
`lean_box_uint32` and the boxing of `UInt8` and `UInt16` store a value; no memory is read. -/
def boxedScalar (w : UInt64) (x : Nat) : Prop := w.toNat = 2 * x + 1

/-- A boxed 64-bit value (`lean_box_uint64` and `lean_box_float`, lean.h): the word is a pointer
`q` to a constructor object with no object fields, whose eight scalar bytes at `q + 8` are the
word `v`, little-endian. The header at `q` is not part of the footprint. -/
def boxedWord (w : UInt64) (v : UInt64) (m : Mem 64) : Prop :=
  ObjAddr w.toBitVec 16 ∧ Readable (Int.toBytes 8 v.toNat) (w.toBitVec + 8) m

/-- A `UInt8` element is a boxed scalar. -/
instance instSysVBoxedUInt8 : SysVBoxed UInt8 := ⟨fun w x _ => boxedScalar w x.toNat⟩

/-- A `UInt32` element is a boxed scalar. -/
instance instSysVBoxedUInt32 : SysVBoxed UInt32 := ⟨fun w x _ => boxedScalar w x.toNat⟩

/-- A `UInt64` element is a pointer to a box holding it. -/
instance instSysVBoxedUInt64 : SysVBoxed UInt64 := ⟨fun w x m => boxedWord w x m⟩

/-- A `Float` element is a pointer to a box holding one of its binary64 encodings: as for a
`Float` argument, a NaN may be stored with any sign and payload. -/
instance instSysVBoxedFloat : SysVBoxed Float :=
  ⟨fun w x m => ∃ v : UInt64, Float.ofBits v = x ∧ boxedWord w v m⟩

/-- The memory holds a Lean `Array` at `p` whose elements are `xs` (`lean_array_object`):
`m_size = xs.length` at `p + 8` and, at `p + 24`, one word `ws[i]` per element, eight
little-endian bytes each, with `ws[i]` the boxed `xs[i]` (`SysVBoxed`). The header, `m_capacity`
and the words after the last element are not part of it. Two words may be the same box. -/
def leanArray {α : Type} [SysVBoxed α] (p : BitVec 64) (xs : List α) (m : Mem 64) : Prop :=
  ObjAddr p (24 + 8 * xs.length) ∧ Readable (Int.toBytes 8 xs.length) (p + 8) m ∧
    ∃ ws : List UInt64, ws.length = xs.length ∧ Readable (wordBytes ws) (p + 24) m ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.length), SysVBoxed.Boxed ws[i] xs[i] m

/-- The representation of a Lean type that is passed as a borrowed object: `At p x m` says that
the memory `m` holds, readable, an object at `p` representing `x`. -/
class SysVObj (α : Type) where
  At : BitVec 64 → α → Mem 64 → Prop

/-- A `ByteArray` is a `lean_sarray_object` of bytes. -/
instance instSysVObjByteArray : SysVObj ByteArray := ⟨fun p b => leanByteArray p b.data.toList⟩

/-- A `FloatArray` is a `lean_sarray_object` of binary64 values. -/
instance instSysVObjFloatArray : SysVObj FloatArray := ⟨fun p a => leanFloatArray p a.data.toList⟩

/-- A `String` is a `lean_string_object`. -/
instance instSysVObjString : SysVObj String := ⟨leanString⟩

/-- An `Array UInt8` is a `lean_array_object` of boxed scalars. -/
instance instSysVObjArrayUInt8 : SysVObj (Array UInt8) := ⟨fun p a => leanArray p a.toList⟩

/-- An `Array UInt32` is a `lean_array_object` of boxed scalars. -/
instance instSysVObjArrayUInt32 : SysVObj (Array UInt32) := ⟨fun p a => leanArray p a.toList⟩

/-- An `Array UInt64` is a `lean_array_object` of pointers to boxes. -/
instance instSysVObjArrayUInt64 : SysVObj (Array UInt64) := ⟨fun p a => leanArray p a.toList⟩

/-- An `Array Float` is a `lean_array_object` of pointers to boxes. -/
instance instSysVObjArrayFloat : SysVObj (Array Float) := ⟨fun p a => leanArray p a.toList⟩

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

/-! ### Lemmas -/

theorem Readable.of_sep {bs : List UInt8} {a : BitVec 64} {m : Mem 64} {R : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ R) : Readable bs a m := ⟨R, h⟩

/-- Every memory that contains `m` as a part also holds what `m` holds. -/
theorem Readable.mono {bs : List UInt8} {a : BitVec 64} {m m' : Mem 64} {P Q : Mem 64 → Prop}
    (h : Readable bs a m) (hm : m' =⋆ P ⋆ Q) (hP : P = Eq m) : Readable bs a m' := by
  obtain ⟨R, hR⟩ := h
  subst hP
  refine ⟨R ⋆ Q, ?_⟩
  rw [← Std.ExtHashMap.sep_assoc]
  exact Std.ExtHashMap.sep_mono (fun m0 (h : m = m0) => h ▸ hR) (fun _ h => h) hm

theorem leanByteArray.mono {p : BitVec 64} {bs : List UInt8} {m m' : Mem 64}
    {Q : Mem 64 → Prop} (h : leanByteArray p bs m) (hm : m' =⋆ Eq m ⋆ Q) :
    leanByteArray p bs m' :=
  ⟨h.1, h.2.1.mono hm rfl, h.2.2.mono hm rfl⟩

/-- A memory holds what one of its parts holds. -/
theorem Readable.of_sep_right {bs : List UInt8} {a : BitVec 64} {m : Mem 64}
    {P Q : Mem 64 → Prop} (hm : m =⋆ P ⋆ Q) (hq : ∀ m', Q m' → Readable bs a m') :
    Readable bs a m := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := hm
  obtain ⟨R, hR⟩ := hq y hy
  refine ⟨P ⋆ R, ?_⟩
  have h1 : m =⋆ P ⋆ (Eq (bs.At a) ⋆ R) :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun m0 (h : y = m0) => h ▸ hR) ⟨x, y, hu, hd, hx, rfl⟩
  rwa [Std.ExtHashMap.sep_comm_l] at h1

/-- A sub-span of a `Readable` fact. -/
theorem Readable.slice {bs : List UInt8} {a : BitVec 64} {m : Mem 64} (h : Readable bs a m)
    (hbs : bs.length ≤ 2 ^ 64) (o k : Nat) (hk : o + k ≤ bs.length) :
    Readable ((bs.drop o).take k) (a + .ofNat 64 o) m :=
  Profile.hasConsts_sub h hbs o k hk

/-- The bytes of a `Readable` fact, at one address. -/
theorem Readable.get? {bs : List UInt8} {a : BitVec 64} {m : Mem 64} (h : Readable bs a m)
    (hbs : bs.length ≤ 2 ^ 64) {i : Nat} (hi : i < bs.length) :
    m.get? (a + .ofNat 64 i) = some bs[i] := by
  obtain ⟨R, x, y, hu, hd, rfl, -⟩ := h
  subst hu
  have hx := get?_At_idx bs a i (by lia) hbs
  rw [List.getElem?_eq_getElem hi, Std.ExtHashMap.get?_eq_getElem?] at hx
  have hmem : a + BitVec.ofNat 64 i ∈ bs.At a := by
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hx]; rfl
  have hy : y[a + BitVec.ofNat 64 i]? = none := by
    apply Std.ExtHashMap.getElem?_eq_none
    intro hy
    have := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd (a + BitVec.ofNat 64 i)
    exact this (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem, hy⟩)
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hy,
    hx]
  rfl

/-- Two `Readable` facts of the same length at the same address in the same memory hold the same
bytes. -/
theorem Readable.unique {bs bs' : List UInt8} {a : BitVec 64} {m : Mem 64} (h : Readable bs a m)
    (h' : Readable bs' a m) (hl : bs.length = bs'.length) (hbs : bs.length ≤ 2 ^ 64) :
    bs = bs' := by
  apply List.ext_getElem hl
  intro i hi hi'
  have e1 := h.get? hbs hi
  have e2 := h'.get? (hl ▸ hbs) hi'
  rw [e1] at e2
  exact Option.some.inj e2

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

theorem Readable.part {bs : List UInt8} {a : BitVec 64} {m m' : Mem 64} (h : Readable bs a m')
    (hp : Part m' m) : Readable bs a m :=
  let ⟨_, hF⟩ := hp; h.mono hF rfl

theorem leanByteArray.part {p : BitVec 64} {bs : List UInt8} {m m' : Mem 64}
    (h : leanByteArray p bs m') (hp : Part m' m) : leanByteArray p bs m :=
  let ⟨_, hF⟩ := hp; h.mono hF

/-- The size field of a `leanByteArray` determines its length, and then the bytes are determined:
the memory holds at most one `ByteArray` at `p`. -/
theorem leanByteArray.unique {p : BitVec 64} {bs bs' : List UInt8} {m : Mem 64}
    (h : leanByteArray p bs m) (h' : leanByteArray p bs' m) : bs = bs' := by
  have hn := h.1.2.2
  have hn' := h'.1.2.2
  have hl : bs.length = bs'.length := by
    have e := h.2.1.unique h'.2.1 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])
    have e2 := congrArg Int.ofBytes e
    rw [ofBytes_toBytes, ofBytes_toBytes] at e2
    simp only [Int.take] at e2
    have p1 := p.isLt
    lia
  exact h.2.2.unique h'.2.2 hl (by have := p.isLt; lia)

theorem wordBytes_length (ws : List UInt64) : (wordBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordBytes, List.flatMap_cons, List.length_append, Int.toBytes_length,
      List.length_cons] at ih ⊢
    rw [ih]; lia

theorem wordBytes_cons (w : UInt64) (ws : List UInt64) :
    wordBytes (w :: ws) = Int.toBytes 8 w.toNat ++ wordBytes ws := rfl

/-- The eight bytes of word `i`. -/
theorem wordBytes_slice (ws : List UInt64) (i : Nat) (hi : i < ws.length) :
    ((wordBytes ws).drop (8 * i)).take 8 = Int.toBytes 8 ws[i].toNat := by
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

theorem toBytes_toNat_inj {v w : UInt64}
    (h : Int.toBytes 8 v.toNat = Int.toBytes 8 w.toNat) : v = w := by
  have e := congrArg Int.ofBytes h
  rw [ofBytes_toBytes, ofBytes_toBytes] at e
  simp only [Int.take] at e
  have hv := v.toNat_lt
  have hw := w.toNat_lt
  exact UInt64.toNat_inj.mp (by lia)

theorem wordBytes_inj : ∀ {vs ws : List UInt64}, vs.length = ws.length →
    wordBytes vs = wordBytes ws → vs = ws
  | [], [], _, _ => rfl
  | v :: vs, w :: ws, hl, h => by
    rw [wordBytes_cons, wordBytes_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [Int.toBytes_length])
    rw [toBytes_toNat_inj h1, wordBytes_inj (by simpa using hl) h2]

theorem leanFloatArray.mono {p : BitVec 64} {xs : List Float} {m m' : Mem 64}
    {Q : Mem 64 → Prop} (h : leanFloatArray p xs m) (hm : m' =⋆ Eq m ⋆ Q) :
    leanFloatArray p xs m' :=
  let ⟨ws, hws, hr⟩ := h.2.2
  ⟨h.1, h.2.1.mono hm rfl, ws, hws, hr.mono hm rfl⟩

theorem leanFloatArray.part {p : BitVec 64} {xs : List Float} {m m' : Mem 64}
    (h : leanFloatArray p xs m') (hp : Part m' m) : leanFloatArray p xs m :=
  let ⟨_, hF⟩ := hp; h.mono hF

/-- The size field determines the number of elements, and then the encodings are determined: the
memory holds at most one `FloatArray` at `p`. -/
theorem leanFloatArray.unique {p : BitVec 64} {xs ys : List Float} {m : Mem 64}
    (h : leanFloatArray p xs m) (h' : leanFloatArray p ys m) : xs = ys := by
  have hn := h.1.2.2
  have hn' := h'.1.2.2
  have hl : xs.length = ys.length := by
    have e := h.2.1.unique h'.2.1 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])
    have e2 := congrArg Int.ofBytes e
    rw [ofBytes_toBytes, ofBytes_toBytes] at e2
    simp only [Int.take] at e2
    have p1 := p.isLt
    lia
  obtain ⟨vs, rfl, hv⟩ := h.2.2
  obtain ⟨ws, rfl, hw⟩ := h'.2.2
  simp only [List.length_map] at hl hn hn'
  rw [wordBytes_inj hl (hv.unique hw (by simp [wordBytes_length, hl])
    (by rw [wordBytes_length]; have := p.isLt; lia))]

theorem leanString.mono {p : BitVec 64} {s : String} {m m' : Mem 64}
    {Q : Mem 64 → Prop} (h : leanString p s m) (hm : m' =⋆ Eq m ⋆ Q) : leanString p s m' :=
  ⟨h.1, h.2.1.mono hm rfl, h.2.2.1.mono hm rfl, h.2.2.2.mono hm rfl⟩

theorem leanString.part {p : BitVec 64} {s : String} {m m' : Mem 64}
    (h : leanString p s m') (hp : Part m' m) : leanString p s m :=
  let ⟨_, hF⟩ := hp; h.mono hF

/-- The size field determines the number of bytes, and the bytes determine the string: the memory
holds at most one `String` at `p`. -/
theorem leanString.unique {p : BitVec 64} {s s' : String} {m : Mem 64}
    (h : leanString p s m) (h' : leanString p s' m) : s = s' := by
  have hn := h.1.2.2
  have hn' := h'.1.2.2
  have hl : s.toByteArray.size = s'.toByteArray.size := by
    have e := h.2.1.unique h'.2.1 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])
    have e2 := congrArg Int.ofBytes e
    rw [ofBytes_toBytes, ofBytes_toBytes] at e2
    simp only [Int.take] at e2
    have p1 := p.isLt
    lia
  have L : ∀ t : String, t.toByteArray.data.toList.length = t.toByteArray.size :=
    fun t => Array.length_toList
  have hb := h.2.2.2.unique h'.2.2.2 (by rw [L, L, hl])
    (by rw [L]; have := p.isLt; lia)
  rcases s with ⟨⟨a⟩, v⟩
  rcases s' with ⟨⟨a'⟩, v'⟩
  simp only [Array.toList_inj] at hb
  subst hb
  rfl

/-- A `SysVBoxed` representation that a larger memory also holds, and that determines the
element. -/
structure SysVBoxed.Lawful (α : Type) [SysVBoxed α] : Prop where
  mono : ∀ {w : UInt64} {x : α} {m m' : Mem 64} {Q : Mem 64 → Prop},
    SysVBoxed.Boxed w x m → (m' =⋆ Eq m ⋆ Q) → SysVBoxed.Boxed w x m'
  unique : ∀ {w : UInt64} {x y : α} {m : Mem 64},
    SysVBoxed.Boxed w x m → SysVBoxed.Boxed w y m → x = y

theorem boxedScalar.unique {w : UInt64} {x y : Nat} (h : boxedScalar w x) (h' : boxedScalar w y) :
    x = y := by
  unfold boxedScalar at h h'; lia

theorem boxedWord.mono {w v : UInt64} {m m' : Mem 64} {Q : Mem 64 → Prop}
    (h : boxedWord w v m) (hm : m' =⋆ Eq m ⋆ Q) : boxedWord w v m' :=
  ⟨h.1, h.2.mono hm rfl⟩

/-- The word a box holds is determined by the memory. -/
theorem boxedWord.unique {w v v' : UInt64} {m : Mem 64} (h : boxedWord w v m)
    (h' : boxedWord w v' m) : v = v' :=
  toBytes_toNat_inj (h.2.unique h'.2 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]))

theorem SysVBoxed.lawfulUInt8 : SysVBoxed.Lawful UInt8 :=
  ⟨fun h _ => h, fun h h' => UInt8.toNat_inj.mp (boxedScalar.unique h h')⟩

theorem SysVBoxed.lawfulUInt32 : SysVBoxed.Lawful UInt32 :=
  ⟨fun h _ => h, fun h h' => UInt32.toNat_inj.mp (boxedScalar.unique h h')⟩

theorem SysVBoxed.lawfulUInt64 : SysVBoxed.Lawful UInt64 :=
  ⟨fun h hm => boxedWord.mono h hm, fun h h' => boxedWord.unique h h'⟩

theorem SysVBoxed.lawfulFloat : SysVBoxed.Lawful Float :=
  ⟨fun ⟨v, hv, h⟩ hm => ⟨v, hv, h.mono hm⟩,
   fun ⟨v, hv, h⟩ ⟨_, hv', h'⟩ => by rw [← hv, ← hv', boxedWord.unique h h']⟩

theorem leanArray.mono {α : Type} [SysVBoxed α] (L : SysVBoxed.Lawful α) {p : BitVec 64}
    {xs : List α} {m m' : Mem 64} {Q : Mem 64 → Prop} (h : leanArray p xs m)
    (hm : m' =⋆ Eq m ⋆ Q) : leanArray p xs m' :=
  let ⟨ws, hl, hr, hb⟩ := h.2.2
  ⟨h.1, h.2.1.mono hm rfl, ws, hl, hr.mono hm rfl, fun i hw hx => L.mono (hb i hw hx) hm⟩

theorem leanArray.part {α : Type} [SysVBoxed α] (L : SysVBoxed.Lawful α) {p : BitVec 64}
    {xs : List α} {m m' : Mem 64} (h : leanArray p xs m') (hp : Part m' m) : leanArray p xs m :=
  let ⟨_, hF⟩ := hp; h.mono L hF

/-- The size field determines the number of elements, the words are then determined, and each
word determines its element: the memory holds at most one `Array` at `p`. -/
theorem leanArray.unique {α : Type} [SysVBoxed α] (L : SysVBoxed.Lawful α) {p : BitVec 64}
    {xs ys : List α} {m : Mem 64} (h : leanArray p xs m) (h' : leanArray p ys m) : xs = ys := by
  have hn := h.1.2.2
  have hn' := h'.1.2.2
  have hl : xs.length = ys.length := by
    have e := h.2.1.unique h'.2.1 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])
    have e2 := congrArg Int.ofBytes e
    rw [ofBytes_toBytes, ofBytes_toBytes] at e2
    simp only [Int.take] at e2
    have p1 := p.isLt
    lia
  obtain ⟨vs, hvl, hv, hvb⟩ := h.2.2
  obtain ⟨ws, hwl, hw, hwb⟩ := h'.2.2
  have e : vs = ws := wordBytes_inj (by lia) (hv.unique hw (by simp [wordBytes_length]; lia)
    (by rw [wordBytes_length]; have := p.isLt; lia))
  subst e
  apply List.ext_getElem hl
  intro i hi hi'
  exact L.unique (hvb i (by lia) hi) (hwb i (by lia) hi')

/-- What the arguments require of the caller's frame (`SysVFn.Pre`) holds in a part of the entry
memory. -/
theorem SysV.Call.pre {d : Nat} {C S R P : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (h : SysV.Call d (C ⋆ (S ⋆ WithPre R P)) ra t) : ∃ m', P m' ∧ Part m' t.dmem := by
  obtain ⟨m1, h1, p1⟩ := Part.right h.2.2
  obtain ⟨m2, h2, p2⟩ := Part.right h1
  obtain ⟨m3, h3, p3⟩ := Part.right h2
  obtain ⟨m4, h4, p4⟩ := Part.right h3
  exact ⟨m4, h4.2, p4.trans (p3.trans (p2.trans p1))⟩

/-- What a proof needs of an object representation: a larger memory also holds it, and it
determines the value. `asm_exec` uses it to carry the objects of `SysVFn.Pre` to the entry
memory and to identify each argument with the value that memory holds. -/
class SysVObj.Lawful (α : Type) [SysVObj α] : Prop where
  part : ∀ {p : BitVec 64} {x : α} {m m' : Mem 64}, SysVObj.At p x m' → Part m' m →
    SysVObj.At p x m
  unique : ∀ {p : BitVec 64} {x y : α} {m : Mem 64}, SysVObj.At p x m → SysVObj.At p y m → x = y

instance : SysVObj.Lawful ByteArray where
  part h hp := leanByteArray.part h hp
  unique {_ x y _} h h' := by
    rcases x with ⟨⟨a⟩⟩
    rcases y with ⟨⟨b⟩⟩
    have e : a = b := leanByteArray.unique h h'
    subst e
    rfl

instance : SysVObj.Lawful FloatArray where
  part h hp := leanFloatArray.part h hp
  unique {_ x y _} h h' := by
    rcases x with ⟨⟨a⟩⟩
    rcases y with ⟨⟨b⟩⟩
    have e : a = b := leanFloatArray.unique h h'
    subst e
    rfl

instance : SysVObj.Lawful String where
  part h hp := leanString.part h hp
  unique h h' := leanString.unique h h'

theorem SysVObj.lawful_array {α : Type} [SysVBoxed α] [SysVObj (Array α)]
    (hAt : ∀ p (a : Array α), SysVObj.At p a = leanArray p a.toList) (L : SysVBoxed.Lawful α) :
    SysVObj.Lawful (Array α) where
  part h hp := by rw [hAt] at h ⊢; exact leanArray.part L h hp
  unique h h' := by
    rw [hAt] at h h'
    exact Array.toList_inj.mp (leanArray.unique L h h')

instance : SysVObj.Lawful (Array UInt8) := SysVObj.lawful_array (fun _ _ => rfl) SysVBoxed.lawfulUInt8
instance : SysVObj.Lawful (Array UInt32) :=
  SysVObj.lawful_array (fun _ _ => rfl) SysVBoxed.lawfulUInt32
instance : SysVObj.Lawful (Array UInt64) :=
  SysVObj.lawful_array (fun _ _ => rfl) SysVBoxed.lawfulUInt64
instance : SysVObj.Lawful (Array Float) := SysVObj.lawful_array (fun _ _ => rfl) SysVBoxed.lawfulFloat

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
