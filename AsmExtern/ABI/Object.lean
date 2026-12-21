/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import AsmExtern.Access.Reads
public import LeanObjectModel
import all Kraken.Separation
import all Kraken.Mem
import all Kraken.X64.Semantics
import all Kraken.X64.BitVec

/-!
# Borrowed Lean objects

An `@&` argument of a type that Lean passes as an object (`ByteArray`, `FloatArray`, `String`,
`Array UInt64`, …) is a pointer `p : lean_object*`, in the next INTEGER register (or stack word).
The callee may only read the object, so the model is a read-only fact about the entry memory, not
owned memory. It is stated with the definitions of `lean_object_model` (the library
`LeanObjectModel` of kim-em/lean-object-model), the model of Lean objects that the other FFI proofs
share:

* `memReader m`, the byte reader of a Kraken memory `m`: the byte at each address below `2 ^ 64`
  that `m` holds.
* `ByteArray.At p b m`, `FloatArray.At`, `String.At` and `Array.At`:
  `p.toNat ⇝[.x86_64_4level; memReader m] b`, `lean_object_model`'s assertion (`ValueAt`) that
  some heap `H` (`LeanHeap`) holds a representation of `b` at `p` (`IsByteArray H p b`,
  `IsFloatArray`, `IsString`, `IsArray`), and that `memReader m` is a view of `H` from the root
  `p` (`EncodesView .x86_64_4level H (· = p) (memReader m)`): it agrees with a byte encoding of
  `H` on the footprint of every object reached from `p` through array elements. The facts are
  stated at the address profile `AddrProfile.x86_64_4level` (x86-64 with four-level paging), so
  every object of `H`, and with it every footprint, lies in `[0, 2 ^ 47)`. The footprint (`Obj.footprint`) is `m_size` at `p + 8`, `m_length` at `p + 24` for a string, the
  data (at `p + 24`, or `p + 32` for a string), and, of each box an array element points to, the
  payload at offset 8 and the tag byte `m_tag` at offset 7 (a box is a constructor object). It
  leaves out every other header byte (in particular the reference count `m_rc`, which other
  threads may change), `m_capacity`, the bytes after the last element, and the NUL after a
  string's bytes. Outside the footprint the memory need hold nothing. The facts do not
  separate: two arguments may be the same object.
* The API of each fact: `.part`, the same fact about a memory that a part of it holds, and
  `.unique`, at most one value at `p`. The fields, as separating facts about Kraken's memory
  (`m =⋆ Eq (bs.At a) ⋆ R`), which is what `kstep` reads, come from the read lemmas of
  `lean_object_model` (`ValueAt.byteArray_size`, …) in `AsmExtern.ObjRead`, outside the trusted
  base.
* `SysVObj` and `SysVObj.Lawful`, the ABI's dispatch from an argument type to its fact and its
  API, used by `SysVFn` and `asm_exec`.

An object argument contributes to both parts of `SysVFn`: `Pre` asks that the caller's frame
holds some value of the type at the pointer, and `Spec` holds for every value the entry memory
holds there.
-/

open Kraken.X64
open LeanObjectModel (ByteReader BytesAt WordAt EncodesView IsByteArray IsFloatArray IsString
  IsArray LeanHeap LeanRepr ValueAt leBytes)

universe u

@[expose] public section

namespace AsmExtern

/-! ### The byte reader of a Kraken memory -/

/-- The byte reader of the memory `m`: the byte `m` holds at each address below `2 ^ 64`. This is
the reader that `ByteArray.At` and the other object facts give to `lean_object_model`'s
`ValueAt`. -/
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

/-! ### The object facts -/

/-- The memory `m` holds a `ByteArray` `b` at `p`: `p.toNat ⇝[.x86_64_4level; memReader m] b`,
`lean_object_model`'s assertion that the reader of `m` is a view, from `p`, of a heap holding `b`
there, at the address profile `AddrProfile.x86_64_4level` (every footprint in `[0, 2 ^ 47)`). -/
def _root_.ByteArray.At (p : BitVec 64) (b : ByteArray) (m : Mem 64) : Prop :=
  p.toNat ⇝[.x86_64_4level; memReader m] b

/-- The memory `m` holds a `FloatArray` `a` at `p`
(`p.toNat ⇝[.x86_64_4level; memReader m] a`). -/
def _root_.FloatArray.At (p : BitVec 64) (a : FloatArray) (m : Mem 64) : Prop :=
  p.toNat ⇝[.x86_64_4level; memReader m] a

/-- The memory `m` holds a `String` `s` at `p` (`p.toNat ⇝[.x86_64_4level; memReader m] s`). -/
def _root_.String.At (p : BitVec 64) (s : String) (m : Mem 64) : Prop :=
  p.toNat ⇝[.x86_64_4level; memReader m] s

/-- The memory `m` holds an `Array` `xs` at `p` (`p.toNat ⇝[.x86_64_4level; memReader m] xs`):
its elements as `LeanRepr` represents them, a boxed scalar or a pointer to a box. -/
def _root_.Array.At {α : Type} [LeanRepr α] (p : BitVec 64) (xs : Array α) (m : Mem 64) : Prop :=
  p.toNat ⇝[.x86_64_4level; memReader m] xs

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

/-- A memory holds the `FloatArray` that one of its parts holds. -/
theorem _root_.FloatArray.At.part {a : FloatArray} (h : FloatArray.At p a m') (hp : Part m' m) :
    FloatArray.At p a m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `FloatArray` at `p`. -/
theorem _root_.FloatArray.At.unique {a c : FloatArray} (h : FloatArray.At p a m)
    (h' : FloatArray.At p c m) : a = c :=
  ValueAt.floatArray_unique h h'

/-- A memory holds the `String` that one of its parts holds. -/
theorem _root_.String.At.part {s : String} (h : String.At p s m') (hp : Part m' m) :
    String.At p s m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `String` at `p`. -/
theorem _root_.String.At.unique {s t : String} (h : String.At p s m) (h' : String.At p t m) :
    s = t :=
  ValueAt.string_unique h h'

/-- A memory holds the `Array` that one of its parts holds. -/
theorem _root_.Array.At.part {α : Type} [LeanRepr α] {xs : Array α} (h : Array.At p xs m')
    (hp : Part m' m) : Array.At p xs m :=
  ValueAt.mono h (memReader_part hp)

/-- A memory holds at most one `Array` at `p`, of an element type that a view determines. -/
theorem _root_.Array.At.unique {α : Type} [LeanRepr α] (hα : LeanRepr.ViewUnique α)
    {xs ys : Array α} (h : Array.At p xs m) (h' : Array.At p ys m) : xs = ys :=
  ValueAt.unique (LeanObjectModel.viewUnique_array hα) h h'

end

/-! ### The type dispatch of the ABI

`SysVObj` and `SysVObj.Lawful` are how `SysVFn` and `asm_exec` find the object fact of an
argument type and its API; proofs use the facts (`ByteArray.At`, …) and their lemmas directly. -/

/-- The object fact of a Lean type that is passed as a borrowed object, such as
`ByteArray.At`. -/
class SysVObj (α : Type) where
  At : BitVec 64 → α → Mem 64 → Prop

instance instSysVObjByteArray : SysVObj ByteArray := ⟨ByteArray.At⟩
instance instSysVObjFloatArray : SysVObj FloatArray := ⟨FloatArray.At⟩
instance instSysVObjString : SysVObj String := ⟨String.At⟩
instance instSysVObjArrayUInt8 : SysVObj (Array UInt8) := ⟨Array.At⟩
instance instSysVObjArrayUInt32 : SysVObj (Array UInt32) := ⟨Array.At⟩
instance instSysVObjArrayUInt64 : SysVObj (Array UInt64) := ⟨Array.At⟩
instance instSysVObjArrayFloat : SysVObj (Array Float) := ⟨Array.At⟩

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
entry memory (`part`), and to identify each argument with the value that memory holds
(`unique`). -/
class SysVObj.Lawful (α : Type) [SysVObj α] : Prop where
  part : ∀ {p : BitVec 64} {x : α} {m m' : Mem 64}, SysVObj.At p x m' → Part m' m →
    SysVObj.At p x m
  unique : ∀ {p : BitVec 64} {x y : α} {m : Mem 64}, SysVObj.At p x m → SysVObj.At p y m → x = y

instance : SysVObj.Lawful ByteArray := ⟨ByteArray.At.part, ByteArray.At.unique⟩
instance : SysVObj.Lawful FloatArray := ⟨FloatArray.At.part, FloatArray.At.unique⟩
instance : SysVObj.Lawful String := ⟨String.At.part, String.At.unique⟩

instance : SysVObj.Lawful (Array UInt8) :=
  ⟨Array.At.part, Array.At.unique LeanObjectModel.viewUnique_uint8⟩
instance : SysVObj.Lawful (Array UInt32) :=
  ⟨Array.At.part, Array.At.unique LeanObjectModel.viewUnique_uint32⟩
instance : SysVObj.Lawful (Array UInt64) :=
  ⟨Array.At.part, Array.At.unique LeanObjectModel.viewUnique_uint64⟩
instance : SysVObj.Lawful (Array Float) :=
  ⟨Array.At.part, Array.At.unique LeanObjectModel.viewUnique_float⟩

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
