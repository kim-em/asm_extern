/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import LeanObjectModel

/-!
# Stand-ins for `lean_object_model` statements that have not landed

The in-place form (`AsmExtern.InPlace.Spec`) needs statements from `lean_object_model` that its
pinned commit does not have (design note `inplace-exclusive.md` §1.4). They are in
`lean_object_model` PR #115; each is stated here with the same name, namespace and signature,
and a docstring naming the upstream statement it stands for. When that PR is pinned, this file
is deleted and its users import the upstream statements instead.

* `BorrowedArg` and `BorrowKept`, a premise about Lean's compiler, as definitions. `BorrowKept`
  is never assumed: the theorems that need it take it as a hypothesis.
* `Uniq.not_borrowed`, `BorrowedArg.ne_of_uniq` and `exclusive_frame_borrowed`, its consequences
  for an exclusive owned argument.
* `ValueAt.byteArray_write`, the value-level write of a `ByteArray`'s data, proved from
  `ValueAt.byteArray_ofView`.

Nothing here is an axiom.
-/

@[expose] public section

namespace LeanObjectModel

/-- **Stand-in** for `lean_object_model`'s `BorrowedArg` (PR #115): `a` is passed as a borrowed
argument of the call (`own`, `args` as in `ownedRefs`). -/
def BorrowedArg (own : List Own) (args : List AbiVal) (a : Nat) : Prop :=
  (Own.borrowed, AbiVal.obj a) ∈ own.zip args

/-- **Stand-in** for `lean_object_model`'s `BorrowKept` (PR #115): at call entry, every object
passed borrowed has a single-threaded count above the references the call consumes, so a
reference outside the call keeps it alive. `ExplicitRC` implements it by an increment before a
call that passes one variable both as owned and as borrowed (`LCNF/ExplicitRC.lean:454-471`). It
is a trusted premise about the compiler, like `BorrowedLive`, and is a hypothesis wherever it is
used. -/
def BorrowKept (H : LeanHeap) (own : List Own) (args : List AbiVal) : Prop :=
  ∀ a, BorrowedArg own args a → ∀ o n, H a = some o → rcKind o.1.rc = .st n →
    ownedRefs own args a < n

/-- **Stand-in** for `lean_object_model`'s `Uniq.not_borrowed` (PR #115): an exclusive object
that the call may mutate is not also one of its borrowed arguments. -/
theorem Uniq.not_borrowed {H : LeanHeap} {own : List Own} {args : List AbiVal} {p : Nat}
    (hu : Uniq H p) (hk : BorrowKept H own args) (hown : RightToMutate own args p) :
    ¬ BorrowedArg own args p := fun hb => by
  obtain ⟨o, ho, h1⟩ := hu
  have h := hk p hb o 1 ho (by rw [h1]; rfl)
  unfold RightToMutate at hown
  lia

/-- **Stand-in** for `lean_object_model`'s `BorrowedArg.ne_of_uniq` (PR #115): a borrowed
argument is not the exclusive object the call may mutate. -/
theorem BorrowedArg.ne_of_uniq {H : LeanHeap} {own : List Own} {args : List AbiVal} {p w : Nat}
    (hw : BorrowedArg own args w) (hu : Uniq H p) (hk : BorrowKept H own args)
    (hown : RightToMutate own args p) : w ≠ p :=
  fun e => Uniq.not_borrowed hu hk hown (e ▸ hw)

/-- **Stand-in** for `lean_object_model`'s `exclusive_frame_borrowed` (PR #115): writing an
exclusive owned argument `p` preserves every representation fact about a borrowed argument `w`
of the same call. -/
theorem exclusive_frame_borrowed {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {ext : Nat → Nat} {own : List Own} {args : List AbiVal} {p w : Nat} {x : α}
    (hS : RCSound H ext) (hu : Uniq H p) (hown : RightToMutate own args p)
    (hext : ∀ q, ownedRefs own args q ≤ ext q) (hk : BorrowKept H own args)
    (hw : BorrowedArg own args w) (hH' : ∀ a, a ≠ p → SameShape H H' a)
    (hx : LeanRepr.boxed H x w) : LeanRepr.boxed H' x w :=
  exclusive_frame hS hu hown hext (hw.ne_of_uniq hu hk hown) hH' hx

/-- **Stand-in** for `lean_object_model`'s `ValueAt.byteArray_write`
(`LeanObjectModel/PointsToWrite.lean`, PR #115): a view that agrees with the view of `r` outside
its data `[p + 24, p + 24 + r.size)` and holds `bs`, of the same length, there, is a view of the
`ByteArray` with data `bs`. -/
theorem ValueAt.byteArray_write {A : AddrProfile} {view view' : ByteReader} {p : Nat}
    {r : ByteArray} {bs : List UInt8} (h : p ⇝[A; view] r)
    (hw : WritesOnly view view' (p + Layout.sarrayDataOff) r.size)
    (hd : BytesAt view' (p + Layout.sarrayDataOff) bs) (hlen : bs.length = r.size) :
    p ⇝[A; view'] (⟨bs.toArray⟩ : ByteArray) := by
  have hok := h.byteArray_addr
  have hsz := h.byteArray_size
  have hs : (⟨bs.toArray⟩ : ByteArray).size = r.size := by
    show bs.toArray.size = r.size
    rw [List.size_toArray, hlen]
  refine ValueAt.byteArray_ofView (hs ▸ hok) (fun i hi => ?_) (by simpa using hd)
  rw [leBytes_length] at hi
  rw [hw _ (.inl (by simp only [Layout.offSize, Layout.sarrayDataOff]; lia)), hs]
  exact hsz i (by rw [leBytes_length]; exact hi)

end LeanObjectModel
