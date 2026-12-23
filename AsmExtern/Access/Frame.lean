/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.FirstReturn
public import AsmExtern.Access.Checked
import all Kraken.X64.Semantics
import all Kraken.Mem
import all Kraken.Effects

open Kraken (Labels WellFormedLayout)
open Kraken.X64

/-!
# Locality of admitted float routines

The first-return theorem (`Profile.firstReturn`) is stated for an entry
memory that satisfies the call's precondition. With an object argument, that precondition names
only the bytes the routine may read (the object's footprint), while the real memory also holds
the rest of the object (its header, whose reference count other threads may change) and the rest
of the process. This file shows that the run in the larger memory is the image of the run in the
smaller one: `frame X s` is the state `s` with the memory `X` added underneath, and
`firstReturn_frame` transfers a `FirstReturnF` from `s` to `frame X s`. The transferred run reads
only through the small run's read spans (in particular, an indexed load only reads bytes of the
small entry memory), writes only through its write spans, and ends in the frames of its
outcomes.

The proof is a simulation (`Sub M`) between the effect tree of one instruction in `s` and in
`M.app s`, for a change of memory `M : Sim` that commutes with the loads and stores of bytes in
`M.ok`: every load of such bytes that succeeds in `s` reads the same bytes in `M.app s`, every
store of them commutes with `M`, and a failure of the tree from `s`, or a request outside `M.ok`,
may correspond to anything. A Kraken access requests exactly the bytes it loads or stores
(`Sub.access_read`, `Sub.access_write`), so where the requests stay in `M.ok`, so do the bytes.
Adding `X` underneath (`under X`, with `frame X = (under X).app`) commutes with every load that
succeeds (`loadInt_union`) and every store (`storeInt_union`).
-/

universe u

public section
namespace AsmExtern.Frame

theorem get?_union_of {X m : Mem 64} {k : BitVec 64} {b : UInt8} (h : m.get? k = some b) :
    (X.union m).get? k = some b := by
  rw [Std.ExtHashMap.get?_eq_getElem?] at h ⊢
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h]
  rfl

theorem mapM_union {X m : Mem 64} :
    ∀ (l : List (BitVec 64)) (bs : List UInt8), (l.map m.get?).mapM id = some bs →
      (l.map (X.union m).get?).mapM id = some bs
  | [], bs, h => h
  | k :: l, bs, h => by
    rw [List.map_cons, List.mapM_cons] at h ⊢
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs', hbs', h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨b, get?_union_of hb,
      Option.bind_eq_some_iff.mpr ⟨bs', mapM_union l bs' hbs', h⟩⟩

theorem loadInt_union {X m : Mem 64} {a : BitVec 64} {n : Nat} {i : Int}
    (h : Mem.loadInt m a n = some i) : Mem.loadInt (X.union m) a n = some i := by
  unfold Mem.loadInt Mem.loadBytes at *
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  have := mapM_union (X := X) ((List.range n).map fun i => a + BitVec.ofNat 64 i) bs
    (by rw [List.map_map]; exact hbs)
  rw [List.map_map] at this
  exact congrArg (Option.map Int.ofBytes) this

theorem storeInt_union (X m : Mem 64) (a : BitVec 64) (n : Nat) (v : Int) :
    Mem.storeInt (X.union m) a n v = X.union (Mem.storeInt m a n v) := by
  unfold Mem.storeInt Mem.storeBytes
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Option.or_assoc]

/-- A change of the data memory that a step commutes with, as long as the step's requests avoid
the addresses outside `ok`: a load of bytes in `ok` that succeeds in `m` reads the same in `mem m`,
and a store to bytes in `ok` commutes with `mem`. -/
structure Sim where
  /-- The change of memory. -/
  mem : Mem 64 → Mem 64
  /-- The addresses the requests must stay in. -/
  ok : BitVec 64 → Prop
  load {m : Mem 64} {a : BitVec 64} {n : Nat} {i : Int} : (∀ j < n, ok (a + .ofNat 64 j)) →
    Mem.loadInt m a n = some i → Mem.loadInt (mem m) a n = some i
  store (m : Mem 64) (a : BitVec 64) (n : Nat) (v : Int) : (∀ j < n, ok (a + .ofNat 64 j)) →
    mem (Mem.storeInt m a n v) = Mem.storeInt (mem m) a n v

/-- The state `s` with its memory changed by `M`. -/
@[expose] def Sim.app (M : Sim) (s : MachineData) : MachineData := { s with dmem := M.mem s.dmem }

/-- Adding the memory `X` below the state's own (where both have a byte, the state's is kept),
for requests anywhere. -/
@[expose] def under (X : Mem 64) : Sim where
  mem := X.union
  ok _ := True
  load _ h := loadInt_union h
  store m a n v _ := (storeInt_union X m a n v).symm

/-- The state `s` with the memory `X` added, below `s`'s own (where both have a byte, `s`'s is
kept). -/
@[expose, reducible] def frame (X : Mem 64) : MachineData → MachineData := (under X).app

/-- `Sub M e e'`: `e'` is `e` run on memory changed by `M`: the same accesses, the changed
outcomes, and anything at all where `e` fails or where a request leaves `M.ok`. -/
inductive Sub (M : Sim) : Effects → Effects → Prop
  | done (st : MachineState) : Sub M (.done st) (.done ⟨M.app st.data, st.pc⟩)
  | read (sp) (k k' : Unit → Effects) : (∀ u, SpanIn M.ok sp → Sub M (k u) (k' u)) →
      Sub M (.require_read_access sp k) (.require_read_access sp k')
  | write (sp) (k k' : Unit → Effects) : (∀ u, SpanIn M.ok sp → Sub M (k u) (k' u)) →
      Sub M (.require_write_access sp k) (.require_write_access sp k')
  | exec (sp) (k k' : Unit → Effects) : (∀ u, Sub M (k u) (k' u)) →
      Sub M (.require_exec_access sp k) (.require_exec_access sp k')
  | undef {α : Type} [Kraken.NondetSupportingType α] (k k' : α → Effects) :
      (∀ v, Sub M (k v) (k' v)) → Sub M (Kraken.Effects.undefined k) (Kraken.Effects.undefined k')
  | nmload (dm a b k) (e' : Effects) : Sub M (.nonmem_load dm a b k) e'
  | nmstore (dm a) {b} (v : BitVec b) (k) (e' : Effects) : Sub M (.nonmem_store dm a v k) e'
  | unimpl (m) (e' : Effects) : Sub M (.unimplemented m) e'
  | gp (a w) (e' : Effects) : Sub M (.gp_unaligned a w) e'
  | de (e' : Effects) : Sub M .divide_error e'
  | usp (sp) (e' : Effects) : Sub M (.unaligned_sp sp) e'

theorem ofNat_toNat_add (a : BitVec 64) (j : Nat) :
    (BitVec.ofNat 64 (a.toNat + j) : BitVec 64) = a + .ofNat 64 j :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, Nat.add_mod])

theorem Width.toNat_bytes (w : Width) : (UInt64.ofNat w.bytes).toNat = w.bytes := by
  cases w <;> rfl

theorem AvxWidth.toNat_bytes (w : AvxWidth) : (UInt64.ofNat w.bytes).toNat = w.bytes := by
  cases w <;> rfl

namespace Sub
variable {M : Sim}

/-- **A Kraken access requests exactly its bytes.** The one or two spans that `require_access`
requests for `n` bytes at `a` are exactly the addresses `a + j`, `j < n`; where they are in `M.ok`,
so is each of these. -/
theorem access_read {a : BitVec 64} {n : UInt64} {k k' : Unit → Effects}
    (h : ∀ u, (∀ j < n.toNat, M.ok (a + .ofNat 64 j)) → Sub M (k u) (k' u)) :
    Sub M (Kraken.require_access .require_read_access a n k)
      (Kraken.require_access .require_read_access a n k') := by
  unfold Kraken.require_access
  dsimp only
  have hn := n.toNat_lt_size
  have ha := a.isLt
  split
  · refine .read _ _ _ fun u hsp => h u fun j hj => ?_
    have := hsp (a.toNat + j) (by simp) (by simp; lia)
    rwa [ofNat_toNat_add] at this
  · rename_i hlt
    refine .read _ _ _ fun _ hsp1 => .read _ _ _ fun u hsp2 => h u fun j hj => ?_
    by_cases hj' : a.toNat + j < 2 ^ 64
    · have := hsp1 (a.toNat + j) (by simp) (by simp; lia)
      rwa [ofNat_toNat_add] at this
    · have := hsp2 (a.toNat + j - 2 ^ 64) (by simp) (by simp at hlt ⊢; lia)
      have e : (BitVec.ofNat 64 (a.toNat + j - 2 ^ 64) : BitVec 64) = a + .ofNat 64 j := by
        rw [← ofNat_toNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hj')]
      rwa [e] at this

theorem access_write {a : BitVec 64} {n : UInt64} {k k' : Unit → Effects}
    (h : ∀ u, (∀ j < n.toNat, M.ok (a + .ofNat 64 j)) → Sub M (k u) (k' u)) :
    Sub M (Kraken.require_access .require_write_access a n k)
      (Kraken.require_access .require_write_access a n k') := by
  unfold Kraken.require_access
  dsimp only
  have hn := n.toNat_lt_size
  have ha := a.isLt
  split
  · refine .write _ _ _ fun u hsp => h u fun j hj => ?_
    have := hsp (a.toNat + j) (by simp) (by simp; lia)
    rwa [ofNat_toNat_add] at this
  · rename_i hlt
    refine .write _ _ _ fun _ hsp1 => .write _ _ _ fun u hsp2 => h u fun j hj => ?_
    by_cases hj' : a.toNat + j < 2 ^ 64
    · have := hsp1 (a.toNat + j) (by simp) (by simp; lia)
      rwa [ofNat_toNat_add] at this
    · have := hsp2 (a.toNat + j - 2 ^ 64) (by simp) (by simp at hlt ⊢; lia)
      have e : (BitVec.ofNat 64 (a.toNat + j - 2 ^ 64) : BitVec 64) = a + .ofNat 64 j := by
        rw [← ofNat_toNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hj')]
      rwa [e] at this

theorem load {s : MachineData} {a : BitVec 64} {w : Width} {Ks Kb : w.type → MachineData → Effects}
    (h : ∀ v, Sub M (Ks v s) (Kb v (M.app s))) :
    Sub M (s.load a w Ks) ((M.app s).load a w Kb) := by
  unfold MachineData.load
  refine access_read fun _ hA => ?_
  rw [Width.toNat_bytes] at hA
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .nmload _ _ _ _ _
  | some i =>
    have : Mem.loadInt (M.app s).dmem a w.bytes = some i := M.load hA hl
    simp only [this]
    exact h _

theorem store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type}
    {Ks Kb : MachineData → Effects} (h : ∀ s', Sub M (Ks s') (Kb (M.app s'))) :
    Sub M (s.store a v Ks) ((M.app s).store a v Kb) := by
  unfold MachineData.store
  refine access_write fun _ hA => ?_
  rw [Width.toNat_bytes] at hA
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .nmstore _ _ _ _ _
  | some i =>
    have : Mem.loadInt (M.app s).dmem a w.bytes = some i := M.load hA hl
    simp only [this]
    have e : { M.app s with dmem := Mem.storeInt (M.app s).dmem a w.bytes v.toInt } =
        M.app { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt } := by
      simp only [Sim.app, M.store _ _ _ _ hA]
    rw [e]
    exact h _

theorem loadAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {c : Bool}
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v, Sub M (Ks v s) (Kb v (M.app s))) :
    Sub M (s.loadAvx a w Ks c) ((M.app s).loadAvx a w Kb c) := by
  unfold MachineData.loadAvx
  split
  · exact .gp _ _ _
  refine access_read fun _ hA => ?_
  rw [AvxWidth.toNat_bytes] at hA
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .unimpl _ _
  | some i =>
    have : Mem.loadInt (M.app s).dmem a w.bytes = some i := M.load hA hl
    simp only [this]
    exact h _

theorem storeAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {v : w.type} {c : Bool}
    {Ks Kb : MachineData → Effects} (h : ∀ s', Sub M (Ks s') (Kb (M.app s'))) :
    Sub M (s.storeAvx a v Ks c) ((M.app s).storeAvx a v Kb c) := by
  unfold MachineData.storeAvx
  split
  · exact .gp _ _ _
  refine access_write fun _ hA => ?_
  rw [AvxWidth.toNat_bytes] at hA
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .unimpl _ _
  | some i =>
    have : Mem.loadInt (M.app s).dmem a w.bytes = some i := M.load hA hl
    simp only [this]
    have e : { M.app s with dmem := Mem.storeInt (M.app s).dmem a w.bytes v.toInt } =
        M.app { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt } := by
      simp only [Sim.app, M.store _ _ _ _ hA]
    rw [e]
    exact h _

/-- The framed tree succeeds where the tree does, with the framed outcomes. -/
theorem all {e e' : Effects} (h : Sub M e e') (hA : ∀ a, M.ok a) {Q : MachineState → Prop}
    (ha : e.All fun st => Q ⟨M.app st.data, st.pc⟩) : e'.All Q := by
  induction h with
  | done st => exact ha
  | read _ _ _ _ ih | write _ _ _ _ ih => exact ih () (fun _ _ _ => hA _) ha
  | exec _ _ _ _ ih => exact ih () ha
  | undef _ _ _ ih => exact fun v => ih v (ha v)
  | _ => exact ha.elim

/-- The framed tree makes the same accesses as the tree, where the tree succeeds. -/
theorem safeA {e e' : Effects} (h : Sub M e e') (hA : ∀ a, M.ok a) {Q : MachineState → Prop}
    (ha : e.All Q)
    {ok wok : Std.Rco Kraken.AddressBound → Prop} {P : MachineState → Prop}
    (hs : Profile.SafeA ok wok (fun st => P ⟨M.app st.data, st.pc⟩) e) :
    Profile.SafeA ok wok P e' := by
  induction h with
  | done st => exact hs
  | read _ _ _ _ ih => exact ⟨hs.1, ih () (fun _ _ _ => hA _) ha hs.2⟩
  | write _ _ _ _ ih => exact ⟨hs.1, ih () (fun _ _ _ => hA _) ha hs.2⟩
  | exec _ _ _ _ ih => exact ih () ha hs
  | undef _ _ _ ih => exact fun v => ih v (ha v) (hs v)
  | _ => exact ha.elim

theorem ite {c : Prop} [Decidable c] {a b a' b' : Effects} (ha : Sub M a a') (hb : Sub M b b') :
    Sub M (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

end Sub

/-! ### Operands -/

section
variable [Labels] {_ : AddressSize} {M : Sim}

theorem sub_regOrMem {w : Width} (o : RegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v s', Sub M (Ks v s') (Kb v (M.app s'))) :
    Sub M (o.interp s p Ks) (o.interp (M.app s) p Kb) := by
  cases o with
  | reg r => exact h _ _
  | mem a => exact Sub.load fun v => h v s

theorem sub_operand {w : Width} (o : Operand w) (s : MachineData) (p : Std.Rco Int64)
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v s', Sub M (Ks v s') (Kb v (M.app s'))) :
    Sub M (o.interp s p Ks) (o.interp (M.app s) p Kb) := by
  cases o with
  | regOrMem rm => exact sub_regOrMem rm s p h
  | imm v => exact h _ _

theorem sub_set {w : Width} (d : Dst w) (v : w.type) (s b : MachineData) (p : Std.Rco Int64)
    {Ks Kb : MachineData → Effects} (hb : b = M.app s)
    (h : ∀ s', Sub M (Ks s') (Kb (M.app s'))) :
    Sub M (s.set d v p Ks) (b.set d v p Kb) := by
  subst hb
  cases d with
  | reg r => exact h _
  | mem a => exact Sub.store h

end

variable {M : Sim}

theorem sub_load' {s b : MachineData} {a a' : BitVec 64} {w : Width}
    {Ks Kb : w.type → MachineData → Effects} (hb : b = M.app s) (ha : a = a')
    (h : ∀ v, Sub M (Ks v s) (Kb v (M.app s))) :
    Sub M (s.load a w Ks) (b.load a' w Kb) := by
  subst hb ha; exact Sub.load h

theorem sub_store' {s b : MachineData} {a a' : BitVec 64} {w : Width} {v : w.type}
    {Ks Kb : MachineData → Effects} (hb : b = M.app s) (ha : a = a')
    (h : ∀ s', Sub M (Ks s') (Kb (M.app s'))) :
    Sub M (s.store a v Ks) (b.store a' v Kb) := by
  subst hb ha; exact Sub.store h

theorem sub_relRegOrMem [Labels] [AddressSize] (o : RelRegOrMem) (s : MachineData)
    (p : Std.Rco Int64) {Ks Kb : BitVec 64 → MachineData → Effects}
    (h : ∀ v s', Sub M (Ks v s') (Kb v (M.app s'))) :
    Sub M (o.interp s p Ks) (o.interp (M.app s) p Kb) := by
  cases o with
  | rel c => exact h _ _
  | reg r => exact h _ _
  | mem a => exact Sub.load fun v => h v s

theorem sub_repeatString [Labels] [AddressSize]
    {ss sb : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s (Ks Kb : MachineData → Effects), (∀ s', Sub M (Ks s') (Kb (M.app s'))) →
      Sub M (ss s Ks) (sb (M.app s) Kb)) :
    ∀ (count : Nat) (s : MachineData) {ns nb : MachineData → Effects},
      (∀ s', Sub M (ns s') (nb (M.app s'))) →
      Sub M (MachineData.repeatString ss count s ns) (MachineData.repeatString sb count (M.app s) nb)
  | 0, s, _, _, hn => hn s
  | count + 1, s, _, _, hn =>
    hstep s _ _ fun s' => sub_repeatString hstep count (s'.stepString .rcx (-1)) hn

theorem sub_avxRegOrMem [Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (s : MachineData) (p : Std.Rco Int64) (c : Bool)
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v s', Sub M (Ks v s') (Kb v (M.app s'))) :
    Sub M (o.interp s p Ks c) (o.interp (M.app s) p Kb c) := by
  cases o with
  | avx r => exact h _ _
  | mem a => exact Sub.loadAvx fun v => h v s

theorem sub_setAvx [Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w) (v : w.type)
    (s b : MachineData) (p : Std.Rco Int64) (c : Bool)
    {Ks Kb : MachineData → Effects} (hb : b = M.app s)
    (h : ∀ s', Sub M (Ks s') (Kb (M.app s'))) :
    Sub M (s.setAvx d v p Ks c) (b.setAvx d v p Kb c) := by
  subst hb
  cases d with
  | avx r => exact h _
  | mem a => exact Sub.storeAvx h

theorem sub_setAvxLegacy [Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w) (v : w.type)
    (s b : MachineData) (p : Std.Rco Int64) (c : Bool)
    {Ks Kb : MachineData → Effects} (hb : b = M.app s)
    (h : ∀ s', Sub M (Ks s') (Kb (M.app s'))) :
    Sub M (s.setAvxLegacy d v p Ks c) (b.setAvxLegacy d v p Kb c) := by
  subst hb
  cases d with
  | avx r => exact h _
  | mem a => exact Sub.storeAvx h

/-- Closes `Sub` goals for an operation's tree by following its structure. -/
syntax "sub_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| sub_tac) => `(tactic| repeat (first
      | intro _ _
      | intro _
      | (exact hn _)
      | (exact hj _ _)
      | (split <;> exact hn _)
      | (refine sub_operand _ _ _ ?_)
      | (refine sub_regOrMem _ _ _ ?_)
      | (refine sub_set _ _ _ _ _ rfl ?_)
      | (refine Sub.ite ?_ ?_)
      | (refine Sub.undef _ _ ?_)
      | (exact Sub.de _)
      | (refine sub_load' rfl rfl ?_)
      | (refine sub_store' rfl rfl ?_)
      | (refine sub_relRegOrMem _ _ _ ?_)
      | (refine sub_avxRegOrMem _ _ _ _ ?_)
      | (refine sub_setAvx _ _ _ _ _ _ rfl ?_)
      | (refine sub_setAvxLegacy _ _ _ _ _ _ rfl ?_)))

/-- Every general-purpose operation's tree is simulated by its framed tree. -/
theorem sub_op [Labels] [AddressSize] {M : Sim} {w : Width} (o : Operation w) (s : MachineData)
    (p : Std.Rco Int64) {ns nb : MachineData → Effects} {js jb : Int64 → MachineData → Effects}
    (hn : ∀ s', Sub M (ns s') (nb (M.app s'))) (hj : ∀ a s', Sub M (js a s') (jb a (M.app s'))) :
    Sub M (o.interp p s ns js) (o.interp p (M.app s) nb jb) := by
  cases o <;> simp only [Operation.interp] <;> sub_tac
  all_goals first
    | (refine sub_repeatString ?_ _ _ hn; intro s1 Ks Kb hK
       first
        | (refine sub_load' rfl rfl ?_; intro v; refine sub_store' rfl rfl ?_; intro s2; exact hK _)
        | (refine sub_store' rfl rfl ?_; intro s2; exact hK _))
    | (refine sub_load' rfl rfl ?_; intro v; refine sub_store' rfl rfl ?_; intro s2; exact hn _)
    | (refine sub_store' rfl rfl ?_; intro s2; exact hn _)
    | (rename_i w' _; cases w <;> sub_tac <;> split <;> sub_tac)

/-- Every admitted SSE operation's tree is simulated by its framed tree. -/
theorem sub_avxop [Labels] {M : Sim} {t : Program} {S K : Nat} {f : Profile.Frame}
    (o : AvxOperation .W128) (ho : Profile.sseOp t S K f o = true)
    (s : MachineData) (p : Std.Rco Int64) {ns nb : MachineData → Effects}
    (hn : ∀ s', Sub M (ns s') (nb (M.app s'))) :
    @AvxOperation.interp _ ⟨.W64⟩ _ o p s ns |> fun e =>
      Sub M e (@AvxOperation.interp _ ⟨.W64⟩ _ o p (M.app s) nb) := by
  cases o <;> simp only [Profile.sseOp, Bool.false_eq_true] at ho
  case movaps d src | movapd d src | movdqa d src =>
    cases d <;> simp [Profile.xdst] at ho
    simp only [AvxOperation.interp]
    exact @sub_avxRegOrMem M _ ⟨.W64⟩ _ src s p true _ _ fun _ _ =>
      @sub_setAvxLegacy M _ ⟨.W64⟩ _ _ _ _ _ _ true _ _ rfl hn
  case pcmpeqb d src =>
    cases d <;> simp [Profile.xdst] at ho
    letI : AddressSize := ⟨.W64⟩
    simp only [AvxOperation.interp]
    sub_tac
  case movdqu d src =>
    letI : AddressSize := ⟨.W64⟩
    exact sub_avxRegOrMem (M := M) src s p false
      (Ks := fun v s' => s'.setAvxLegacy d v p ns) (Kb := fun v s' => s'.setAvxLegacy d v p nb)
      fun v s' => sub_setAvxLegacy d v s' _ p false rfl hn
  case andps d src | andpd d src | andnps d src | andnpd d src | orps d src | orpd d src
    | xorps d src | xorpd d src =>
    cases d <;> cases src <;> simp [Profile.xdst] at ho
    exact hn _
  all_goals simp only [AvxOperation.interp, MachineData.movScalar, AvxRegOrMem.interpScalar,
    MachineData.sseScalar]
  all_goals first
    | (sub_tac; done)
    | (split <;> sub_tac; done)


theorem sub_tree_regular [Labels] {M : Sim} {aw : Width} {w : Width}
    (o : Operation w) (s : MachineData) (p : Std.Rco Int64) :
    Sub M (Profile.tree (.regular aw w o) s p) (Profile.tree (.regular aw w o) (M.app s) p) := by
  unfold Profile.tree Instr.interp
  exact .exec _ _ _ fun _ =>
    @sub_op _ ⟨aw⟩ M _ o s p _ _ _ _ (fun s' => .done ⟨s', _⟩) (fun a s' => .done ⟨s', a⟩)

theorem sub_tree [Labels] {M : Sim} {t : Program} {C : Profile.Caps} {S K : Nat} {W : Bool}
    {f : Profile.Frame} {i : Instr} (hi : Profile.instr t C S K W f i = true) (s : MachineData)
    (p : Std.Rco Int64) :
    Sub M (Profile.tree i s p) (Profile.tree i (M.app s) p) := by
  unfold Profile.tree Instr.interp
  refine .exec _ _ _ fun _ => ?_
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · exact @sub_op _ ⟨aw⟩ M _ o s p _ _ _ _ (fun s' => .done ⟨s', _⟩) (fun a s' => .done ⟨s', a⟩)
  · cases aw <;> cases w <;> simp only [Profile.instr, Profile.rspDelta] at hi <;> try cases hi
    exact sub_avxop o hi s p (fun s' => .done ⟨s', _⟩)


theorem Sub.all' {M : Sim} {e e' : Effects} (h : Sub M e e') (hA : ∀ a, M.ok a)
    {P Q : MachineState → Prop}
    (ha : e.All P) (hPQ : ∀ st, P st → Q ⟨M.app st.data, st.pc⟩) : e'.All Q := by
  induction h with
  | done st => exact hPQ _ ha
  | read _ _ _ _ ih | write _ _ _ _ ih => exact ih () (fun _ _ _ => hA _) ha
  | exec _ _ _ _ ih => exact ih () ha
  | undef _ _ _ ih => exact fun v => ih v (ha v)
  | _ => exact ha.elim

theorem Sub.ret_inv {M : Sim} (hA : ∀ a, M.ok a) {sp1 : Std.Rco Int64}
    {sp2 : Std.Rco Kraken.AddressBound} {st : MachineState}
    {e' : Effects}
    (h : Sub M (.require_exec_access sp1 fun _ => .require_read_access sp2 fun _ => .done st) e') :
    e' = .require_exec_access sp1 fun _ =>
      .require_read_access sp2 fun _ => .done ⟨M.app st.data, st.pc⟩ := by
  cases h with
  | exec _ _ k' hk =>
    have h1 := hk ()
    generalize hk1 : k' () = K at h1
    cases h1 with
    | read _ _ k2 hk2 =>
      have h2 := hk2 () fun _ _ _ => hA _
      generalize hk2' : k2 () = K2 at h2
      cases h2
      congr; funext u; cases u; rw [hk1]; congr; funext u; cases u; exact hk2'

open Profile in
/-- **Locality.** A `FirstReturnF` for the admitted program `p` from `st` gives one from `st` with
the memory `X` added: same read and write spans, the same frames, memory the framed memories, and
the framed outcomes. -/
theorem firstReturn_frame {p : Program} [L : WellFormedLayout p] {C : Caps} {S K : Nat}
    (X : Mem 64)
    {ok wok : Int64 → Std.Rco Kraken.AddressBound → Prop} {adv : Int64 → Int64 → Prop}
    {M : Mem 64 → Prop} {ra : Int64} {r : BitVec 64}
    {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8} {Q : MachineState → Prop}
    {st : MachineState}
    {Z : MachineState → Prop} {ext : List (Kraken.Label × Int64)}
    (hf : FirstReturnF ext p.toExecutable ok wok adv M ra t h (AtRet p C S K r) (AtStep p C S K r)
      Z Q st) :
    FirstReturnF ext p.toExecutable ok wok adv (fun m' => ∃ m, M m ∧ m' = X.union m) ra
      (frame X t) h
      (AtRet p C S K r) (AtStep p C S K r)
      (fun st' => ∃ st, Z st ∧ st' = ⟨frame X st.data, st.pc⟩)
      (fun st' => ∃ st, Q st ∧ st' = ⟨frame X st.data, st.pc⟩) ⟨frame X st.data, st.pc⟩ := by
  induction hf with
  | ret st span hat hne hrsp hM hstep hQ =>
    have hsub : Sub (under X) (Executable.stepWith ext p.toExecutable st .done)
        (Executable.stepWith ext p.toExecutable ⟨frame X st.data, st.pc⟩ .done) := by
      obtain ⟨j, i, hj, ⟨-, rfl⟩, hpc, -⟩ := hat
      obtain ⟨s, pc⟩ := st
      dsimp only at hpc ⊢
      subst hpc
      rw [stepWith_eq_tree ext hj, stepWith_eq_tree ext hj]
      letI : Labels := p.toExecutable.labelsWith ext
      exact sub_tree_regular _ _ _
    rw [hstep] at hsub
    exact .ret _ span hat hne hrsp ⟨_, hM, rfl⟩ (hsub.ret_inv fun _ => trivial) ⟨_, hQ, rfl⟩
  | step st mid hat hne hM hsafe hstep hadv _ ih =>
    have hsub : Sub (under X) (Executable.stepWith ext p.toExecutable st .done)
        (Executable.stepWith ext p.toExecutable ⟨frame X st.data, st.pc⟩ .done) := by
      obtain ⟨j, i, hj, ⟨hadm, -⟩, hpc, -⟩ := hat
      obtain ⟨s, pc⟩ := st
      dsimp only at hpc ⊢
      subst hpc
      rw [stepWith_eq_tree ext hj, stepWith_eq_tree ext hj]
      letI : Labels := p.toExecutable.labelsWith ext
      exact sub_tree (instr_of_instrOk hadm) _ _
    refine .step _ (fun m' => ∃ m, mid m ∧ m' = ⟨frame X m.data, m.pc⟩) hat hne ⟨_, hM, rfl⟩
      (hsub.safeA (fun _ => trivial) hstep hsafe)
      (hsub.all' (fun _ => trivial) hstep fun m hm => ⟨m, hm, rfl⟩) ?_ ?_
    · rintro m' ⟨m, hm, rfl⟩
      exact hadv m hm
    · rintro m' ⟨m, hm, rfl⟩
      exact ih m hm
  | stop st hz => exact .stop _ ⟨st, hz, rfl⟩

end AsmExtern.Frame

namespace AsmExtern

/-- **The first-return theorem in a larger memory**: `Certified.firstReturn` for an entry
state `t` (whose memory need hold only the call's footprint), transferred to `Frame.frame X t`,
the same registers with any memory `X` added. Before its first `ret` the routine reads only what
`readSpan` allows for the footprint memory `t.dmem` and writes only what `writeSpan` allows, in
the same frames, and its outcomes are the outcomes of the run from `t` with `X` added. -/
theorem Certified.firstReturn_frame {α : Sort u} [SysVFn α] {lit : Program}
    {entry : Kraken.Label} {f : α} {stack stackArgs : Nat}
    {caps : Profile.Caps} (c : Certified lit entry f stack stackArgs caps)
    [L : WellFormedLayout lit] (hal : ConstsAligned lit) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr lit ra) (sa : List UInt64) (hsa : sa.length = stackArgs)
    (t : MachineData)
    (ht : SysV.Call stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t) (X : Mem 64) :
    Profile.FirstReturnF [] lit.toExecutable
      (Profile.readSpan lit t.dmem t.regs.rsp.toBitVec stack stackArgs)
      (Profile.writeSpan lit t.regs.rsp.toBitVec stack) (Profile.Advance lit stack)
      (fun m' => ∃ m, Profile.Keep t.regs.rsp.toBitVec stack t.dmem m ∧ m' = X.union m)
      ra (Frame.frame X t) ht.1
      (Profile.AtRet lit caps stack stackArgs t.regs.rsp.toBitVec)
      (Profile.AtStep lit caps stack stackArgs t.regs.rsp.toBitVec) (fun _ => False)
      (fun st' => ∃ st : MachineState, (SysV.Ret stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t
          st.data ∧ SysVFn.Spec f (entryArgs t sa) st.data) ∧
        st' = ⟨Frame.frame X st.data, st.pc⟩)
      ⟨Frame.frame X t, L.start⟩ :=
  (Frame.firstReturn_frame X (c.firstReturn hal R ra hra sa hsa t ht)).mono (fun _ h => h)
    (fun _ h => h) (fun _ ⟨_, h, _⟩ => h) fun _ h => h

end AsmExtern
