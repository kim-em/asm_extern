/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.FirstReturn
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

The proof is a simulation (`Sub`) between the effect tree of one instruction in `s` and in
`frame X s`: every load that succeeds in the small memory reads the same bytes in the large one
(`loadInt_union`), every store commutes with adding `X` (`storeInt_union`), and a failure of the
small tree may correspond to anything, since the small run is known not to fail.
-/

universe u

public section
namespace AsmExtern.Frame

/-- The state `s` with the memory `X` added, below `s`'s own memory (where both have a byte,
`s`'s is kept). -/
@[expose] def frame (X : Mem 64) (s : MachineData) : MachineData := { s with dmem := X.union s.dmem }

/-- `Sub X e e'`: `e'` is `e` run on memory with `X` added: the same accesses, the framed
outcomes, and anything at all where `e` fails. -/
inductive Sub (X : Mem 64) : Effects → Effects → Prop
  | done (st : MachineState) : Sub X (.done st) (.done ⟨frame X st.data, st.pc⟩)
  | read (sp) (k k' : Unit → Effects) : (∀ u, Sub X (k u) (k' u)) →
      Sub X (.require_read_access sp k) (.require_read_access sp k')
  | write (sp) (k k' : Unit → Effects) : (∀ u, Sub X (k u) (k' u)) →
      Sub X (.require_write_access sp k) (.require_write_access sp k')
  | exec (sp) (k k' : Unit → Effects) : (∀ u, Sub X (k u) (k' u)) →
      Sub X (.require_exec_access sp k) (.require_exec_access sp k')
  | undef {α : Type} [Kraken.NondetSupportingType α] (k k' : α → Effects) :
      (∀ v, Sub X (k v) (k' v)) → Sub X (Kraken.Effects.undefined k) (Kraken.Effects.undefined k')
  | nmload (dm a b k) (e' : Effects) : Sub X (.nonmem_load dm a b k) e'
  | nmstore (dm a) {b} (v : BitVec b) (k) (e' : Effects) : Sub X (.nonmem_store dm a v k) e'
  | unimpl (m) (e' : Effects) : Sub X (.unimplemented m) e'
  | gp (a w) (e' : Effects) : Sub X (.gp_unaligned a w) e'
  | de (e' : Effects) : Sub X .divide_error e'
  | usp (sp) (e' : Effects) : Sub X (.unaligned_sp sp) e'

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

namespace Sub
variable {X : Mem 64}

theorem access_read {a : BitVec 64} {n : UInt64} {k k' : Unit → Effects}
    (h : ∀ u, Sub X (k u) (k' u)) :
    Sub X (Kraken.require_access .require_read_access a n k)
      (Kraken.require_access .require_read_access a n k') := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact .read _ _ _ h
  · exact .read _ _ _ fun _ => .read _ _ _ h

theorem access_write {a : BitVec 64} {n : UInt64} {k k' : Unit → Effects}
    (h : ∀ u, Sub X (k u) (k' u)) :
    Sub X (Kraken.require_access .require_write_access a n k)
      (Kraken.require_access .require_write_access a n k') := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact .write _ _ _ h
  · exact .write _ _ _ fun _ => .write _ _ _ h

theorem load {s : MachineData} {a : BitVec 64} {w : Width} {Ks Kb : w.type → MachineData → Effects}
    (h : ∀ v, Sub X (Ks v s) (Kb v (frame X s))) :
    Sub X (s.load a w Ks) ((frame X s).load a w Kb) := by
  unfold MachineData.load
  refine access_read fun _ => ?_
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .nmload _ _ _ _ _
  | some i =>
    have : Mem.loadInt (frame X s).dmem a w.bytes = some i := loadInt_union hl
    simp only [this]
    exact h _

theorem store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type}
    {Ks Kb : MachineData → Effects} (h : ∀ s', Sub X (Ks s') (Kb (frame X s'))) :
    Sub X (s.store a v Ks) ((frame X s).store a v Kb) := by
  unfold MachineData.store
  refine access_write fun _ => ?_
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .nmstore _ _ _ _ _
  | some i =>
    have : Mem.loadInt (frame X s).dmem a w.bytes = some i := loadInt_union hl
    simp only [this]
    have e : { frame X s with dmem := Mem.storeInt (frame X s).dmem a w.bytes v.toInt } =
        frame X { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt } := by
      simp only [frame, storeInt_union]
    rw [e]
    exact h _

theorem loadAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {c : Bool}
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v, Sub X (Ks v s) (Kb v (frame X s))) :
    Sub X (s.loadAvx a w Ks c) ((frame X s).loadAvx a w Kb c) := by
  unfold MachineData.loadAvx
  split
  · exact .gp _ _ _
  refine access_read fun _ => ?_
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .unimpl _ _
  | some i =>
    have : Mem.loadInt (frame X s).dmem a w.bytes = some i := loadInt_union hl
    simp only [this]
    exact h _

theorem storeAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {v : w.type} {c : Bool}
    {Ks Kb : MachineData → Effects} (h : ∀ s', Sub X (Ks s') (Kb (frame X s'))) :
    Sub X (s.storeAvx a v Ks c) ((frame X s).storeAvx a v Kb c) := by
  unfold MachineData.storeAvx
  split
  · exact .gp _ _ _
  refine access_write fun _ => ?_
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact .unimpl _ _
  | some i =>
    have : Mem.loadInt (frame X s).dmem a w.bytes = some i := loadInt_union hl
    simp only [this]
    have e : { frame X s with dmem := Mem.storeInt (frame X s).dmem a w.bytes v.toInt } =
        frame X { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt } := by
      simp only [frame, storeInt_union]
    rw [e]
    exact h _

/-- The framed tree succeeds where the tree does, with the framed outcomes. -/
theorem all {e e' : Effects} (h : Sub X e e') {Q : MachineState → Prop}
    (ha : e.All fun st => Q ⟨frame X st.data, st.pc⟩) : e'.All Q := by
  induction h with
  | done st => exact ha
  | read _ _ _ _ ih | write _ _ _ _ ih | exec _ _ _ _ ih => exact ih () ha
  | undef _ _ _ ih => exact fun v => ih v (ha v)
  | _ => exact ha.elim

/-- The framed tree makes the same accesses as the tree, where the tree succeeds. -/
theorem safeA {e e' : Effects} (h : Sub X e e') {Q : MachineState → Prop} (ha : e.All Q)
    {ok wok : Std.Rco Kraken.AddressBound → Prop} {P : MachineState → Prop}
    (hs : Profile.SafeA ok wok (fun st => P ⟨frame X st.data, st.pc⟩) e) :
    Profile.SafeA ok wok P e' := by
  induction h with
  | done st => exact hs
  | read _ _ _ _ ih => exact ⟨hs.1, ih () ha hs.2⟩
  | write _ _ _ _ ih => exact ⟨hs.1, ih () ha hs.2⟩
  | exec _ _ _ _ ih => exact ih () ha hs
  | undef _ _ _ ih => exact fun v => ih v (ha v) (hs v)
  | _ => exact ha.elim

theorem ite {c : Prop} [Decidable c] {a b a' b' : Effects} (ha : Sub X a a') (hb : Sub X b b') :
    Sub X (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

end Sub

/-! ### Operands -/

section
variable [Labels] {_ : AddressSize} {X : Mem 64}

theorem sub_regOrMem {w : Width} (o : RegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v s', Sub X (Ks v s') (Kb v (frame X s'))) :
    Sub X (o.interp s p Ks) (o.interp (frame X s) p Kb) := by
  cases o with
  | reg r => exact h _ _
  | mem a => exact Sub.load fun v => h v s

theorem sub_operand {w : Width} (o : Operand w) (s : MachineData) (p : Std.Rco Int64)
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v s', Sub X (Ks v s') (Kb v (frame X s'))) :
    Sub X (o.interp s p Ks) (o.interp (frame X s) p Kb) := by
  cases o with
  | regOrMem rm => exact sub_regOrMem rm s p h
  | imm v => exact h _ _

theorem sub_set {w : Width} (d : Dst w) (v : w.type) (s b : MachineData) (p : Std.Rco Int64)
    {Ks Kb : MachineData → Effects} (hb : b = frame X s)
    (h : ∀ s', Sub X (Ks s') (Kb (frame X s'))) :
    Sub X (s.set d v p Ks) (b.set d v p Kb) := by
  subst hb
  cases d with
  | reg r => exact h _
  | mem a => exact Sub.store h

end

variable {X : Mem 64}

theorem sub_load' {s b : MachineData} {a a' : BitVec 64} {w : Width}
    {Ks Kb : w.type → MachineData → Effects} (hb : b = frame X s) (ha : a = a')
    (h : ∀ v, Sub X (Ks v s) (Kb v (frame X s))) :
    Sub X (s.load a w Ks) (b.load a' w Kb) := by
  subst hb ha; exact Sub.load h

theorem sub_store' {s b : MachineData} {a a' : BitVec 64} {w : Width} {v : w.type}
    {Ks Kb : MachineData → Effects} (hb : b = frame X s) (ha : a = a')
    (h : ∀ s', Sub X (Ks s') (Kb (frame X s'))) :
    Sub X (s.store a v Ks) (b.store a' v Kb) := by
  subst hb ha; exact Sub.store h

theorem sub_relRegOrMem [Labels] [AddressSize] (o : RelRegOrMem) (s : MachineData)
    (p : Std.Rco Int64) {Ks Kb : BitVec 64 → MachineData → Effects}
    (h : ∀ v s', Sub X (Ks v s') (Kb v (frame X s'))) :
    Sub X (o.interp s p Ks) (o.interp (frame X s) p Kb) := by
  cases o with
  | rel c => exact h _ _
  | reg r => exact h _ _
  | mem a => exact Sub.load fun v => h v s

theorem sub_repeatString [Labels] [AddressSize]
    {ss sb : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s (Ks Kb : MachineData → Effects), (∀ s', Sub X (Ks s') (Kb (frame X s'))) →
      Sub X (ss s Ks) (sb (frame X s) Kb)) :
    ∀ (count : Nat) (s : MachineData) {ns nb : MachineData → Effects},
      (∀ s', Sub X (ns s') (nb (frame X s'))) →
      Sub X (MachineData.repeatString ss count s ns) (MachineData.repeatString sb count (frame X s) nb)
  | 0, s, _, _, hn => hn s
  | count + 1, s, _, _, hn =>
    hstep s _ _ fun s' => sub_repeatString hstep count (s'.stepString .rcx (-1)) hn

theorem sub_avxRegOrMem [Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (s : MachineData) (p : Std.Rco Int64) (c : Bool)
    {Ks Kb : w.type → MachineData → Effects} (h : ∀ v s', Sub X (Ks v s') (Kb v (frame X s'))) :
    Sub X (o.interp s p Ks c) (o.interp (frame X s) p Kb c) := by
  cases o with
  | avx r => exact h _ _
  | mem a => exact Sub.loadAvx fun v => h v s

theorem sub_setAvx [Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w) (v : w.type)
    (s b : MachineData) (p : Std.Rco Int64) (c : Bool)
    {Ks Kb : MachineData → Effects} (hb : b = frame X s)
    (h : ∀ s', Sub X (Ks s') (Kb (frame X s'))) :
    Sub X (s.setAvx d v p Ks c) (b.setAvx d v p Kb c) := by
  subst hb
  cases d with
  | avx r => exact h _
  | mem a => exact Sub.storeAvx h

theorem sub_setAvxLegacy [Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w) (v : w.type)
    (s b : MachineData) (p : Std.Rco Int64) (c : Bool)
    {Ks Kb : MachineData → Effects} (hb : b = frame X s)
    (h : ∀ s', Sub X (Ks s') (Kb (frame X s'))) :
    Sub X (s.setAvxLegacy d v p Ks c) (b.setAvxLegacy d v p Kb c) := by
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
theorem sub_op [Labels] [AddressSize] {X : Mem 64} {w : Width} (o : Operation w) (s : MachineData)
    (p : Std.Rco Int64) {ns nb : MachineData → Effects} {js jb : Int64 → MachineData → Effects}
    (hn : ∀ s', Sub X (ns s') (nb (frame X s'))) (hj : ∀ a s', Sub X (js a s') (jb a (frame X s'))) :
    Sub X (o.interp p s ns js) (o.interp p (frame X s) nb jb) := by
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
theorem sub_avxop [Labels] {X : Mem 64} {t : Program} {S K : Nat} {f : Profile.Frame}
    (o : AvxOperation .W128) (ho : Profile.sseOp t S K f o = true)
    (s : MachineData) (p : Std.Rco Int64) {ns nb : MachineData → Effects}
    (hn : ∀ s', Sub X (ns s') (nb (frame X s'))) :
    @AvxOperation.interp _ ⟨.W64⟩ _ o p s ns |> fun e =>
      Sub X e (@AvxOperation.interp _ ⟨.W64⟩ _ o p (frame X s) nb) := by
  cases o <;> simp only [Profile.sseOp, Bool.false_eq_true] at ho
  case movaps d src | movapd d src | movdqa d src =>
    cases d <;> simp [Profile.xdst] at ho
    simp only [AvxOperation.interp]
    exact @sub_avxRegOrMem X _ ⟨.W64⟩ _ src s p true _ _ fun _ _ =>
      @sub_setAvxLegacy X _ ⟨.W64⟩ _ _ _ _ _ _ true _ _ rfl hn
  case pcmpeqb d src =>
    cases d <;> simp [Profile.xdst] at ho
    letI : AddressSize := ⟨.W64⟩
    simp only [AvxOperation.interp]
    sub_tac
  case movdqu d src =>
    letI : AddressSize := ⟨.W64⟩
    exact sub_avxRegOrMem (X := X) src s p false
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


theorem sub_tree_regular [Labels] {X : Mem 64} {aw : Width} {w : Width}
    (o : Operation w) (s : MachineData) (p : Std.Rco Int64) :
    Sub X (Profile.tree (.regular aw w o) s p) (Profile.tree (.regular aw w o) (frame X s) p) := by
  unfold Profile.tree Instr.interp
  exact .exec _ _ _ fun _ =>
    @sub_op _ ⟨aw⟩ X _ o s p _ _ _ _ (fun s' => .done ⟨s', _⟩) (fun a s' => .done ⟨s', a⟩)

theorem sub_tree [Labels] {X : Mem 64} {t : Program} {S K : Nat} {W : Bool} {f : Profile.Frame}
    {i : Instr} (hi : Profile.instr t S K W f i = true) (s : MachineData) (p : Std.Rco Int64) :
    Sub X (Profile.tree i s p) (Profile.tree i (frame X s) p) := by
  unfold Profile.tree Instr.interp
  refine .exec _ _ _ fun _ => ?_
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · exact @sub_op _ ⟨aw⟩ X _ o s p _ _ _ _ (fun s' => .done ⟨s', _⟩) (fun a s' => .done ⟨s', a⟩)
  · cases aw <;> cases w <;> simp only [Profile.instr, Profile.rspDelta] at hi <;> try cases hi
    exact sub_avxop o hi s p (fun s' => .done ⟨s', _⟩)


theorem Sub.all' {X : Mem 64} {e e' : Effects} (h : Sub X e e') {P Q : MachineState → Prop}
    (ha : e.All P) (hPQ : ∀ st, P st → Q ⟨frame X st.data, st.pc⟩) : e'.All Q := by
  induction h with
  | done st => exact hPQ _ ha
  | read _ _ _ _ ih | write _ _ _ _ ih | exec _ _ _ _ ih => exact ih () ha
  | undef _ _ _ ih => exact fun v => ih v (ha v)
  | _ => exact ha.elim

theorem Sub.ret_inv {X : Mem 64} {sp1 : Std.Rco Int64} {sp2 : Std.Rco Kraken.AddressBound} {st : MachineState}
    {e' : Effects}
    (h : Sub X (.require_exec_access sp1 fun _ => .require_read_access sp2 fun _ => .done st) e') :
    e' = .require_exec_access sp1 fun _ =>
      .require_read_access sp2 fun _ => .done ⟨frame X st.data, st.pc⟩ := by
  cases h with
  | exec _ _ k' hk =>
    have h1 := hk ()
    generalize hk1 : k' () = K at h1
    cases h1 with
    | read _ _ k2 hk2 =>
      have h2 := hk2 ()
      generalize hk2' : k2 () = K2 at h2
      cases h2
      congr; funext u; cases u; rw [hk1]; congr; funext u; cases u; exact hk2'

open Profile in
/-- **Locality.** A `FirstReturnF` for the admitted program `p` from `st` gives one from `st` with
the memory `X` added: same read and write spans, the same frames, memory the framed memories, and
the framed outcomes. -/
theorem firstReturn_frame {p : Program} [L : WellFormedLayout p] {S K : Nat} (X : Mem 64)
    {ok wok : Int64 → Std.Rco Kraken.AddressBound → Prop} {adv : Int64 → Int64 → Prop}
    {M : Mem 64 → Prop} {ra : Int64} {r : BitVec 64}
    {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8} {Q : MachineState → Prop}
    {st : MachineState}
    (hf : FirstReturnF p.toExecutable ok wok adv M ra t h (AtRet p S K r) (AtStep p S K r) Q st) :
    FirstReturnF p.toExecutable ok wok adv (fun m' => ∃ m, M m ∧ m' = X.union m) ra (frame X t) h
      (AtRet p S K r) (AtStep p S K r)
      (fun st' => ∃ st, Q st ∧ st' = ⟨frame X st.data, st.pc⟩) ⟨frame X st.data, st.pc⟩ := by
  induction hf with
  | ret st span hat hne hrsp hM hstep hQ =>
    have hsub : Sub X (Executable.step p.toExecutable st .done)
        (Executable.step p.toExecutable ⟨frame X st.data, st.pc⟩ .done) := by
      obtain ⟨j, i, hj, ⟨-, rfl⟩, hpc, -⟩ := hat
      obtain ⟨s, pc⟩ := st
      dsimp only at hpc ⊢
      subst hpc
      rw [step_eq_tree hj, step_eq_tree hj]
      letI : Labels := p.toExecutable.labels
      exact sub_tree_regular _ _ _
    rw [hstep] at hsub
    exact .ret _ span hat hne hrsp ⟨_, hM, rfl⟩ hsub.ret_inv ⟨_, hQ, rfl⟩
  | step st mid hat hne hM hsafe hstep hadv _ ih =>
    have hsub : Sub X (Executable.step p.toExecutable st .done)
        (Executable.step p.toExecutable ⟨frame X st.data, st.pc⟩ .done) := by
      obtain ⟨j, i, hj, ⟨hadm, -⟩, hpc, -⟩ := hat
      obtain ⟨s, pc⟩ := st
      dsimp only at hpc ⊢
      subst hpc
      rw [step_eq_tree hj, step_eq_tree hj]
      letI : Labels := p.toExecutable.labels
      exact sub_tree (instr_of_instrOk hadm) _ _
    refine .step _ (fun m' => ∃ m, mid m ∧ m' = ⟨frame X m.data, m.pc⟩) hat hne ⟨_, hM, rfl⟩
      (hsub.safeA hstep hsafe) (hsub.all' hstep fun m hm => ⟨m, hm, rfl⟩) ?_ ?_
    · rintro m' ⟨m, hm, rfl⟩
      exact hadv m hm
    · rintro m' ⟨m, hm, rfl⟩
      exact ih m hm

end AsmExtern.Frame

namespace AsmExtern

/-- **The first-return theorem in a larger memory**: `Certified.firstReturn` for an entry
state `t` (whose memory need hold only the call's footprint), transferred to `Frame.frame X t`,
the same registers with any memory `X` added. Before its first `ret` the routine reads only what
`readSpan` allows for the footprint memory `t.dmem` and writes only what `writeSpan` allows, in
the same frames, and its outcomes are the outcomes of the run from `t` with `X` added. -/
theorem Certified.firstReturn_frame {α : Sort u} [SysVFn α] {lit : Program}
    {entry : Kraken.Label} {f : α} {stack stackArgs : Nat}
    (c : Certified lit entry f stack stackArgs)
    [L : WellFormedLayout lit] (hal : ConstsAligned lit) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr lit ra) (sa : List UInt64) (hsa : sa.length = stackArgs)
    (t : MachineData)
    (ht : SysV.Call stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t) (X : Mem 64) :
    Profile.FirstReturnF lit.toExecutable
      (Profile.readSpan lit t.dmem t.regs.rsp.toBitVec stack stackArgs)
      (Profile.writeSpan lit t.regs.rsp.toBitVec stack) (Profile.Advance lit stack)
      (fun m' => ∃ m, Profile.Keep t.regs.rsp.toBitVec stack t.dmem m ∧ m' = X.union m)
      ra (Frame.frame X t) ht.1
      (Profile.AtRet lit stack stackArgs t.regs.rsp.toBitVec)
      (Profile.AtStep lit stack stackArgs t.regs.rsp.toBitVec)
      (fun st' => ∃ st : MachineState, (SysV.Ret stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t
          st.data ∧ SysVFn.Spec f (entryArgs t sa) st.data) ∧
        st' = ⟨Frame.frame X st.data, st.pc⟩)
      ⟨Frame.frame X t, L.start⟩ :=
  Frame.firstReturn_frame X (c.firstReturn hal R ra hra sa hsa t ht)

end AsmExtern
