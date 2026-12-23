/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.InPlace.FirstExit
public import AsmExtern.Access.Frame
import all Kraken.X64.Semantics
import all Kraken.Mem

/-!
# Locality of in-place routines

`CertifiedInPlace.firstExit` is stated for an entry memory that holds the call's footprint and
nothing else (with the frame `R := Eq O`, `PreInPlace.mem`). The process memory also holds the
rest of every object and everything else, and other threads may write any of it, the count of a
shared object included, while the routine runs. This file shows that the run in the process
memory is the image of the run in the footprint memory, as `Certified.firstReturn_frame` does for
`Certified`. `CertifiedInPlace.firstExit_frame` transfers the guard's step from `t` to
`Frame.frame X t` (`t` with the memory `X` added underneath), and the run after it to a
`FirstExitR`: between any two steps after the guard, other threads may write any byte that the
body's spans do not allow (`Foreign`), which includes the count cell (`FirstExit.rely`). The
transferred steps are checked against the same spans, which are stated over the entry memory
`t.dmem`: the run never reads the count after the guard, and writes only the reservation and the
owned data; for `R := Eq O` it reads only bytes of the footprint. Its exits are the exits of the
run from `t`, with `X` added and foreign bytes as other threads left them.

The proof extends the simulation `Frame.Sub` from one admitted instruction to the step with
external labels (`sub_stepWith`): the step's directives are directives of the program, and each of
its instructions is regular or an admitted SSE instruction (`SubOK`), which `admitsInPlace` gives
(`subOK_of_admitsInPlace`). `Frame.Sub` is stated for any change of memory `Frame.Sim` that
commutes with loads and stores of bytes in a set `ok`; adding `X` underneath (`Frame.under`)
commutes with all of them, and writing bytes `B` over the memory (`Frame.over`) with those outside
`B`. A Kraken access requests exactly the bytes it loads or stores (`Frame.Sub.access_read`), so a
checked tree whose spans avoid `B` is simulated (`Sub.checked`).
-/

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open AsmExtern.Frame

universe u

@[expose] public section

namespace AsmExtern

/-- An instruction whose tree `Frame.Sub` simulates: a general-purpose instruction, or an SSE
instruction that the profile admits in some frame. -/
def SubOK (i : Instr) : Prop :=
  (∃ aw w o, i = .regular aw w o) ∨
    ∃ (t : Program) (S K : Nat) (f : Profile.Frame) (o : AvxOperation .W128),
      i = .avx .W64 .W128 o ∧ Profile.sseOp t S K f o = true

section
variable {M : Sim}

/-- A checked tree's simulated tree is checked against the same spans, with the changed outcomes,
if every address the spans allow is in `M.ok`. -/
theorem Frame.Sub.checked {rd wr : BitVec 64 → Prop} (hA : ∀ a, rd a ∨ wr a → M.ok a)
    {e e' : Effects} (h : Sub M e e') {P : MachineState → Prop} (hc : Checked rd wr P e) :
    Checked rd wr (fun st' => ∃ st, P st ∧ st' = ⟨M.app st.data, st.pc⟩) e' := by
  induction h with
  | done st => exact ⟨st, hc, rfl⟩
  | read _ _ _ _ ih => exact ⟨hc.1, ih () (fun a h1 h2 => hA _ (hc.1 a h1 h2)) hc.2⟩
  | write _ _ _ _ ih => exact ⟨hc.1, ih () (fun a h1 h2 => hA _ (.inr (hc.1 a h1 h2))) hc.2⟩
  | exec _ _ _ _ ih => exact ih () hc
  | undef _ _ _ ih => exact fun v => ih v (hc v)
  | _ => exact hc.elim

/-- The instruction's tree, for any continuations that `Sub` relates. -/
theorem sub_instr [Labels] {i : Instr} (hi : SubOK i) (s : MachineData) (p : Std.Rco Int64)
    {ns nb : MachineData → Effects} {js jb : Int64 → MachineData → Effects}
    (hn : ∀ s', Sub M (ns s') (nb (M.app s'))) (hj : ∀ a s', Sub M (js a s') (jb a (M.app s'))) :
    Sub M (i.interp s p ns js) (i.interp (M.app s) p nb jb) := by
  unfold Instr.interp
  refine .exec _ _ _ fun _ => ?_
  rcases hi with ⟨aw, w, o, rfl⟩ | ⟨t, S, K, f, o, rfl, ho⟩
  · exact @sub_op _ ⟨aw⟩ M _ o s p _ _ _ _ hn hj
  · exact sub_avxop o ho s p hn

/-- The directives `ds`, whose instructions are `SubOK`, run from `s` and from `M.app s`. -/
theorem sub_directives [Labels] (ds : List (Kraken.Sized Directive))
    (hds : ∀ c ∈ ds, ∀ i, c.directive = .instr i → SubOK i) (s : MachineData) (pc : Int64)
    {ret ret' : Int64 → MachineData → Effects}
    (hret : ∀ a s', Sub M (ret a s') (ret' a (M.app s'))) :
    Sub M (Directives.interp ds s pc ret) (Directives.interp ds (M.app s) pc ret') := by
  induction ds generalizing s pc with
  | nil => exact hret pc s
  | cons c ds ih =>
    obtain ⟨d, sz⟩ := c
    have hn : ∀ s', Sub M (Directives.interp ds s' (pc + .ofNat sz) ret)
        (Directives.interp ds (M.app s') (pc + .ofNat sz) ret') := fun s' =>
      ih (fun c hc => hds c (List.mem_cons_of_mem _ hc)) s' _
    simp only [Directives.interp]
    cases d with
    | label => exact hn s
    | instr i => exact sub_instr (hds _ List.mem_cons_self i rfl) s _ hn hret
    | byteArray bs =>
      simp only [Directive.interp]
      exact Sub.ite (hn s) (.unimpl _ _)
    | word n e =>
      cases n with
      | zero => exact hn s
      | succ n => exact .unimpl _ _

/-- **The step in a larger memory.** In a program whose instructions are `SubOK`, the step with
external labels from `M.app s` is the framed step from `s`. -/
theorem sub_stepWith {p : Program} [WellFormedLayout p]
    (hp : ∀ d ∈ p, ∀ i, d = .instr i → SubOK i) (ext : List (Kraken.Label × Int64))
    (st : MachineState) :
    Sub M (Executable.stepWith ext p.toExecutable st .done)
      (Executable.stepWith ext p.toExecutable ⟨M.app st.data, st.pc⟩ .done) := by
  unfold Executable.stepWith
  letI := p.toExecutable.labelsWith ext
  refine sub_directives _ (fun c hc i hi => ?_) st.data st.pc fun a s' => .done ⟨s', a⟩
  obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact hp _ (List.getElem_mem _) i hi

end

/-! ### The instructions of an admitted in-place routine -/

/-- A directive of the program that is not `isTail` is in `code`. -/
theorem mem_code_of_not_isTail {p : Program} {d : Directive} (hd : d ∈ p)
    (ht : Profile.isTail d = false) : d ∈ Profile.code p := by
  have hp : p = Profile.code p ++ Profile.tail p := by
    simp only [Profile.code, Profile.tail, ← List.reverse_append, List.takeWhile_append_dropWhile,
      List.reverse_reverse]
  rw [hp, List.mem_append] at hd
  rcases hd with hd | hd
  · exact hd
  · simp only [Profile.tail, List.mem_reverse] at hd
    have := List.all_eq_true.mp List.all_takeWhile _ hd
    rw [ht] at this
    contradiction

/-- Every instruction of a routine that `admitsInPlace` accepts is `SubOK`: the general-purpose
ones by `sub_op`, and each SSE one is in the code of the program with the fallback retargeted,
which `admits` checks in its frame. -/
theorem subOK_of_admitsInPlace {p : Program} {entry fb : Kraken.Label} {owned : Reg64}
    {C : Profile.Caps} {S K : Nat} (h : Profile.admitsInPlace p entry fb owned C S K = true) :
    ∀ d ∈ p, ∀ i, d = .instr i → SubOK i := by
  rintro d hd i rfl
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · exact .inl ⟨aw, w, o, rfl⟩
  simp only [Profile.admitsInPlace, Profile.admitsFallback, Bool.and_eq_true] at h
  have hs := Profile.shape_of_admits h.2.2
  have hmem : (Kraken.Directive.instr (.avx aw w o) : Directive) ∈ p.map (Profile.retarget fb entry) :=
    List.mem_map.mpr ⟨_, hd, by simp [Profile.retarget]⟩
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (mem_code_of_not_isTail hmem rfl)
  have hok := Profile.instr_of_instrOk
    (Profile.instrOk_frameIn hs.code_ok (j := j) (by rw [List.getElem?_eq_getElem hj, hget]))
  cases aw <;> cases w <;> simp only [Profile.instr, Profile.rspDelta] at hok <;> try cases hok
  exact .inr ⟨_, _, _, _, o, rfl, hok⟩

/-! ### Writes to the count by other threads -/

theorem getElem?_union_of_not_mem {m B : Mem 64} {k : BitVec 64} (h : k ∉ B) :
    (m.union B)[k]? = m[k]? := by
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none h]
  rfl

theorem loadInt_union_of_not_mem {m B : Mem 64} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, a + .ofNat 64 j ∉ B) : Mem.loadInt (m.union B) a n = Mem.loadInt m a n := by
  unfold Mem.loadInt Mem.loadBytes
  have e : (List.range n).map (fun i => (m.union B).get? (a + .ofNat 64 i)) =
      (List.range n).map (fun i => m.get? (a + .ofNat 64 i)) :=
    List.map_congr_left fun j hj => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
        getElem?_union_of_not_mem (h j (List.mem_range.mp hj))]
  rw [e]

theorem storeInt_union_of_not_mem {m B : Mem 64} {a : BitVec 64} {n : Nat} {v : Int}
    (h : ∀ j < n, a + .ofNat 64 j ∉ B) :
    (Mem.storeInt m a n v).union B = Mem.storeInt (m.union B) a n v := by
  unfold Mem.storeInt Mem.storeBytes
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  by_cases hk : k ∈ (Int.toBytes n v).At a
  · obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).1 hk
    rw [Int.toBytes_length] at hj
    rw [Std.ExtHashMap.getElem?_eq_none (h j hj)]
    cases ((Int.toBytes n v).At a)[a + .ofNat 64 j]? <;> rfl
  · rw [Std.ExtHashMap.getElem?_eq_none hk]
    rfl

/-- Writing the bytes of `B` over the state's own (where both have a byte, `B`'s is kept), for
requests that avoid `B`: what another thread's writes to the bytes of `B` do. -/
def Frame.over (B : Mem 64) : Sim where
  mem m := m.union B
  ok a := a ∉ B
  load h hl := by rwa [loadInt_union_of_not_mem h]
  store _ _ _ _ h := storeInt_union_of_not_mem h

theorem Frame.over_empty (s : MachineData) : (Frame.over ∅).app s = s := by
  obtain ⟨regs, dmem, rest⟩ := s
  simp only [Sim.app, Frame.over]
  congr 1
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [getElem?_union_of_not_mem Std.ExtHashMap.not_mem_empty]

/-- Two writes over the state are one, of their union. -/
theorem Frame.over_over (B B' : Mem 64) (s : MachineData) :
    (Frame.over B').app ((Frame.over B).app s) = (Frame.over (B.union B')).app s := by
  simp only [Sim.app, Frame.over]
  congr 1
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Option.or_assoc]

/-- A key of `B.union B'` is a key of `B` or of `B'`. -/
theorem mem_union_of {B B' : Mem 64} {C : BitVec 64 → Prop} (hB : ∀ a ∈ B, C a)
    (hB' : ∀ a ∈ B', C a) : ∀ a ∈ B.union B', C a := by
  intro a ha
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  exact ha.elim (hB a) (hB' a)

/-! ### The first exit in a larger memory -/

theorem FirstExit.mono {e : Executable} {ext : List (Kraken.Label × Int64)}
    {sp : MachineData → Spans} {ra fb : Int64} {Ret Exit Ret' Exit' : MachineData → Prop}
    (hR : ∀ s, Ret s → Ret' s) (hE : ∀ s, Exit s → Exit' s) {st : MachineState}
    (h : FirstExit e ext sp ra fb Ret Exit st) : FirstExit e ext sp ra fb Ret' Exit' st := by
  induction h with
  | exit st h => exact .exit _ (h.imp (And.imp_right (hR _)) (And.imp_right (hE _)))
  | step st mid hra hfb hstep _ ih => exact .step _ mid hra hfb hstep ih

/-- **Locality of the run to the first exit.** A `FirstExit` of a program whose instructions are
`SubOK`, from `st`, gives one from `st` with its memory changed by `M`, if the spans allow only
addresses in `M.ok` and do not depend on the memory: steps checked against the same spans, and
the changed exits. -/
theorem FirstExit.sim {p : Program} [WellFormedLayout p]
    (hp : ∀ d ∈ p, ∀ i, d = .instr i → SubOK i) (M : Sim) {ext : List (Kraken.Label × Int64)}
    {sp : MachineData → Spans} (hA : ∀ s a, (sp s).1 a ∨ (sp s).2 a → M.ok a)
    (hsp : ∀ s m, sp { s with dmem := m } = sp s) {ra fb : Int64}
    {Ret Exit : MachineData → Prop} {st : MachineState}
    (h : FirstExit p.toExecutable ext sp ra fb Ret Exit st) :
    FirstExit p.toExecutable ext sp ra fb (fun s' => ∃ s, Ret s ∧ s' = M.app s)
      (fun s' => ∃ s, Exit s ∧ s' = M.app s) ⟨M.app st.data, st.pc⟩ := by
  induction h with
  | exit st h =>
    refine .exit _ ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, _, h2, rfl⟩
    · exact .inr ⟨h1, _, h2, rfl⟩
  | step st mid hra hfb hstep _ ih =>
    refine .step _ (fun st' => ∃ m, mid m ∧ st' = ⟨M.app m.data, m.pc⟩) hra hfb ?_ ?_
    · unfold step1CSWith
      rw [show (⟨M.app st.data, st.pc⟩ : MachineState).data =
        { st.data with dmem := M.mem st.data.dmem } from rfl, hsp]
      exact (sub_stepWith hp ext st).checked (hA st.data) hstep
    rintro _ ⟨m, hm, rfl⟩
    exact ih m hm

/-- The run from a state to its first exit while other threads write the addresses `C`: as
`FirstExit`, with every state the step leads to followed by every write of bytes `B` at
addresses of `C` (`Frame.over B`, which keeps `B`'s byte where both have one, with `B` empty for
no write). So between any two steps, any bytes of `C` may change. -/
inductive FirstExitR (e : Executable) (ext : List (Kraken.Label × Int64))
    (C : BitVec 64 → Prop) (sp : MachineData → Spans) (ra fb : Int64)
    (Ret Exit : MachineData → Prop) : MachineState → Prop
  | exit (st : MachineState) :
      (st.pc = ra ∧ Ret st.data) ∨ (st.pc = fb ∧ Exit st.data) →
      FirstExitR e ext C sp ra fb Ret Exit st
  | step (st : MachineState) (mid : MachineState → Prop) : st.pc ≠ ra → st.pc ≠ fb →
      step1CSWith ext sp e st mid →
      (∀ m, mid m → ∀ B : Mem 64, (∀ a ∈ B, C a) →
        FirstExitR e ext C sp ra fb Ret Exit ⟨(Frame.over B).app m.data, m.pc⟩) →
      FirstExitR e ext C sp ra fb Ret Exit st

theorem FirstExitR.mono {e : Executable} {ext : List (Kraken.Label × Int64)}
    {C : BitVec 64 → Prop} {sp : MachineData → Spans} {ra fb : Int64}
    {Ret Exit Ret' Exit' : MachineData → Prop}
    (hR : ∀ s, Ret s → Ret' s) (hE : ∀ s, Exit s → Exit' s) {st : MachineState}
    (h : FirstExitR e ext C sp ra fb Ret Exit st) :
    FirstExitR e ext C sp ra fb Ret' Exit' st := by
  induction h with
  | exit st h => exact .exit _ (h.imp (And.imp_right (hR _)) (And.imp_right (hE _)))
  | step st mid hra hfb hstep _ ih => exact .step _ mid hra hfb hstep ih

/-- **The run under writes by other threads.** If the spans allow no address of `C`, a
`FirstExit` from `st` gives a `FirstExitR` from `st` with any bytes `B` at addresses of `C`
written over it: the run tolerates writes to `C` between any two steps, and its exits are the
exits of the run from `st` with some bytes of `C` written over them. Successive writes compose
into one (`Frame.over_over`, `mem_union_of`). -/
theorem FirstExit.rely {p : Program} [WellFormedLayout p]
    (hp : ∀ d ∈ p, ∀ i, d = .instr i → SubOK i) {C : BitVec 64 → Prop}
    {ext : List (Kraken.Label × Int64)} {sp : MachineData → Spans}
    (hC : ∀ s a, (sp s).1 a ∨ (sp s).2 a → ¬ C a) (hsp : ∀ s m, sp { s with dmem := m } = sp s)
    {ra fb : Int64} {Ret Exit : MachineData → Prop}
    {st : MachineState} (h : FirstExit p.toExecutable ext sp ra fb Ret Exit st)
    (B : Mem 64) (hB : ∀ a ∈ B, C a) :
    FirstExitR p.toExecutable ext C sp ra fb
      (fun s' => ∃ s B, (∀ a ∈ B, C a) ∧ Ret s ∧ s' = (Frame.over B).app s)
      (fun s' => ∃ s B, (∀ a ∈ B, C a) ∧ Exit s ∧ s' = (Frame.over B).app s)
      ⟨(Frame.over B).app st.data, st.pc⟩ := by
  induction h generalizing B with
  | exit st h =>
    refine .exit _ ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, _, B, hB, h2, rfl⟩
    · exact .inr ⟨h1, _, B, hB, h2, rfl⟩
  | step st mid hra hfb hstep _ ih =>
    refine .step _ (fun m' => ∃ m B', (∀ a ∈ B', C a) ∧ mid m ∧
        m' = ⟨(Frame.over B').app m.data, m.pc⟩) hra hfb ?_ ?_
    · unfold step1CSWith
      rw [show (⟨(Frame.over B).app st.data, st.pc⟩ : MachineState).data =
        { st.data with dmem := (Frame.over B).mem st.data.dmem } from rfl, hsp]
      refine Checked.mono (fun _ h => h) (fun _ h => h) ?_
        ((sub_stepWith (M := Frame.over B) hp ext st).checked
          (fun a h hm => hC st.data a h (hB a hm)) hstep)
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨m, B, hB, hm, rfl⟩
    · rintro _ ⟨m, B', hB', hm, rfl⟩ B'' hB''
      have := ih m hm (B'.union B'') (mem_union_of hB' hB'')
      rwa [← Frame.over_over] at this

/-- No step after the guard issues a read or write request covering a byte of the count: the
count cell is outside every address that `bodySpans` allows. With `Frame.Sub.access_read`, which
shows that a Kraken access requests exactly the bytes it loads or stores, this is what lets other
threads write the count between the steps. -/
theorem bodySpans_allowed_not_rc (d : Nat) (t : MachineData) (g : Int32 × ByteArray)
    (a : BitVec 64) (h : (bodySpans d t g).1 a ∨ (bodySpans d t g).2 a) :
    ¬ RcSpan t.regs.rdi.toBitVec a :=
  fun hr => h.elim (bodySpans_not_rc d t g hr).1 (bodySpans_not_rc d t g hr).2

/-- The addresses other threads may write while an in-place routine runs after its guard: every
address that the body's spans allow neither to read nor to write. It holds the count cell
(`bodySpans_allowed_not_rc`), and every byte outside the call's footprint. -/
def Foreign (d : Nat) (t : MachineData) (g : Int32 × ByteArray) (a : BitVec 64) : Prop :=
  ¬ ((bodySpans d t g).1 a ∨ (bodySpans d t g).2 a)

theorem rc_foreign (d : Nat) (t : MachineData) (g : Int32 × ByteArray) {a : BitVec 64}
    (h : RcSpan t.regs.rdi.toBitVec a) : Foreign d t g a :=
  fun hb => bodySpans_allowed_not_rc d t g a hb h

/-- **The first-exit theorem in the process memory**: `ImplementsInPlace.firstExit` for an entry
state `t`, transferred to `Frame.frame X t` (the same registers with any memory `X` added
underneath), with other threads writing any `Foreign` byte between any two steps after the guard.
The guard's step from `frame X t` is checked against `guardSpans` of `t`. After it, for every
state the guard leads to and any foreign bytes `B` written over it, the run is a `FirstExitR`:
every step is checked against `stepSpans` of `t` and the state at its start (`bodySpans`, with
the reservation only at or above the red zone of the current `rsp`), and after every step any
foreign bytes may be written again. Its exits are the exits of the run from `t`, with `X` added
and foreign bytes as other threads left them.

So the routine reads no byte that `bodySpans` does not allow, in particular not the count after
the guard, writes only the reservation and the owned data, and is unaffected by every write of
other threads to foreign bytes, the count of a shared object among them. Its exit memory is that
of `RetInPlace` or `Intact` except at foreign bytes. The spans are stated over the entry memory
`t.dmem`; that they hold only the call's footprint, so that the routine reads nothing outside it,
needs `t.dmem` to be the footprint, which is the instance `R := Eq O` (`PreInPlace.mem`). -/
theorem ImplementsInPlace.firstExit_frame {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    {C : Profile.Caps} (hi : ImplementsInPlace lit entry fbSym C f stack stackArgs)
    (hadm : Profile.admitsInPlace lit entry fbSym .rdi C stack stackArgs = true)
    [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (fa : Int64) (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) (hfa : GateByte C stack fa t) (X : Mem 64) :
    step1CWith (inPlaceExt fbSym fb C fa) (guardSpans stack t g).1 (guardSpans stack t g).2
      lit.toExecutable ⟨Frame.frame X t, L.start⟩
      (fun st' => ∀ B : Mem 64, (∀ a ∈ B, Foreign stack t g a) →
        FirstExitR lit.toExecutable (inPlaceExt fbSym fb C fa) (Foreign stack t g)
          (stepSpans stack t g) ra fb
          (fun s' => ∃ s B, (∀ a ∈ B, Foreign stack t g a) ∧
            RetInPlace stack lit R f sa ra t g s ∧ s' = (Frame.over B).app (Frame.frame X s))
          (fun s' => ∃ s B, (∀ a ∈ B, Foreign stack t g a) ∧
            Intact stack (InPlaceFrame lit R β sa t g) ra t s ∧
            s' = (Frame.over B).app (Frame.frame X s))
          ⟨(Frame.over B).app st'.data, st'.pc⟩) := by
  have hp := subOK_of_admitsInPlace hadm
  have h := hi.firstExit hadm hal fb hfb fa R ra hra sa hsa t g ht hfa
  have h' := (sub_stepWith (M := under X) hp (inPlaceExt fbSym fb C fa) ⟨t, L.start⟩).checked
    (fun _ _ => trivial) h
  refine Checked.mono (fun _ h => h) (fun _ h => h) ?_ h'
  rintro _ ⟨m, hm, rfl⟩ B hB
  have hs := hm.sim hp (under X) (fun _ _ _ => trivial) (stepSpans_dmem stack t g)
  refine FirstExitR.mono ?_ ?_ (hs.rely hp (C := Foreign stack t g) (sp := stepSpans stack t g)
    (fun _ _ h hc => hc (stepSpans_body h)) (stepSpans_dmem stack t g) B hB)
  · rintro _ ⟨_, B, hB, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, B, hB, hs, rfl⟩
  · rintro _ ⟨_, B, hB, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, B, hB, hs, rfl⟩

/-- The first-exit theorem in the process memory, for a certified in-place routine. -/
theorem CertifiedInPlace.firstExit_frame {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    {caps : Profile.Caps}
    (c : CertifiedInPlace lit entry fbSym f stack stackArgs caps) [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (fa : Int64) (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) (hfa : GateByte caps stack fa t) (X : Mem 64) :
    step1CWith (inPlaceExt fbSym fb caps fa) (guardSpans stack t g).1 (guardSpans stack t g).2
      lit.toExecutable ⟨Frame.frame X t, L.start⟩
      (fun st' => ∀ B : Mem 64, (∀ a ∈ B, Foreign stack t g a) →
        FirstExitR lit.toExecutable (inPlaceExt fbSym fb caps fa) (Foreign stack t g)
          (stepSpans stack t g) ra fb
          (fun s' => ∃ s B, (∀ a ∈ B, Foreign stack t g a) ∧
            RetInPlace stack lit R f sa ra t g s ∧ s' = (Frame.over B).app (Frame.frame X s))
          (fun s' => ∃ s B, (∀ a ∈ B, Foreign stack t g a) ∧
            Intact stack (InPlaceFrame lit R β sa t g) ra t s ∧
            s' = (Frame.over B).app (Frame.frame X s))
          ⟨(Frame.over B).app st'.data, st'.pc⟩) :=
  c.implements.firstExit_frame c.subset hal fb hfb fa R ra hra sa hsa t g ht hfa X

end AsmExtern
