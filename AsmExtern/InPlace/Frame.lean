/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.InPlace.FirstExit
public import AsmExtern.Access.Frame
import all Kraken.X64.Semantics

/-!
# Locality of in-place routines

`CertifiedInPlace.firstExit` is stated for an entry memory that holds the call's footprint and
nothing else (with the frame `R := Eq O`, `PreInPlace.mem`). The process memory also holds the
rest of every object (its header, whose reference count other threads may change) and everything
else. This file shows that the run in the larger memory is the image of the run in the footprint
memory, as `Certified.firstReturn_frame` does for `Certified`: `Frame.frame X s` is `s` with the
memory `X` added underneath, and `CertifiedInPlace.firstExit_frame` transfers the guard's step and
the run to the first exit from `t` to `frame X t`. The transferred steps are checked against the
same spans, which are stated over the footprint memory `t.dmem`: the run in the larger memory reads
only bytes of the footprint, never the count after the guard, and writes only the reservation and
the owned data. Its exits are the framed exits of the run from `t`.

The proof extends the simulation `Frame.Sub` from one admitted instruction to the step with
external labels (`sub_stepWith`): the step's directives are directives of the program, and each of
its instructions is regular or an admitted SSE instruction (`SubOK`), which `admitsInPlace` gives
(`subOK_of_admitsInPlace`). A checked tree's framed tree is checked against the same spans
(`Sub.checked`).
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
variable {X : Mem 64}

/-- A checked tree's framed tree is checked against the same spans, with the framed outcomes. -/
theorem Frame.Sub.checked {rd wr : BitVec 64 → Prop} {e e' : Effects} (h : Sub X e e')
    {P : MachineState → Prop} (hc : Checked rd wr P e) :
    Checked rd wr (fun st' => ∃ st, P st ∧ st' = ⟨frame X st.data, st.pc⟩) e' := by
  induction h with
  | done st => exact ⟨st, hc, rfl⟩
  | read _ _ _ _ ih => exact ⟨hc.1, ih () hc.2⟩
  | write _ _ _ _ ih => exact ⟨hc.1, ih () hc.2⟩
  | exec _ _ _ _ ih => exact ih () hc
  | undef _ _ _ ih => exact fun v => ih v (hc v)
  | _ => exact hc.elim

/-- The instruction's tree, for any continuations that `Sub` relates. -/
theorem sub_instr [Labels] {i : Instr} (hi : SubOK i) (s : MachineData) (p : Std.Rco Int64)
    {ns nb : MachineData → Effects} {js jb : Int64 → MachineData → Effects}
    (hn : ∀ s', Sub X (ns s') (nb (frame X s'))) (hj : ∀ a s', Sub X (js a s') (jb a (frame X s'))) :
    Sub X (i.interp s p ns js) (i.interp (frame X s) p nb jb) := by
  unfold Instr.interp
  refine .exec _ _ _ fun _ => ?_
  rcases hi with ⟨aw, w, o, rfl⟩ | ⟨t, S, K, f, o, rfl, ho⟩
  · exact @sub_op _ ⟨aw⟩ X _ o s p _ _ _ _ hn hj
  · exact sub_avxop o ho s p hn

/-- The directives `ds`, whose instructions are `SubOK`, run from `s` and from `frame X s`. -/
theorem sub_directives [Labels] (ds : List (Kraken.Sized Directive))
    (hds : ∀ c ∈ ds, ∀ i, c.directive = .instr i → SubOK i) (s : MachineData) (pc : Int64)
    {ret ret' : Int64 → MachineData → Effects}
    (hret : ∀ a s', Sub X (ret a s') (ret' a (frame X s'))) :
    Sub X (Directives.interp ds s pc ret) (Directives.interp ds (frame X s) pc ret') := by
  induction ds generalizing s pc with
  | nil => exact hret pc s
  | cons c ds ih =>
    obtain ⟨d, sz⟩ := c
    have hn : ∀ s', Sub X (Directives.interp ds s' (pc + .ofNat sz) ret)
        (Directives.interp ds (frame X s') (pc + .ofNat sz) ret') := fun s' =>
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
external labels from `frame X s` is the framed step from `s`. -/
theorem sub_stepWith {p : Program} [WellFormedLayout p]
    (hp : ∀ d ∈ p, ∀ i, d = .instr i → SubOK i) (ext : List (Kraken.Label × Int64))
    (st : MachineState) :
    Sub X (Executable.stepWith ext p.toExecutable st .done)
      (Executable.stepWith ext p.toExecutable ⟨frame X st.data, st.pc⟩ .done) := by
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
    {S K : Nat} (h : Profile.admitsInPlace p entry fb owned S K = true) :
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

/-! ### The first exit in a larger memory -/

/-- **Locality of the run to the first exit.** A `FirstExit` of a program whose instructions are
`SubOK`, from `st`, gives one from `st` with the memory `X` added: steps checked against the same
spans, and the framed exits. -/
theorem FirstExit.frame {p : Program} [WellFormedLayout p]
    (hp : ∀ d ∈ p, ∀ i, d = .instr i → SubOK i) (X : Mem 64) {ext : List (Kraken.Label × Int64)}
    {rd wr : BitVec 64 → Prop} {ra fb : Int64} {Ret Exit : MachineData → Prop} {st : MachineState}
    (h : FirstExit p.toExecutable ext rd wr ra fb Ret Exit st) :
    FirstExit p.toExecutable ext rd wr ra fb (fun s' => ∃ s, Ret s ∧ s' = Frame.frame X s)
      (fun s' => ∃ s, Exit s ∧ s' = Frame.frame X s) ⟨Frame.frame X st.data, st.pc⟩ := by
  induction h with
  | exit st h =>
    refine .exit _ ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, _, h2, rfl⟩
    · exact .inr ⟨h1, _, h2, rfl⟩
  | step st mid hra hfb hstep _ ih =>
    refine .step _ _ hra hfb ((sub_stepWith hp ext st).checked hstep) ?_
    rintro _ ⟨m, hm, rfl⟩
    exact ih m hm

/-- **The first-exit theorem in a larger memory**: `CertifiedInPlace.firstExit` for an entry state
`t` (whose memory need hold only the call's footprint), transferred to `Frame.frame X t`, the same
registers with any memory `X` added. The guard's step and every later step are checked against
the same spans, `guardSpans` and `bodySpans` of `t`, which are stated over the footprint memory
`t.dmem`: the run in the larger memory reads nothing outside the footprint and, after the guard,
not the count; and its exits are the framed exits of the run from `t`. -/
theorem CertifiedInPlace.firstExit_frame {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    (c : CertifiedInPlace lit entry fbSym f stack stackArgs) [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) (X : Mem 64) :
    step1CWith [(fbSym, fb)] (guardSpans stack t g).1 (guardSpans stack t g).2 lit.toExecutable
      ⟨Frame.frame X t, L.start⟩
      (FirstExit lit.toExecutable [(fbSym, fb)] (bodySpans stack t g).1 (bodySpans stack t g).2
        ra fb (fun s' => ∃ s, RetInPlace stack lit R f sa ra t g s ∧ s' = Frame.frame X s)
        (fun s' => ∃ s, Intact stack (InPlaceFrame lit R β sa t g) ra t s ∧
          s' = Frame.frame X s)) := by
  have hp := subOK_of_admitsInPlace c.subset
  have h := c.firstExit hal fb hfb R ra hra sa hsa t g ht
  have h' := (sub_stepWith (X := X) hp [(fbSym, fb)] ⟨t, L.start⟩).checked h
  refine Checked.mono (fun _ h => h) (fun _ h => h) ?_ h'
  rintro _ ⟨m, hm, rfl⟩
  exact hm.frame hp X

end AsmExtern
