/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.InPlace.Spec
public import AsmExtern.Access.FirstReturn
import all Kraken.Separation

/-!
# The first-exit theorem for in-place routines

`CertifiedInPlace.firstExit` is the in-place counterpart of `Certified.firstReturn`: a certified
routine, called with a return address and a fallback address both outside it, takes its first
step (the guard) checked against `guardSpans`, and from there runs to its first exit
(`FirstExit`): until the first time the PC is the return address or the fallback's address, every
step is checked against `stepSpans` of the state it starts from, so it reads neither the count cell
nor anything outside the entry memory, reads and writes the reservation only at or above the red
zone of its own `rsp`, and writes only the reservation and, when the count is 1, the object's data;
at that first exit the state satisfies `RetInPlace` or `Intact`. The proof is shorter than that of
`firstReturn`, because the access rule is part of the statement: a step at an address outside the
program changes nothing (`stepWith_outside`), so the first visit of an exit address is where the run
ends.

`PreInPlace.mem` is the footprint of the call, as `Profile.mem_call` is for `Implements`: for a
frame that is a memory `O`, every byte of the entry memory, and so every byte a step reads, is in
the reservation, the return slot, the stack arguments, the constants, the count cell, the data
(when the count is 1) or `O`.
-/

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExtern

section
variable {p : Program} [l : WellFormedLayout p]

/-- **Stuttering**, with external labels: at an address outside the program a step returns the
same state. -/
theorem stepWith_outside (ext : List (Kraken.Label × Int64)) {pc : Int64}
    (hpc : ¬ Kraken.Program.ContainsAddr p pc) (s : MachineData) :
    Executable.stepWith ext p.toExecutable ⟨s, pc⟩ .done = .done ⟨s, pc⟩ := by
  have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) [] :=
    ⟨p.toExecutable.directivesAtAddress pc, by simp,
      fun c hc => Classical.byContradiction fun hz =>
        hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
  letI := p.toExecutable.labelsWith ext
  unfold Executable.stepWith
  dsimp only
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0, Directives.interp]

end

/-- The run from a state to its first exit: until the PC is `ra` or `fb`, every step is checked
against the spans `sp s` of the state `s` it starts from; at the first state whose PC is one of
them, `Ret` holds if it is `ra` and `Exit` if it is `fb` (one of them, if `ra = fb`). -/
inductive FirstExit (e : Executable) (ext : List (Kraken.Label × Int64))
    (sp : MachineData → Spans) (ra fb : Int64) (Ret Exit : MachineData → Prop) :
    MachineState → Prop
  | exit (st : MachineState) :
      (st.pc = ra ∧ Ret st.data) ∨ (st.pc = fb ∧ Exit st.data) →
      FirstExit e ext sp ra fb Ret Exit st
  | step (st : MachineState) (mid : MachineState → Prop) : st.pc ≠ ra → st.pc ≠ fb →
      step1CSWith ext sp e st mid → (∀ m, mid m → FirstExit e ext sp ra fb Ret Exit m) →
      FirstExit e ext sp ra fb Ret Exit st

/-- A run to the first exit is a run that eventually exits. -/
theorem FirstExit.eventually {e : Executable} {ext : List (Kraken.Label × Int64)}
    {sp : MachineData → Spans} {ra fb : Int64} {Ret Exit : MachineData → Prop} {st : MachineState}
    (h : FirstExit e ext sp ra fb Ret Exit st) :
    Eventually (step1CSWith ext sp e)
      (fun st => (st.pc = ra ∧ Ret st.data) ∨ (st.pc = fb ∧ Exit st.data)) st := by
  induction h with
  | exit st h => exact .done st h
  | step st mid _ _ hstep _ ih => exact .step st mid hstep ih

/-- A run that eventually exits, from a program whose exit addresses stutter, is a run to its
first exit. -/
theorem firstExit_of_eventually {e : Executable} {ext : List (Kraken.Label × Int64)}
    {sp : MachineData → Spans} {ra fb : Int64} {Ret Exit : MachineData → Prop}
    (hra : ∀ s, Executable.stepWith ext e ⟨s, ra⟩ .done = .done ⟨s, ra⟩)
    (hfb : ∀ s, Executable.stepWith ext e ⟨s, fb⟩ .done = .done ⟨s, fb⟩) {st : MachineState}
    (h : Eventually (step1CSWith ext sp e)
      (fun st => (st.pc = ra ∧ Ret st.data) ∨ (st.pc = fb ∧ Exit st.data)) st) :
    FirstExit e ext sp ra fb Ret Exit st := by
  induction h with
  | done st hq => exact .exit st hq
  | step st mid hstep _ ih =>
    obtain ⟨d, pc⟩ := st
    by_cases hr : pc = ra
    · subst hr
      unfold step1CSWith step1CWith at hstep
      rw [hra] at hstep
      exact ih _ hstep
    by_cases hf : pc = fb
    · subst hf
      unfold step1CSWith step1CWith at hstep
      rw [hfb] at hstep
      exact ih _ hstep
    exact .step _ mid hr hf hstep ih

/-- A program that passes the guard check starts with its entry label. -/
theorem head_of_guardOk {p : Program} {entry fb : Kraken.Label} {owned : Reg64}
    {C : Profile.Caps} (h : Profile.guardOk p entry fb owned C = true) :
    p[0]? = some (.label entry) := by
  unfold Profile.guardOk at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    rfl
  · contradiction

/-- **The first-exit theorem.** For an in-place routine `lit` that implements `f` with the gate of
the capability set `C` (`hi`) and that the profile admits with `C` (`hadm`), in a layout in which
the constants are aligned, with the return address `ra` and the fallback's address `fb` outside
the program, the gate's flag at `fa` (for a nonempty `C`, a readable byte, `GateByte`), from an
entry state `t` meeting the precondition with the count `g.1` and the object `g.2`: the
first step, at the entry, is checked against `guardSpans` (it may read the count cell), and from
every state it leads to, the run reaches its first exit with every step checked against
`stepSpans` of the state it starts from (none reads or writes the count cell, `bodySpans_not_rc`,
or the reservation below the red zone of its `rsp`), ending in `RetInPlace` at `ra` or `Intact`
at `fb`. -/
theorem ImplementsInPlace.firstExit {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    {C : Profile.Caps} (hi : ImplementsInPlace lit entry fbSym f stack stackArgs C)
    (hadm : Profile.admitsInPlace lit entry fbSym .rdi C stack stackArgs = true)
    [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (fa : Int64) (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) (hfa : GateByte C stack fa t) :
    step1CWith (inPlaceExt fbSym fb C fa) (guardSpans stack t g).1 (guardSpans stack t g).2
      lit.toExecutable ⟨t, L.start⟩
      (FirstExit lit.toExecutable (inPlaceExt fbSym fb C fa) (stepSpans stack t g) ra fb
        (RetInPlace stack lit R f sa ra t g)
        (Intact stack (InPlaceFrame lit R β sa t g) ra t)) := by
  obtain ⟨-, -, hm, hspec⟩ := hi
  have h := hspec hal fb hfb fa R ra sa hsa t g ⟨ht, hfa⟩
  rw [Profile.entry_pc (head_of_guardOk (Bool.and_eq_true _ _ ▸ hadm).1) hm] at h
  exact h.mono (fun _ h => h) (fun _ h => h) fun _ hm' =>
    firstExit_of_eventually (stepWith_outside _ hra) (stepWith_outside _ hfb) hm'

/-- The first-exit theorem, for a certified in-place routine. -/
theorem CertifiedInPlace.firstExit {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    {caps : Profile.Caps}
    (c : CertifiedInPlace lit entry fbSym f stack stackArgs caps) [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (fa : Int64) (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) (hfa : GateByte caps stack fa t) :
    step1CWith (inPlaceExt fbSym fb caps fa) (guardSpans stack t g).1 (guardSpans stack t g).2
      lit.toExecutable ⟨t, L.start⟩
      (FirstExit lit.toExecutable (inPlaceExt fbSym fb caps fa) (stepSpans stack t g) ra fb
        (RetInPlace stack lit R f sa ra t g)
        (Intact stack (InPlaceFrame lit R β sa t g) ra t)) :=
  c.implements.firstExit c.subset hal fb hfb fa R ra hra sa hsa t g ht hfa

/-- **The footprint of the call.** For a frame that is the memory `O`, every byte of the entry
memory of an in-place call is in the reservation `[rsp - d, rsp)`, the return slot, the stack
arguments, the constants, the count cell, the data of the object (when the count is 1), or `O`.
With `CertifiedInPlace.firstExit`, whose read spans are inside the entry memory, every read of a
run is there. -/
theorem PreInPlace.mem {β : Sort u} [SysVFn β] {d : Nat} {prog : Program}
    [WellFormedLayout prog] {O : Mem 64} {sa : List UInt64} {k : Nat} (hsa : sa.length = k)
    {ra : Int64} {t : MachineData} {g : Int32 × ByteArray}
    (ht : PreInPlace d prog (Eq O) β sa ra t g) :
    ∀ a ∈ t.dmem,
      Profile.InCall (prog.toExecutable.addrOf (dataIdx prog)).toBitVec (dataBytes prog).length O
        t.regs.rsp.toBitVec d k a ∨
      RcSpan t.regs.rdi.toBitVec a ∨ DataSpan t.regs.rdi.toBitVec g.2.size a := by
  intro a ha
  have hO : ∀ (P : Mem 64 → Prop) m, WithPre (Eq O) P m → ∀ a ∈ m, a ∈ O :=
    fun _ m h a ha => (h.1 ▸ ha : a ∈ O)
  have hbody : ∀ m, (if g.1 = 1 then
      Data t.regs.rdi.toBitVec g.2 ⋆ WithPre (Eq O) (fun m => SizeAt t.regs.rdi.toBitVec g.2 m ∧
        SysVFn.Pre β (restArgs t sa) m)
    else WithPre (Eq O) (fun m => ByteArray.At t.regs.rdi.toBitVec g.2 m ∧
        SysVFn.Pre β (restArgs t sa) m)) m →
      ∀ a ∈ m, DataSpan t.regs.rdi.toBitVec g.2.size a ∨ a ∈ O := by
    intro m hm a ha
    split at hm
    · exact Profile.mem_sep (Profile.mem_bytes (by simp)) (hO _) m hm a ha
    · exact .inr (hO _ m hm a ha)
  rcases Profile.mem_sep (Profile.mem_bytes (Int.toBytes_length 8 _))
      (Profile.mem_sep Profile.mem_owned (Profile.mem_sep
        (fun m (h : Consts prog m) => Profile.mem_bytes rfl m h.symm) (Profile.mem_sep
        (Profile.mem_bytes (by rw [stackBytes_length, hsa]))
        (Profile.mem_sep (Profile.mem_bytes (Int.toBytes_length 4 _)) hbody))))
      _ ht.2.2 a ha with h | h | h | h | h | h | h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inl h)
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (.inr (.inr (.inr (.inr h))))

end AsmExtern
