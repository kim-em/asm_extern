/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.ABI.Object
public import AsmExtern.Access.Checked
public import AsmExtern.Certificate

/-!
# In-place update of an exclusive `ByteArray`

`ImplementsInPlace prog entry fb caps f` states that the procedure at `entry` computes
`f : ByteArray → β` in place on its first argument, an owned `ByteArray` in `rdi`, or leaves
through a direct jump to the external label `fb` (the fallback, Lean's compiled code for `f`'s
prototype) with the call intact. The design is `inplace-exclusive.md` §2.3 and §5.3.

**The count.** `m_rc` is the 4 bytes at offset 0 of the object (`RcSpan p`), and the statement
holds for every value `v` there (`RcCell p v`). The routine's first instruction may read them,
and no later step may: the run is Kraken's step with the external label bound (`stepWith`), each
step checked (`step1CWith`), with the spans of the first step (`guardSpans`) allowing any byte of
the entry memory, and the spans of every later step (`stepSpans`, inside `bodySpans`) allowing
neither a read nor a write of the four count bytes. A later step may read or write the
reservation only at or above the red zone of its own `rsp` (`AboveRed`), since a signal handler
may overwrite the stack below it at any time. So in the run from a memory that holds the call's
footprint, the count is read once, by the guard. A run in the process memory does the same, where
another thread may change a negative count after the guard (`inplace-exclusive.md` §1.2):
`CertifiedInPlace.firstExit_frame` (`InPlace/Frame.lean`) transfers the run to any larger memory,
with other threads writing the count cell, and every other byte the body may not access, between
any two steps after the guard.

**Ownership.** When `v = 1` the data `[p + 24, p + 24 + r.size)` is the routine's (`Data p r`,
writable), separated from the caller's frame `R`, which holds `m_size` and the object's address
facts (`SizeAt`) and every borrowed argument. The premise is that separation itself, the shape of
`InPlaceFrame`, which the caller must establish. In Lean's object model it rests on the count
being 1 with the caller holding a reference, so that no heap object refers to `p`
(`LeanObjectModel.Uniq.sole`), and on no borrowed argument being `p`
(`LeanObjectModel.Uniq.not_borrowed`, from the compiler premise `BorrowKept`). Neither lemma is
used here, and `BorrowKept` is not a hypothesis of the statement. When `v ≠ 1` the object is part
of the frame, read-only (`ByteArray.At`), and nothing of it is writable. The count, `m_size` and
`m_capacity` are never writable.

**The two exits.**
* At the return address (`RetInPlace`): `v = 1`, `rax = rdi`, the result is `f` applied to the
  arguments, as the object at `rax` in the final memory (the result instance of `ByteArray`,
  `InPlace.instSysVFnRetByteArray`), memory outside the write span is the entry memory, and the
  calling convention's frame holds, with the count cell at 1 and the data owned.
* At the fallback's address (`Intact`): a call of the same procedure with the same frame, return
  address and budget (`SysV.Call`), with `rsp`, the argument registers, the callee-saved registers
  and the memory outside the reservation those of the entry.

Both exits state the memory of the run from the footprint memory, in which nothing writes the
count, so they include the count cell at its entry value. In the process memory the exit memory
is that, except at the count cell and every other byte the body may not access, which hold what
other threads left there (`CertifiedInPlace.firstExit_frame`).

**The gate.** A routine with a nonempty capability set `caps` reads, right after the guard, the
gate's flag (`Profile.gateFlag caps`), a byte outside the program, and leaves for the fallback if
it is 0 (`Profile.gateOk`). The statement binds the flag as a second external label, at any
address `fa` whose byte the body may read (`GateByte`), and holds for every value of the byte: the
proof covers both branches. That a nonzero byte means the CPU has the features is outside the
model, which has no `cpuid`.

The certificate `CertifiedInPlace` bundles the statement with the profile check of the literal
(`Profile.admitsInPlace`: the guard row and the fallback exit, with stores) and the layout
check, as `Certified` does.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open LeanObjectModel (WordAt ObjAddrOK)

universe u

@[expose] public section

namespace AsmExtern

/-! ### The object's cells -/

/-- The four bytes of `m_rc`, at offset 0 of the object at `p` (`lean.h:188-193`). -/
def RcSpan (p : BitVec 64) : BitVec 64 → Prop := Region p 4

/-- The count cell: the four bytes at `p` hold `v`, little-endian. -/
def RcCell (p : BitVec 64) (v : Int32) : Mem 64 → Prop := Eq ((Int.toBytes 4 v.toInt).At p)

/-- The data of a `ByteArray` of `n` bytes at `p`: `[p + 24, p + 24 + n)`. -/
def DataSpan (p : BitVec 64) (n : Nat) : BitVec 64 → Prop := Region (p + 24) n

/-- The owned data of the `ByteArray` `r` at `p`: its bytes at `p + 24`. -/
def Data (p : BitVec 64) (r : ByteArray) : Mem 64 → Prop := Eq (r.data.toList.At (p + 24))

/-- The rest of the footprint of the `ByteArray` `r` at `p`, read-only: the address facts of the
object (nonzero, 8-aligned, ending below `2 ^ 47`) and `m_size` at `p + 8`. With `Data p r` in
another part of the memory it gives `ByteArray.At p r`. -/
def SizeAt (p : BitVec 64) (r : ByteArray) (m : Mem 64) : Prop :=
  ObjAddrOK .x86_64_4level p.toNat (LeanObjectModel.Layout.sarrayDataOff + r.size) ∧
    WordAt (memReader m) (p.toNat + LeanObjectModel.Layout.offSize) r.size

/-- The stack reservation of a call with budget `d`, entered in `t`: `[rsp - d, rsp)`. -/
def ResSpan (d : Nat) (t : MachineData) : BitVec 64 → Prop :=
  Region (t.regs.rsp.toBitVec - .ofNat 64 d) d

/-! ### The checked step with external labels -/

/-- Kraken's `step1With ext`, with every data request checked against the read span `rd` and the
write span `wr` (`Checked`): the step of `step1C` with the labels of `ext` bound outside the
program. -/
def step1CWith (ext : List (Kraken.Label × Int64)) (rd wr : BitVec 64 → Prop) (e : Executable)
    (s : MachineState) (post : MachineState → Prop) : Prop :=
  Checked rd wr post (Executable.stepWith ext e s .done)

/-- A pair of spans: reads in `.1` or `.2`, writes in `.2`. -/
abbrev Spans := (BitVec 64 → Prop) × (BitVec 64 → Prop)

/-- `step1CWith` with spans that depend on the state at the start of the step. -/
def step1CSWith (ext : List (Kraken.Label × Int64)) (sp : MachineData → Spans) (e : Executable)
    (s : MachineState) (post : MachineState → Prop) : Prop :=
  step1CWith ext (sp s.data).1 (sp s.data).2 e s post

/-- A two-exit call over the checked step, with a ghost `g` fixed by the entry state: from every
entry state `t` with `Pre t g`, the first step, checked against `guard t g`, leads to runs whose
steps are checked against `body t g s`, for the state `s` at the start of each step, with the
external labels `ext` bound, and that reach either the return address `ra` with `Post` or the
address `fb` with `Exit`. With `ext = [(F, fb)]` it refines Kraken's `CallSpec2`
(`CallSpec2C.callSpec2`). -/
def CallSpec2C {G : Sort u} (p : Program) [WellFormedLayout p] (entry : Kraken.Label) (ra : Int64)
    (ext : List (Kraken.Label × Int64)) (fb : Int64) (Pre : MachineData → G → Prop)
    (guard : MachineData → G → Spans) (body : MachineData → G → MachineData → Spans)
    (Post Exit : MachineData → G → MachineData → Prop)
    (h : entry ∈ Kraken.Program.labels p := by decide) : Prop :=
  ∀ t g, Pre t g →
    step1CWith ext (guard t g).1 (guard t g).2 p.toExecutable
      ⟨t, (p.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem h)⟩
      (Eventually (step1CSWith ext (body t g) p.toExecutable)
        (fun st => (st.pc = ra ∧ Post t g st.data) ∨ (st.pc = fb ∧ Exit t g st.data)))

theorem step1CWith.all {ext : List (Kraken.Label × Int64)} {rd wr : BitVec 64 → Prop}
    {e : Executable} {s : MachineState} {post : MachineState → Prop}
    (h : step1CWith ext rd wr e s post) : step1With ext e s post := Checked.all h

theorem _root_.Eventually.of_checkedWith {ext : List (Kraken.Label × Int64)}
    {rd wr : BitVec 64 → Prop} {e : Executable} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1CWith ext rd wr e) Q s) : Eventually (step1With ext e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid hstep.all ih

theorem _root_.Eventually.of_checkedSWith {ext : List (Kraken.Label × Int64)}
    {sp : MachineData → Spans} {e : Executable} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1CSWith ext sp e) Q s) : Eventually (step1With ext e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid (step1CWith.all hstep) ih

/-- A checked two-exit call is a `CallSpec2`, for the precondition that some ghost satisfies. -/
theorem CallSpec2C.callSpec2 {G : Sort u} {p : Program} [WellFormedLayout p] {entry : Kraken.Label}
    {ra : Int64} {ext : Kraken.Label} {fb : Int64} {Pre : MachineData → G → Prop}
    {guard : MachineData → G → Spans} {body : MachineData → G → MachineData → Spans}
    {Post Exit : MachineData → G → MachineData → Prop} {h : entry ∈ Kraken.Program.labels p}
    (hc : CallSpec2C p entry ra [(ext, fb)] fb Pre guard body Post Exit h) :
    CallSpec2 p entry ra (fun t => ∃ g, Pre t g) (fun t s => ∃ g, Pre t g ∧ Post t g s) ext fb
      (fun t s => ∃ g, Pre t g ∧ Exit t g s) h := by
  rintro t ⟨g, hg⟩
  refine .step _ _ (hc t g hg).all fun m hm => ?_
  refine eventually_weaken _ _ _ _ ?_ hm.of_checkedSWith
  rintro st (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact .inl ⟨h1, g, hg, h2⟩
  · exact .inr ⟨h1, g, hg, h2⟩

/-! ### The spans -/

/-- The spans of the guard, the first step: reads of any byte of the entry memory (the count
cell included), and the writes of the body. -/
def guardSpans (d : Nat) (t : MachineData) (g : Int32 × ByteArray) : Spans :=
  (fun a => a ∈ t.dmem,
    fun a => (ResSpan d t a ∨ (g.1 = 1 ∧ DataSpan t.regs.rdi.toBitVec g.2.size a)) ∧
      ¬ RcSpan t.regs.rdi.toBitVec a)

/-- The spans of every step after the first: reads of the entry memory other than the count
cell, and writes of the reservation and, when the count is 1, the object's data, never the count
cell. -/
def bodySpans (d : Nat) (t : MachineData) (g : Int32 × ByteArray) : Spans :=
  (fun a => a ∈ t.dmem ∧ ¬ RcSpan t.regs.rdi.toBitVec a, (guardSpans d t g).2)

/-- The address `a` is at or above the red zone of `rsp`, measured as depths below the entry
`rsp`: the depth of `a` is at most 128 more than that of `rsp`, which is signed, so negative if
`rsp` is above `t.rsp`. The System V red zone is the 128 bytes below `rsp`, which a signal handler
does not overwrite; below it, the stack may be overwritten at any time. -/
def AboveRed (t : MachineData) (rsp a : BitVec 64) : Prop :=
  ((t.regs.rsp.toBitVec - a).toNat : Int) ≤ (t.regs.rsp.toBitVec - rsp).toInt + 128

/-- The spans of a step after the first, with `rsp` at `rsp`: those of `bodySpans`, with the
reservation only at or above the red zone of `rsp` (`AboveRed`), for reads and writes alike. A
byte of the reservation below the red zone may be overwritten by a signal handler between any two
steps, so a write there may be lost and a read there may return anything. -/
def spansAt (d : Nat) (t : MachineData) (g : Int32 × ByteArray) (rsp : BitVec 64) : Spans :=
  (fun a => (bodySpans d t g).1 a ∧ (ResSpan d t a → AboveRed t rsp a),
    fun a => (bodySpans d t g).2 a ∧ (ResSpan d t a → AboveRed t rsp a))

/-- The spans of a step after the first, from the state `s`: `spansAt` its `rsp`. -/
def stepSpans (d : Nat) (t : MachineData) (g : Int32 × ByteArray) (s : MachineData) : Spans :=
  spansAt d t g s.regs.rsp.toBitVec

/-- The spans of a step do not depend on the memory. -/
theorem stepSpans_dmem (d : Nat) (t : MachineData) (g : Int32 × ByteArray) (s : MachineData)
    (m : DataMem) : stepSpans d t g { s with dmem := m } = stepSpans d t g s := rfl

theorem stepSpans_body {d : Nat} {t : MachineData} {g : Int32 × ByteArray} {s : MachineData}
    {a : BitVec 64} (h : (stepSpans d t g s).1 a ∨ (stepSpans d t g s).2 a) :
    (bodySpans d t g).1 a ∨ (bodySpans d t g).2 a :=
  h.imp And.left And.left

/-- No step after the first reads or writes any of the four count bytes. -/
theorem bodySpans_not_rc (d : Nat) (t : MachineData) (g : Int32 × ByteArray) {a : BitVec 64}
    (ha : RcSpan t.regs.rdi.toBitVec a) : ¬ (bodySpans d t g).1 a ∧ ¬ (bodySpans d t g).2 a :=
  ⟨fun h => h.2 ha, fun h => h.2 ha⟩

/-! ### The statement -/

/-- The arguments after the owned `ByteArray`, which takes `rdi`. -/
def restArgs (t : MachineData) (sa : List UInt64) : ArgRegs :=
  { entryArgs t sa with gpr := (argRegs t).tail }

/-- The low 128 bits of the SSE argument registers. -/
def xmmArgs (t : MachineData) : List (BitVec 128) :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7].map (xmmOf t)

/-- The memory of the call with the owned `ByteArray` `r` at `p = rdi`, its count `v`, the frame
`R` and the stack arguments `sa`: the constants, the stack arguments, the count cell, and, when
`v = 1`, the data, owned, apart from `R`, which holds the rest of the object and what the other
arguments require; when `v ≠ 1`, `R`, which holds the whole object, read-only, and what the other
arguments require. -/
def InPlaceFrame (prog : Program) [WellFormedLayout prog] (R : Mem 64 → Prop) (β : Sort u)
    [SysVFn β] (sa : List UInt64) (t : MachineData) (g : Int32 × ByteArray) : Mem 64 → Prop :=
  Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ (RcCell t.regs.rdi.toBitVec g.1 ⋆
    if g.1 = 1 then
      Data t.regs.rdi.toBitVec g.2 ⋆
        WithPre R (fun m => SizeAt t.regs.rdi.toBitVec g.2 m ∧ SysVFn.Pre β (restArgs t sa) m)
    else
      WithPre R (fun m => ByteArray.At t.regs.rdi.toBitVec g.2 m ∧
        SysVFn.Pre β (restArgs t sa) m)))

/-- The precondition: a System V call with budget `d` and return address `ra`, whose memory is
`InPlaceFrame`. -/
def PreInPlace (d : Nat) (prog : Program) [WellFormedLayout prog] (R : Mem 64 → Prop) (β : Sort u)
    [SysVFn β] (sa : List UInt64) (ra : Int64) (t : MachineData) (g : Int32 × ByteArray) : Prop :=
  SysV.Call d (InPlaceFrame prog R β sa t g) ra t

/-- The return exit: the count was 1; `rax` is the argument `rdi`; the object at `rax` holds `f`
applied to the arguments (`SysVFn.Spec` with the result instance of `ByteArray`); memory outside
the write span is the entry memory, so `m_rc`, `m_size` and the rest of the header are unchanged;
and the calling convention's return holds with the count cell at 1 and the data owned. -/
def RetInPlace {β : Sort u} [SysVFn β] (d : Nat) (prog : Program) [WellFormedLayout prog]
    (R : Mem 64 → Prop) (f : ByteArray → β) (sa : List UInt64) (ra : Int64) (t : MachineData)
    (g : Int32 × ByteArray) (s : MachineData) : Prop :=
  g.1 = 1 ∧ s.regs.rax = t.regs.rdi ∧ Outside (bodySpans d t g).2 t.dmem s.dmem ∧
    SysV.Ret d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ (RcCell t.regs.rdi.toBitVec 1 ⋆
      (Kraken.Stack.Owned g.2.size (t.regs.rdi.toBitVec + 24) ⋆ R)))) ra t s ∧
    SysVFn.Spec (f g.2) (restArgs t sa) s

/-- The fallback exit: the state is a call of the same procedure, with the same frame `F`, return
address and budget (`SysV.Call`), and with the entry `rsp`, argument registers (general-purpose and
SSE), callee-saved registers, and memory outside the reservation. -/
def Intact (d : Nat) (F : Mem 64 → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  SysV.Call d F ra s ∧ s.regs.rsp = t.regs.rsp ∧ SysV.SavedRegs t s ∧ argRegs s = argRegs t ∧
    xmmArgs s = xmmArgs t ∧ Outside (ResSpan d t) t.dmem s.dmem

/-! ### The CPU feature gate -/

/-- The gate's external label, for the capability set `caps`: none for the empty set; for a
nonempty one, its flag (`Profile.gateFlag`) bound at `fa`. -/
def gateExt : Profile.Caps → Int64 → List (Kraken.Label × Int64)
  | [], _ => []
  | caps@(_ :: _), fa => [(Profile.gateFlag caps, fa)]

/-- The external labels of an in-place routine with the capability set `caps`: the fallback
symbol `fbSym` bound at `fb`, and the gate's flag at `fa` (`gateExt`). -/
def inPlaceExt (fbSym : Kraken.Label) (fb : Int64) (caps : Profile.Caps) (fa : Int64) :
    List (Kraken.Label × Int64) :=
  (fbSym, fb) :: gateExt caps fa

/-- The gate's flag is bound at `fa` in the external labels of an in-place routine with a nonempty
capability set, if it is not the fallback symbol. -/
theorem lookup_inPlaceExt {fbSym : Kraken.Label} {fb : Int64} {caps : Profile.Caps} {fa : Int64}
    (hc : caps ≠ []) (h : Profile.gateFlag caps ≠ fbSym) :
    (inPlaceExt fbSym fb caps fa).lookup (Profile.gateFlag caps) = some fa := by
  cases caps with
  | nil => exact absurd rfl hc
  | cons c cs =>
    have h' : (Profile.gateFlag (c :: cs) == fbSym) = false := by simpa using h
    simp [inPlaceExt, gateExt, List.lookup, h']

/-- The gate's flag byte at `fa`, for a nonempty capability set: a byte of the entry memory, with
any value, outside the count cell and the reservation of a call with budget `d`, so that every
step after the guard may read it (`bodySpans`, `AboveRed`). Nothing for the empty set. -/
def GateByte : Profile.Caps → Nat → Int64 → MachineData → Prop
  | [], _, _, _ => True
  | _ :: _, d, fa, t => fa.toBitVec ∈ t.dmem ∧ ¬ RcSpan t.regs.rdi.toBitVec fa.toBitVec ∧
      ¬ ResSpan d t fa.toBitVec

/-! ### The statement, with the gate -/

/-- The procedure at `entry` of `prog`, called under System V with exactly `d` bytes of
reservation and `k` stack argument words, with an owned `ByteArray` in `rdi`, updates it in place
to `f` applied to the arguments, or jumps to the external label `fbSym` with the call intact, in
every layout in which the constants are aligned, for every address `fb` of `fbSym` outside the
program and, for a nonempty capability set `caps`, every address `fa` of the gate's flag whose
byte is readable (`GateByte`), whatever it holds. The steps are checked (`CallSpec2C`), with
`fbSym` and the flag bound (`inPlaceExt`): the first against `guardSpans`, every later one against
`stepSpans` of the state it starts from. -/
def ImplementsInPlaceWith {β : Sort u} [SysVFn β] (d k : Nat) (prog : Program)
    (entry fbSym : Kraken.Label) (caps : Profile.Caps) (f : ByteArray → β) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog], ConstsAligned prog →
    ∀ (fb : Int64), ¬ Kraken.Program.ContainsAddr prog fb → ∀ (fa : Int64),
    ∀ (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64), sa.length = k →
      CallSpec2C prog entry ra (inPlaceExt fbSym fb caps fa) fb
        (fun t g => PreInPlace d prog R β sa ra t g ∧ GateByte caps d fa t) (guardSpans d)
        (stepSpans d) (RetInPlace d prog R f sa ra)
        (fun t g s => Intact d (InPlaceFrame prog R β sa t g) ra t s) h

/-- `ImplementsInPlaceWith`, with the budget at most `maxStack` and at most `maxStackArgs` stack
argument words, as `Implements`. The capability set `caps` is explicit: `[]` for a routine with
no gate. -/
def ImplementsInPlace {β : Sort u} [SysVFn β] (prog : Program) (entry fbSym : Kraken.Label)
    (caps : Profile.Caps) (f : ByteArray → β) (stack : Nat := 0) (stackArgs : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ stackArgs ≤ maxStackArgs ∧
    ImplementsInPlaceWith stack stackArgs prog entry fbSym caps f

/-- Everything the build relies on, about the literal `lit` of an in-place routine: it implements
`f` in place with the fallback `fbSym` and the gate of the capability set `caps`, it is admitted
by the profile as an in-place routine on `rdi` with `caps` (`Profile.admitsInPlace`: the guard
and its stub, the gate, the one external jump, and stores), and it has a well-formed layout. -/
structure CertifiedInPlace {β : Sort u} [SysVFn β] (lit : Program) (entry fbSym : Kraken.Label)
    (f : ByteArray → β) (stack stackArgs : Nat) (caps : Profile.Caps) : Prop where
  implements : ImplementsInPlace lit entry fbSym caps f stack stackArgs
  subset : Profile.admitsInPlace lit entry fbSym .rdi caps stack stackArgs = true
  layout : layoutOk lit = true

namespace InPlace

/-- The result of an in-place routine: the object at `rax` in the final memory holds the value.
This is the result instance of `ImplementsInPlace` only, scoped so that `Implements` admits no
object result. -/
scoped instance instSysVFnRetByteArray : SysVFn ByteArray :=
  ⟨fun r _ s => ByteArray.At s.regs.rax.toBitVec r s.dmem, fun _ _ => True⟩

@[simp] theorem spec_ret (r : ByteArray) (a : ArgRegs) (s : MachineData) :
    @SysVFn.Spec ByteArray instSysVFnRetByteArray r a s ↔
      ByteArray.At s.regs.rax.toBitVec r s.dmem := .rfl

@[simp] theorem pre_ret (a : ArgRegs) (m : Mem 64) :
    @SysVFn.Pre ByteArray instSysVFnRetByteArray a m ↔ True := .rfl

end InPlace

end AsmExtern
