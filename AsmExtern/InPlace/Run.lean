/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.InPlace.Spec
public import AsmExtern.BlockC
public import Kraken.X64.Monotonicity
import all Kraken.Separation
import all Kraken.Mem

/-!
# Running an in-place routine

The lemmas that prove `ImplementsInPlace` for a routine of the decided form (design note §5.4,
item 114 b): instruction 0 is the guard `cmpl $1, 0(%rdi)`, instruction 1 is `jne .Lfallback`,
and the label `.Lfallback` is directly followed by `jmp fbSym`, the one jump to the external label.
A routine with a nonempty capability set has the gate as instructions 2 and 3,
`cmpb $0, flag(%rip)` and `je .Lfallback`, the one read of the flag, also an external label.

* `guard_step`: the guard, checked against spans that allow its four bytes, sets `ZF` exactly
  when the count is 1 and changes nothing else;
* `gate_step`: the gate's read of the flag, checked against spans that allow its byte, sets `ZF`
  exactly when the byte is 0 and changes nothing else;
* `jcc_step`, `jmpExt_step`, `retWith_step`: a conditional jump to a label of the program, the
  jump to the external label, which reaches its bound address, and the final `ret`, as checked
  steps with external labels;
* `bridge`: the fast path, from a checked block. `asm_exec` runs checked blocks of programs
  without external labels (`BlockC`), so the body is proved as a block of `p.set j (jmp L)`, the
  program with the external jump made a jump to its own label `L` (`.Lfallback`). In that program
  the fallback is a self-loop, so a run of it that steps there stays there, and every other step is
  the step of `p` with the external label bound (`setLayout` gives it the layout of `p`). A run of
  it is a run of `p`.
* `bridgeGate`: `bridge` for a gated routine. The body is proved as a block of the program with,
  in addition, the gate made `jmp .` (`selfJmp`), a self-loop the block never reaches, so the
  program names no external label; a run of it is a run of `p` with the flag bound as well.
* `Outside.mono`, `SizeAt.byteArray_at`, `sep_disj`, `Part.mem`, `ByteArray.At.mem_size`,
  `ByteArray.At.mem_data`, `ByteArray.At.outside`: the frame and object facts that the exits
  need, and the facts that place the bytes of one part of the entry memory outside another.
-/

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace AsmExtern

/-- The guard, instruction 0: `cmpl $1, 0(%rdi)`. -/
def guardInstr : Instr :=
  .regular .W64 .W32 (.cmp (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.imm (.int64 1)))

/-- A direct `jmp l`. -/
def jmpInstr (l : Kraken.Label) : Instr :=
  .regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))

section
variable {p : Program} [l : WellFormedLayout p]

/-- A jump to the instruction itself, `jmp .`: a proof device that `bridgeGate` puts in place of
the gate, which the blocks of the body do not run. -/
def selfJmp : Instr :=
  .regular .W64 .W64 (.jmp (.rel (.sub .before_current_instruction .after_current_instruction)))

/-- The tree of `jmp .`: to its own address. -/
theorem tree_selfJmp [Labels] (s : MachineData) (r : Std.Rco Int64) :
    Profile.tree selfJmp s r = .require_exec_access r (fun _ => .done ⟨s, r.lower⟩) := by
  simp only [Profile.tree, selfJmp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  congr
  funext
  congr
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- The tree of `jmp l`: to the address of `l`. -/
theorem tree_jmp [Labels] (lb : Kraken.Label) (s : MachineData) (r : Std.Rco Int64) :
    Profile.tree (jmpInstr lb) s r = .require_exec_access r (fun _ => .done ⟨s, Kraken.label! lb⟩) := by
  simp only [Profile.tree, jmpInstr, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  congr
  funext
  congr
  apply Int64.toBitVec_inj.mp
  simp
  show _ = (Kraken.label! lb).toBitVec
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- **The guard.** `cmpl $1, 0(%rdi)`, with the count cell `v` at `rdi` and its four bytes in the
read spans, reaches the next instruction in a state that is the entry state but for the flags,
with `ZF` set exactly when `v = 1`. -/
theorem guard_step {ext : List (Kraken.Label × Int64)} {k : Nat}
    (hd : p[k]? = some (.instr guardInstr)) {rd wr : BitVec 64 → Prop} {t : MachineData}
    {v : Int32} {F : Mem 64 → Prop} (hm : t.dmem =⋆ RcCell t.regs.rdi.toBitVec v ⋆ F)
    (hrd : ∀ i < 4, rd (t.regs.rdi.toBitVec + .ofNat 64 i) ∨ wr (t.regs.rdi.toBitVec + .ofNat 64 i))
    {Q : MachineState → Prop}
    (h : ∀ s : MachineData, s.regs = t.regs → s.zmms = t.zmms → s.df = t.df → s.dmem = t.dmem →
      (s.status.zf = true ↔ v = 1) → Q ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    step1CWith ext rd wr p.toExecutable ⟨t, p.toExecutable.addrOf k⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree ext hd]
  simp only [Profile.tree, guardInstr, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, checked_exec]
  letI : Labels := p.toExecutable.labelsWith ext
  have ha : effAddr ⟨some (.reg .rdi), none, .int64 0⟩ t
      ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ = t.regs.rdi.toBitVec := by
    rw [effAddr_base]; simp; rfl
  have hl := Mem.loadInt_sep _ _ 4 _ _ hm (Int.toBytes_length 4 _) (by decide)
  change Checked rd wr Q (t.load (effAddr _ t _) .W32 _)
  rw [ha, checked_load hl]
  refine ⟨hrd, h _ rfl rfl rfl rfl ?_⟩
  have hv : (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt))) = v.toBitVec :=
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl v.toBitVec
  simp only [Width.bits] at hv ⊢
  rw [hv]
  simp only [StatusFlags.from_result, ConstExpr.interp!, beq_iff_eq]
  rw [show (v.toBitVec - BitVec.truncate 32 (Int64.toBitVec 1) = BitVec.zero 32) ↔
      v.toBitVec = 1#32 from
    ⟨fun h => by rw [← BitVec.sub_add_cancel v.toBitVec 1#32]; exact (congrArg (· + 1#32) h).trans rfl,
     fun h => by rw [h]; rfl⟩]
  exact ⟨fun h => Int32.toBitVec_inj.mp h, fun h => h ▸ rfl⟩

/-- A conditional jump `jcc cc lb` to a label of the program, at index `j`: no data request, and
to the label if the condition holds, else to the next instruction. -/
theorem jcc_step {ext : List (Kraken.Label × Int64)} {k j : Nat} {cc : CondCode}
    {lb : Kraken.Label} (hd : p[k]? = some (.instr (.regular .W64 .W64 (.jcc cc lb))))
    (hj : p.findIdx? (·.isLabel lb) = some j) {rd wr : BitVec 64 → Prop} {s : MachineData}
    {Q : MachineState → Prop} (h1 : cc.interp s.status = true → Q ⟨s, p.toExecutable.addrOf j⟩)
    (h2 : cc.interp s.status = false → Q ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    step1CWith ext rd wr p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree ext hd]
  have hl : @Kraken.Labels.label! (p.toExecutable.labelsWith ext) lb = p.toExecutable.addrOf j :=
    Kraken.Labels.label!_of_label? (Kraken.label?_labelsWith_eq_some_addrOf hj ext)
  simp only [Profile.tree, Instr.interp, Operation.interp, checked_exec, hl]
  cases hc : cc.interp s.status
  · exact h2 hc
  · exact h1 hc

/-- The jump to the external label `F`, which the program does not define, bound first in the
external labels: no data request, to its bound address `fb`. -/
theorem jmpExt_step {F : Kraken.Label} {fb : Int64} {ext : List (Kraken.Label × Int64)} {k : Nat}
    (hd : p[k]? = some (.instr (jmpInstr F))) (hF : p.findIdx? (·.isLabel F) = none)
    {rd wr : BitVec 64 → Prop} {s : MachineData} {Q : MachineState → Prop} (h : Q ⟨s, fb⟩) :
    step1CWith ((F, fb) :: ext) rd wr p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree _ hd]
  letI : Labels := p.toExecutable.labelsWith ((F, fb) :: ext)
  rw [tree_jmp, checked_exec, checked_done,
    Kraken.label!_labelsWith_of_lookup (a := fb) hF (by simp [List.lookup])]
  exact h

/-- **The gate.** `cmpb $0, flag(%rip)`, with `flag` bound outside the program at `fa`, a byte of
data memory in the read spans: to the next instruction, in a state that is the state before but
for the flags, with `ZF` set exactly when the byte is 0. -/
theorem gate_step {ext : List (Kraken.Label × Int64)} {k : Nat} {flag : Kraken.Label}
    (hd : p[k]? = some (.instr (Profile.gateInstr flag)))
    (hF : p.findIdx? (·.isLabel flag) = none) {fa : Int64} (hext : ext.lookup flag = some fa)
    {rd wr : BitVec 64 → Prop} {s : MachineData} {b : UInt8}
    (hb : s.dmem[fa.toBitVec]? = some b) (hrd : rd fa.toBitVec ∨ wr fa.toBitVec)
    {Q : MachineState → Prop}
    (h : ∀ s' : MachineData, s'.regs = s.regs → s'.zmms = s.zmms → s'.df = s.df →
      s'.dmem = s.dmem → (s'.status.zf = true ↔ b = 0) →
      Q ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    step1CWith ext rd wr p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree ext hd]
  simp only [Profile.tree, Profile.gateInstr, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, checked_exec]
  letI : Labels := p.toExecutable.labelsWith ext
  have hl : Kraken.Labels.label! flag = fa := Kraken.label!_labelsWith_of_lookup hF hext
  have ha : effAddr ⟨some .rip, none, .sub (.label flag) .after_current_instruction⟩ s
      ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ = fa.toBitVec := by
    simp only [effAddr, AddrExpr.interp, ConstExpr.interp!, hl, Width.bits, BitVec.setWidth_eq]
    rw [BitVec.ofInt_add, BitVec.ofInt_add, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt,
      ← Int64.toInt_toBitVec, BitVec.ofInt_toInt, Int64.toBitVec_sub]
    simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hlo : Mem.loadInt s.dmem fa.toBitVec 1 = some (Int.ofBytes [b]) := by
    simp [Mem.loadInt, Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?, hb]
  change Checked rd wr Q (s.load (effAddr _ s _) .W8 _)
  rw [ha, checked_load hlo]
  refine ⟨fun i hi => ?_, h _ rfl rfl rfl rfl ?_⟩
  · obtain rfl : i = 0 := by simpa [Width.bytes] using hi
    simpa using hrd
  · simp only [StatusFlags.from_result, ConstExpr.interp!, beq_iff_eq]
    have e : BitVec.ofInt Width.W8.bits (Int.ofBytes [b]) = b.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [Int.ofBytes, Width.bits]
    rw [e, show BitVec.truncate Width.W8.bits (Int64.toBitVec 0) = 0#8 from rfl, BitVec.sub_zero]
    exact ⟨fun h => UInt8.toBitVec_inj.mp h, fun h => h ▸ rfl⟩

/-- The `ret` at index `k`, from a state whose memory holds the return cell at `rsp`, with the
eight bytes of the slot in the read spans: to `ra`, with `rsp + 8`. -/
theorem retWith_step {ext : List (Kraken.Label × Int64)} {k : Nat}
    (hd : p[k]? = some (.instr (.regular .W64 .W64 .ret))) {rd wr : BitVec 64 → Prop}
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hm : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R)
    (hrd : ∀ i < 8, rd (s.regs.rsp.toBitVec + .ofNat 64 i) ∨ wr (s.regs.rsp.toBitVec + .ofNat 64 i))
    {Q : MachineState → Prop}
    (h : Q ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩) :
    step1CWith ext rd wr p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree ext hd]
  letI : Labels := p.toExecutable.labelsWith ext
  exact (ret_checked R ra s _ hm).mpr ⟨hrd, h⟩

end

/-- A checked run with external labels is checked against larger spans. -/
theorem _root_.Eventually.checkedWith_mono {ext : List (Kraken.Label × Int64)}
    {rd wr rd' wr' : BitVec 64 → Prop} {e : Executable} (hrd : ∀ a, rd a → rd' a)
    (hwr : ∀ a, wr a → wr' a) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1CWith ext rd wr e) Q s) : Eventually (step1CWith ext rd' wr' e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid (Checked.mono hrd hwr (fun _ h => h) hstep) ih

/-- A checked run with fixed spans is checked against spans that depend on the state, if those
contain the fixed spans at every state. -/
theorem _root_.Eventually.checkedSWith_of {ext : List (Kraken.Label × Int64)}
    {rd wr : BitVec 64 → Prop} {sp : MachineData → Spans} {e : Executable}
    (hrd : ∀ s a, rd a → (sp s).1 a) (hwr : ∀ s a, wr a → (sp s).2 a) {Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (step1CWith ext rd wr e) Q s) :
    Eventually (step1CSWith ext sp e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih =>
    exact .step s mid (Checked.mono (hrd s.data) (hwr s.data) (fun _ h => h) hstep) ih

/-- Memory that agrees outside a span agrees outside a larger one. -/
theorem Outside.mono {A B : BitVec 64 → Prop} (hAB : ∀ a, A a → B a) {m m' : Mem 64}
    (h : Outside A m m') : Outside B m m' := fun a ha => h a fun hA => ha (hAB a hA)

/-! ### The bridge -/

section bridge

/-- `takeWhile` of a list with one entry replaced by an entry with the same key, the key not `a`. -/
theorem takeWhile_set_of_ne {α : Type _} (f : α → Int64) (a : Int64) :
    ∀ (w : List α) (j : Nat) (y : α), (∀ x ∈ w[j]?, f y = f x ∧ f x ≠ a) →
      (w.set j y).takeWhile (f · = a) = w.takeWhile (f · = a)
  | [], _, _, _ => rfl
  | x :: w, 0, y, h => by
    obtain ⟨h1, h2⟩ := h x rfl
    simp [h1, h2]
  | x :: w, j + 1, y, h => by
    simp only [List.set_cons_succ, List.takeWhile_cons]
    split
    · rw [takeWhile_set_of_ne f a w j y (by simpa using h)]
    · rfl

/-- `dropWhile` then `takeWhile` of a list with one entry replaced by an entry with the same key,
the key not `a`. -/
theorem dropTakeWhile_set_of_ne {α : Type _} (f : α → Int64) (a : Int64) :
    ∀ (w : List α) (j : Nat) (y : α), (∀ x ∈ w[j]?, f y = f x ∧ f x ≠ a) →
      ((w.set j y).dropWhile (f · ≠ a)).takeWhile (f · = a) =
        (w.dropWhile (f · ≠ a)).takeWhile (f · = a)
  | [], _, _, _ => rfl
  | x :: w, 0, y, h => by
    obtain ⟨h1, h2⟩ := h x rfl
    simp [h1, h2]
  | x :: w, j + 1, y, h => by
    have h' : ∀ x ∈ w[j]?, f y = f x ∧ f x ≠ a := by simpa using h
    simp only [List.set_cons_succ, List.dropWhile_cons]
    split
    · exact dropTakeWhile_set_of_ne f a w j y h'
    · simp only [List.takeWhile_cons]
      split
      · rw [takeWhile_set_of_ne f a w j y h']
      · rfl

/-- `findSome?` of a list with one entry replaced by an entry with the same image. -/
theorem findSome?_set_of_eq {α β : Type _} (f : α → Option β) :
    ∀ (w : List α) (j : Nat) (y : α), (∀ x ∈ w[j]?, f y = f x) →
      (w.set j y).findSome? f = w.findSome? f
  | [], _, _, _ => rfl
  | x :: w, 0, y, h => by simp [List.findSome?_cons, h x rfl]
  | x :: w, j + 1, y, h => by
    simp only [List.set_cons_succ, List.findSome?_cons]
    rw [findSome?_set_of_eq f w j y (by simpa using h)]

/-- `filterMap` of a list with one entry, which has no image, replaced by one with no image. -/
theorem filterMap_set_of_none {α β : Type _} (f : α → Option β) :
    ∀ (w : List α) (j : Nat) (y : α), f y = none → (∀ x ∈ w[j]?, f x = none) →
      (w.set j y).filterMap f = w.filterMap f
  | [], _, _, _, _ => rfl
  | x :: w, 0, y, hy, h => by simp [hy, h x rfl]
  | x :: w, j + 1, y, hy, h => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    rw [filterMap_set_of_none f w j y hy (by simpa using h)]

/-- A list with the entry at `j` replaced by one with the same image has the same image. -/
theorem map_set_of_eq {α β : Type _} (g : α → β) :
    ∀ (w : List α) (j : Nat) (y : α), (∀ x ∈ w[j]?, g y = g x) → (w.set j y).map g = w.map g
  | [], _, _, _ => rfl
  | x :: w, 0, y, h => by simp [h x rfl]
  | x :: w, j + 1, y, h => by
    simp only [List.set_cons_succ, List.map_cons]
    rw [map_set_of_eq g w j y (by simpa using h)]

theorem labels_set_instr {p : Program} {j : Nat} {i i' : Instr} (hj : p[j]? = some (.instr i)) :
    Kraken.Program.labels (p.set j (.instr i')) = Kraken.Program.labels p := by
  simp only [Kraken.Program.labels]
  refine filterMap_set_of_none _ _ _ _ rfl ?_
  intro x hx
  rw [hj] at hx
  obtain rfl := Option.some.inj hx.symm
  rfl

/-- `findIdx?` of a list with the entry at `j` replaced by one with the same image. -/
theorem findIdx?_set_of_eq {α : Type _} (f : α → Bool) :
    ∀ (w : List α) (j : Nat) (y : α), (∀ x ∈ w[j]?, f y = f x) →
      (w.set j y).findIdx? f = w.findIdx? f
  | [], _, _, _ => rfl
  | x :: w, 0, y, h => by simp [List.findIdx?_cons, h x rfl]
  | x :: w, j + 1, y, h => by
    simp only [List.set_cons_succ, List.findIdx?_cons]
    rw [findIdx?_set_of_eq f w j y (by simpa using h)]

theorem findIdx?_set_instr {p : Program} {j : Nat} {i i' : Instr} (hj : p[j]? = some (.instr i))
    {lb : Kraken.Label} :
    (p.set j (.instr i')).findIdx? (·.isLabel lb) = p.findIdx? (·.isLabel lb) :=
  findIdx?_set_of_eq _ p j _ fun x hx => by rw [hj] at hx; cases hx; rfl

variable {Instr Const : Type}

/-- An executable with one directive replaced by one of the same size: the same addresses. -/
theorem Executable.addrOf_set (e : Kraken.Executable Instr Const) {j : Nat}
    {c c' : Kraken.Sized (Kraken.Directive Instr Const)} (hc : e.program[j]? = some c)
    (hs : c'.size = c.size) (n : Nat) :
    Kraken.Executable.addrOf { e with program := e.program.set j c' } n = e.addrOf n := by
  have hlt : j < e.program.length := (List.getElem?_eq_some_iff.mp hc).1
  have hm : (e.program.set j c').map (·.size) = e.program.map (·.size) := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map, List.getElem?_set]
    split
    · next h => subst h; simp [hs, hlt, (List.getElem?_eq_some_iff.mp hc).2]
    · rfl
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, List.map_take]
  rw [hm]

theorem Executable.withAddresses_set (e : Kraken.Executable Instr Const) {j : Nat}
    {c c' : Kraken.Sized (Kraken.Directive Instr Const)} (hc : e.program[j]? = some c)
    (hs : c'.size = c.size) :
    Kraken.Executable.withAddresses { e with program := e.program.set j c' } =
      e.withAddresses.set j { c' with addr := e.addrOf j } := by
  have hlt : j < e.program.length := (List.getElem?_eq_some_iff.mp hc).1
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set, Kraken.Executable.getElem?_withAddresses_eq,
    Kraken.Executable.getElem?_withAddresses_eq, List.getElem?_set]
  simp only [Executable.addrOf_set e hc hs]
  have hw : e.withAddresses.length = e.program.length := by
    simpa using congrArg List.length (Kraken.Executable.withAddresses_map_snd e.program e.startAddr)
  by_cases hk : j = k
  · subst hk
    simp [hlt, hw]
  · simp [hk]

/-- Replacing a directive by one of the same size changes nothing at the other addresses. -/
theorem Executable.directivesAtAddress_set (e : Kraken.Executable Instr Const) {j : Nat}
    {c c' : Kraken.Sized (Kraken.Directive Instr Const)} (hc : e.program[j]? = some c)
    (hs : c'.size = c.size) {a : Int64} (ha : a ≠ e.addrOf j) :
    Kraken.Executable.directivesAtAddress { e with program := e.program.set j c' } a =
      e.directivesAtAddress a := by
  simp only [Kraken.Executable.directivesAtAddress, Executable.withAddresses_set e hc hs]
  congr 1
  refine dropTakeWhile_set_of_ne
    (fun x : Kraken.Addressable (Kraken.Directive Instr Const) => x.addr) a _ _ _ ?_
  intro x hx
  rw [Kraken.Executable.getElem?_withAddresses_eq, hc] at hx
  obtain rfl := Option.some.inj hx.symm
  exact ⟨rfl, Ne.symm ha⟩

/-- Replacing an instruction by an instruction keeps the labels. -/
theorem Executable.labels_set (e : Kraken.Executable Instr Const) {j : Nat}
    {c c' : Kraken.Sized (Kraken.Directive Instr Const)} (hc : e.program[j]? = some c)
    (hs : c'.size = c.size) (hl : ∀ l, c'.directive.isLabel l = c.directive.isLabel l) :
    Kraken.Executable.labels { e with program := e.program.set j c' } = e.labels := by
  simp only [Kraken.Executable.labels, Executable.withAddresses_set e hc hs]
  congr 1
  funext l
  apply findSome?_set_of_eq
  intro x hx
  rw [Kraken.Executable.getElem?_withAddresses_eq, hc] at hx
  obtain rfl := Option.some.inj hx.symm
  rw [hl]

end bridge

section setLayout
variable {p : Program} [l : WellFormedLayout p] {j : Nat} {i : Instr}

/-- The layout of `p` for `p` with the instruction at `j` replaced: the same start and sizes. The
replacement must have the size of the original instruction in the binary, which the image check
does not see; it is only a proof device for the run of `p` (`bridge`). -/
@[instance_reducible]
def setLayout (p : Program) [l : WellFormedLayout p] (j : Nat) (i' : Instr) (i : Instr)
    (hj : p[j]? = some (.instr i)) : WellFormedLayout (p.set j (.instr i')) :=
  let L : Kraken.Layout (p.set j (.instr i')) :=
    { start := l.start, instrSize := l.instrSize, instrSize_pos := l.instrSize_pos }
  have hsz : ∀ k, L.size k = l.size k := by
    intro k
    by_cases hk : j = k
    · subst hk
      obtain ⟨hlt, hpj⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [Kraken.Layout.size, List.getElem?_set, hlt, hpj, ite_true, List.getElem?_eq_getElem hlt]
      rfl
    · simp only [Kraken.Layout.size, List.getElem?_set, hk, ite_false]
      rfl
  have hlab : Kraken.Program.labels (p.set j (.instr i')) = Kraken.Program.labels p := by
    simp only [Kraken.Program.labels]
    refine filterMap_set_of_none _ _ _ _ rfl ?_
    intro x hx
    rw [hj] at hx
    obtain rfl := Option.some.inj hx.symm
    rfl
  { L with
    no_overflow := by
      have hm : (p.set j (.instr i')).mapIdx (fun k _ => L.size k) =
          p.mapIdx (fun k _ => l.size k) := by
        apply List.ext_getElem?
        intro k
        simp only [List.getElem?_mapIdx, List.getElem?_set, hsz]
        by_cases hk : j = k
        · subst hk; simp [(List.getElem?_eq_some_iff.mp hj).1]
        · simp [hk]
      have := l.no_overflow
      simp only [Kraken.Program.size] at this ⊢
      exact hm ▸ this
    unique_labels := hlab ▸ l.unique_labels }

theorem setLayout_size (i' : Instr) (hj : p[j]? = some (.instr i)) (k : Nat) :
    (setLayout p j i' i hj).size k = l.size k := by
  by_cases hk : j = k
  · subst hk
    obtain ⟨hlt, hpj⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [Kraken.Layout.size, List.getElem?_set, hlt, hpj, ite_true, List.getElem?_eq_getElem hlt]
    rfl
  · simp only [Kraken.Layout.size, List.getElem?_set, hk, ite_false]
    rfl

/-- The executable of the replaced program, in the layout of `p`: that of `p` with the
directive at `j` replaced, at the same size. -/
theorem setLayout_apply (i' : Instr) (hj : p[j]? = some (.instr i)) :
    Kraken.Layout.apply (p.set j (.instr i')) (setLayout p j i' i hj).toLayout =
      { p.toExecutable with
        program := p.toExecutable.program.set j ⟨.instr i', l.size j⟩ } := by
  simp only [Kraken.Layout.apply]
  congr 1
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_mapIdx, List.getElem?_set, setLayout_size, List.length_mapIdx]
  by_cases hk : j = k
  · subst hk; simp
  · simp [hk]

/-- The step of the replaced program, away from the replaced instruction, is the step of `p` with
the external labels `ext` bound, when every label the replaced program uses is one of `p`. -/
theorem step_setLayout (i' : Instr) (hj : p[j]? = some (.instr i))
    (hcl : Program.usedLabels (p.set j (.instr i')) ⊆ Kraken.Program.labels p)
    (ext : List (Kraken.Label × Int64)) {s : MachineState}
    (hs : s.pc ≠ p.toExecutable.addrOf j) :
    Executable.step (Kraken.Layout.apply (p.set j (.instr i')) (setLayout p j i' i hj).toLayout)
        s .done = Executable.stepWith ext p.toExecutable s .done := by
  have hc : p.toExecutable.program[j]? = some ⟨.instr i, l.size j⟩ := by
    rw [Kraken.Layout.apply_getElem?, hj]; rfl
  have hsz : (⟨.instr i', l.size j⟩ : Kraken.Sized Directive).size = (⟨.instr i, l.size j⟩ : Kraken.Sized Directive).size := rfl
  have hds := Executable.directivesAtAddress_set p.toExecutable hc hsz hs
  have hlab := Executable.labels_set p.toExecutable hc hsz (fun _ => rfl)
  have hmem : ∀ c ∈ (Kraken.Layout.apply (p.set j (.instr i'))
      (setLayout p j i' i hj).toLayout).directivesAtAddress s.pc,
      ∀ lb ∈ Directive.usedLabels c.directive, lb ∈ Kraken.Program.labels p := by
    intro c hc lb hlb
    letI : Kraken.Layout (p.set j (.instr i')) := (setLayout p j i' i hj).toLayout
    obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress _ hc
    exact hcl (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hlb⟩)
  unfold Executable.step Executable.stepWith
  dsimp only
  rw [Directives.interp_mono (L₂ := p.toExecutable.labelsWith ext) (S := (· ∈ Kraken.Program.labels p)) ?_ _ hmem]
  · rw [setLayout_apply i' hj, hds]
  · intro lb hlb
    rw [setLayout_apply i' hj, hlab]
    have := Kraken.label?_isSome_of_mem (p := p) hlb
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp this
    change (match (Kraken.Executable.labels p.toExecutable).label? lb with
        | some a => a | none => Kraken.unresolvedLabel lb) =
      (match ((Kraken.Executable.labels p.toExecutable).label? lb).or (ext.lookup lb) with
        | some a => a | none => Kraken.unresolvedLabel lb)
    rw [ha, Option.some_or]

/-- The step of the replaced program, away from the replaced instruction, with the external
labels `ext` bound, is the step of `p` with them bound. -/
theorem stepWith_setLayout (i' : Instr) (hj : p[j]? = some (.instr i))
    (ext : List (Kraken.Label × Int64)) {s : MachineState}
    (hs : s.pc ≠ p.toExecutable.addrOf j) :
    Executable.stepWith ext
        (Kraken.Layout.apply (p.set j (.instr i')) (setLayout p j i' i hj).toLayout) s .done =
      Executable.stepWith ext p.toExecutable s .done := by
  have hc : p.toExecutable.program[j]? = some ⟨.instr i, l.size j⟩ := by
    rw [Kraken.Layout.apply_getElem?, hj]; rfl
  have hsz : (⟨.instr i', l.size j⟩ : Kraken.Sized Directive).size =
      (⟨.instr i, l.size j⟩ : Kraken.Sized Directive).size := rfl
  have hds := Executable.directivesAtAddress_set p.toExecutable hc hsz hs
  have hlab := Executable.labels_set p.toExecutable hc hsz (fun _ => rfl)
  unfold Executable.stepWith Kraken.Executable.labelsWith
  rw [setLayout_apply i' hj, hds, hlab]

/-- In the replaced program, `jmp L` at `j`, with `L` at the address of `j`, is a self-loop. -/
theorem step1C_setLayout_loop {lb : Kraken.Label} {m : Nat}
    (hj : p[j]? = some (.instr i)) (hm : p.findIdx? (·.isLabel lb) = some m)
    (hmj : p.toExecutable.addrOf m = p.toExecutable.addrOf j) {rd wr : BitVec 64 → Prop}
    {d : MachineData} {M : MachineState → Prop}
    (h : step1C rd wr (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout) ⟨d, p.toExecutable.addrOf j⟩ M) :
    M ⟨d, p.toExecutable.addrOf j⟩ := by
  have hc : p.toExecutable.program[j]? = some ⟨.instr i, l.size j⟩ := by
    rw [Kraken.Layout.apply_getElem?, hj]; rfl
  have hsz : (⟨.instr (jmpInstr lb), l.size j⟩ : Kraken.Sized Directive).size =
      (⟨.instr i, l.size j⟩ : Kraken.Sized Directive).size := rfl
  have hA := setLayout_apply (jmpInstr lb) hj
  have haddr : (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout).addrOf j = p.toExecutable.addrOf j := by
    rw [hA]; exact Executable.addrOf_set _ hc hsz j
  have hd : (p.set j (.instr (jmpInstr lb)))[j]? = some (.instr (jmpInstr lb)) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hj).1
  have hlab : @Kraken.Labels.label! ((Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout).labelsWith []) lb = p.toExecutable.addrOf j := by
    rw [Kraken.Executable.labelsWith_nil, hA, Executable.labels_set _ hc hsz (fun _ => rfl), ← hmj]
    exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hm)
  unfold step1C at h
  unfold Executable.step at h
  rw [← Kraken.Executable.labelsWith_nil] at h
  change Checked rd wr M (Executable.stepWith [] _ ⟨d, p.toExecutable.addrOf j⟩ .done) at h
  rw [← haddr, @stepWith_eq_tree _ (setLayout p j (jmpInstr lb) i hj) [] _ _ hd] at h
  letI : Labels := (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
    (setLayout p j (jmpInstr lb) i hj).toLayout).labelsWith []
  rw [tree_jmp, checked_exec, checked_done, hlab] at h
  exact h

/-- **The bridge.** A checked run of the replaced program, with `jmp lb` at `j` and `lb` at the
address of `j`, is a checked run of `p` with any external labels `ext`, to the same
postcondition: away from `j` the steps agree (`step_setLayout`), and at `j` the replaced program
loops, so its run is already done there. -/
theorem bridge {lb : Kraken.Label} {m : Nat} (ext : List (Kraken.Label × Int64))
    (hj : p[j]? = some (.instr i)) (hm : p.findIdx? (·.isLabel lb) = some m)
    (hmj : p.toExecutable.addrOf m = p.toExecutable.addrOf j)
    (hcl : Program.usedLabels (p.set j (.instr (jmpInstr lb))) ⊆ Kraken.Program.labels p)
    {rd wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1C rd wr (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout)) Q st) :
    Eventually (step1CWith ext rd wr p.toExecutable) Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih =>
    by_cases hpc : s.pc = p.toExecutable.addrOf j
    · obtain ⟨d, pc⟩ := s
      dsimp only at hpc
      subst hpc
      exact ih _ (step1C_setLayout_loop hj hm hmj hstep)
    · refine .step s mid ?_ ih
      unfold step1CWith
      rw [← step_setLayout _ hj hcl ext hpc]
      exact hstep

/-- In the replaced program, `jmp .` at `j` is a self-loop. -/
theorem step1C_setLayout_self (hj : p[j]? = some (.instr i)) {rd wr : BitVec 64 → Prop}
    {d : MachineData} {M : MachineState → Prop}
    (h : step1C rd wr (Kraken.Layout.apply (p.set j (.instr selfJmp))
      (setLayout p j selfJmp i hj).toLayout) ⟨d, p.toExecutable.addrOf j⟩ M) :
    M ⟨d, p.toExecutable.addrOf j⟩ := by
  have hc : p.toExecutable.program[j]? = some ⟨.instr i, l.size j⟩ := by
    rw [Kraken.Layout.apply_getElem?, hj]; rfl
  have hsz : (⟨.instr selfJmp, l.size j⟩ : Kraken.Sized Directive).size =
      (⟨.instr i, l.size j⟩ : Kraken.Sized Directive).size := rfl
  have haddr : (Kraken.Layout.apply (p.set j (.instr selfJmp))
      (setLayout p j selfJmp i hj).toLayout).addrOf j = p.toExecutable.addrOf j := by
    rw [setLayout_apply selfJmp hj]; exact Executable.addrOf_set _ hc hsz j
  have hd : (p.set j (.instr selfJmp))[j]? = some (.instr selfJmp) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hj).1
  unfold step1C at h
  unfold Executable.step at h
  rw [← Kraken.Executable.labelsWith_nil] at h
  change Checked rd wr M (Executable.stepWith [] _ ⟨d, p.toExecutable.addrOf j⟩ .done) at h
  rw [← haddr, @stepWith_eq_tree _ (setLayout p j selfJmp i hj) [] _ _ hd] at h
  letI : Labels := (Kraken.Layout.apply (p.set j (.instr selfJmp))
    (setLayout p j selfJmp i hj).toLayout).labelsWith []
  rw [tree_selfJmp, checked_exec, checked_done] at h
  simpa only [haddr] using h

/-- `step1C_setLayout_loop`, with the external labels `ext` bound in both programs. -/
theorem step1CWith_setLayout_loop {lb : Kraken.Label} {m : Nat} (ext : List (Kraken.Label × Int64))
    (hj : p[j]? = some (.instr i)) (hm : p.findIdx? (·.isLabel lb) = some m)
    (hmj : p.toExecutable.addrOf m = p.toExecutable.addrOf j) {rd wr : BitVec 64 → Prop}
    {d : MachineData} {M : MachineState → Prop}
    (h : step1CWith ext rd wr (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout) ⟨d, p.toExecutable.addrOf j⟩ M) :
    M ⟨d, p.toExecutable.addrOf j⟩ := by
  have hc : p.toExecutable.program[j]? = some ⟨.instr i, l.size j⟩ := by
    rw [Kraken.Layout.apply_getElem?, hj]; rfl
  have hsz : (⟨.instr (jmpInstr lb), l.size j⟩ : Kraken.Sized Directive).size =
      (⟨.instr i, l.size j⟩ : Kraken.Sized Directive).size := rfl
  have hA := setLayout_apply (jmpInstr lb) hj
  have haddr : (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout).addrOf j = p.toExecutable.addrOf j := by
    rw [hA]; exact Executable.addrOf_set _ hc hsz j
  have hd : (p.set j (.instr (jmpInstr lb)))[j]? = some (.instr (jmpInstr lb)) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hj).1
  have hm' : (p.set j (.instr (jmpInstr lb))).findIdx? (·.isLabel lb) = some m := by
    rw [← hm]
    exact findIdx?_set_instr hj
  have hlab : @Kraken.Labels.label! ((Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout).labelsWith ext) lb =
      p.toExecutable.addrOf j := by
    rw [Kraken.Labels.label!_of_label?
      (@Kraken.label?_labelsWith_eq_some_addrOf _ _ _ (setLayout p j (jmpInstr lb) i hj).toLayout
        _ _ hm' ext), ← hmj]
    change (Kraken.Layout.apply _ (setLayout p j (jmpInstr lb) i hj).toLayout).addrOf m = _
    rw [hA]
    exact Executable.addrOf_set _ hc hsz m
  unfold step1CWith at h
  rw [← haddr, @stepWith_eq_tree _ (setLayout p j (jmpInstr lb) i hj) ext _ _ hd] at h
  letI : Labels := (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
    (setLayout p j (jmpInstr lb) i hj).toLayout).labelsWith ext
  rw [tree_jmp, checked_exec, checked_done, hlab] at h
  exact h

/-- **The bridge with external labels.** `bridge` for a run of the replaced program with the
external labels `ext` bound: it needs no closure, since both programs resolve labels alike. -/
theorem bridgeWith {lb : Kraken.Label} {m : Nat} (ext : List (Kraken.Label × Int64))
    (hj : p[j]? = some (.instr i)) (hm : p.findIdx? (·.isLabel lb) = some m)
    (hmj : p.toExecutable.addrOf m = p.toExecutable.addrOf j)
    {rd wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1CWith ext rd wr (Kraken.Layout.apply (p.set j (.instr (jmpInstr lb)))
      (setLayout p j (jmpInstr lb) i hj).toLayout)) Q st) :
    Eventually (step1CWith ext rd wr p.toExecutable) Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih =>
    by_cases hpc : s.pc = p.toExecutable.addrOf j
    · obtain ⟨d, pc⟩ := s
      dsimp only at hpc
      subst hpc
      exact ih _ (step1CWith_setLayout_loop ext hj hm hmj hstep)
    · refine .step s mid ?_ ih
      unfold step1CWith
      rw [← stepWith_setLayout _ hj ext hpc]
      exact hstep

/-- A checked run of `p` with `jmp .` at `g` is a checked run of `p` with any external labels
`ext`, if the replaced program names only labels of `p`: away from `g` the steps agree
(`step_setLayout`), and at `g` the replaced program loops. -/
theorem bridgeSelf (ext : List (Kraken.Label × Int64)) (hj : p[j]? = some (.instr i))
    (hcl : Program.usedLabels (p.set j (.instr selfJmp)) ⊆ Kraken.Program.labels p)
    {rd wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1C rd wr (Kraken.Layout.apply (p.set j (.instr selfJmp))
      (setLayout p j selfJmp i hj).toLayout)) Q st) :
    Eventually (step1CWith ext rd wr p.toExecutable) Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih =>
    by_cases hpc : s.pc = p.toExecutable.addrOf j
    · obtain ⟨d, pc⟩ := s
      dsimp only at hpc
      subst hpc
      exact ih _ (step1C_setLayout_self hj hstep)
    · refine .step s mid ?_ ih
      unfold step1CWith
      rw [← step_setLayout _ hj hcl ext hpc]
      exact hstep

end setLayout

/-- **The bridge for a gated routine.** A checked run of `p` with the stub's jump at `j` made
`jmp lb`, `lb` at the address of `j`, and the gate at `g` made `jmp .`, is a checked run of `p`
with the external labels `ext`, which bind the gate's flag, if the twice replaced program names
only labels of `p`. The gate is the one directive that names the flag, so the blocks of the body
run in the closed program, and `jmp .` stands in for a gate that they never reach. -/
theorem bridgeGate {p : Program} [l : WellFormedLayout p] {j g : Nat} {i i₃ : Instr}
    {lb : Kraken.Label} {m : Nat} (ext : List (Kraken.Label × Int64))
    (hj : p[j]? = some (.instr i)) (hm : p.findIdx? (·.isLabel lb) = some m)
    (hmj : p.toExecutable.addrOf m = p.toExecutable.addrOf j)
    (hg : (p.set j (.instr (jmpInstr lb)))[g]? = some (.instr i₃))
    (hcl : Program.usedLabels ((p.set j (.instr (jmpInstr lb))).set g (.instr selfJmp)) ⊆
      Kraken.Program.labels p)
    {rd wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st : MachineState}
    (h : letI := setLayout p j (jmpInstr lb) i hj
      Eventually (step1C rd wr (Kraken.Layout.apply
        ((p.set j (.instr (jmpInstr lb))).set g (.instr selfJmp))
        (setLayout (p.set j (.instr (jmpInstr lb))) g selfJmp i₃ hg).toLayout)) Q st) :
    Eventually (step1CWith ext rd wr p.toExecutable) Q st := by
  letI := setLayout p j (jmpInstr lb) i hj
  have hcl' : Program.usedLabels ((p.set j (.instr (jmpInstr lb))).set g (.instr selfJmp)) ⊆
      Kraken.Program.labels (p.set j (.instr (jmpInstr lb))) := by
    rw [labels_set_instr hj]; exact hcl
  exact bridgeWith ext hj hm hmj (bridgeSelf ext hg hcl' h)

theorem setLayout_addrOf {p : Program} [l : WellFormedLayout p] {j : Nat} {i i' : Instr}
    (hj : p[j]? = some (.instr i)) (n : Nat) :
    (Kraken.Layout.apply (p.set j (.instr i')) (setLayout p j i' i hj).toLayout).addrOf n =
      p.toExecutable.addrOf n := by
  have hc : p.toExecutable.program[j]? = some ⟨.instr i, l.size j⟩ := by
    rw [Kraken.Layout.apply_getElem?, hj]; rfl
  rw [setLayout_apply i' hj]
  exact Executable.addrOf_set (c' := ⟨.instr i', l.size j⟩) _ hc rfl n

/-- A label takes no bytes: the next directive is at its address. -/
theorem addrOf_succ_label {p : Program} [l : WellFormedLayout p] {k : Nat} {lb : Kraken.Label}
    (hd : p[k]? = some (.label lb)) : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  rw [p.toExecutable.addrOf_succ (Profile.program_getElem? k hd), Profile.size_label hd]
  simp

/-! ### Memory facts for the exits -/

/-- A byte of a separating fact is in the memory. -/
theorem mem_of_sep_bytes {bs : List UInt8} {a : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ F) {i : Nat} (hi : i < bs.length) : a + .ofNat 64 i ∈ m := by
  obtain ⟨x, y, rfl, -, rfl, -⟩ := h
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact .inl ((_root_.mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩)

/-- The bytes of two separated facts are different addresses. -/
theorem sep_bytes_ne {bs cs : List UInt8} {a b : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ (Eq (cs.At b) ⋆ F)) {i j : Nat} (hi : i < bs.length)
    (hj : j < cs.length) : a + .ofNat 64 i ≠ b + .ofNat 64 j := by
  intro e
  obtain ⟨x, y, -, hd, rfl, hy⟩ := h
  have hx : a + .ofNat 64 i ∈ bs.At a := (_root_.mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩
  have hy' : a + .ofNat 64 i ∈ y := e ▸ mem_of_sep_bytes hy hj
  exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hx, hy'⟩)

/-- `SizeAt` in a part of the memory and the data in the memory are the object. -/
theorem SizeAt.byteArray_at {p : BitVec 64} {r : ByteArray} {m' m : Mem 64} (hs : SizeAt p r m')
    (hp : Part m' m)
    (hd : LeanObjectModel.BytesAt (memReader m) (p.toNat + LeanObjectModel.Layout.sarrayDataOff)
      r.data.toList) : ByteArray.At p r m :=
  LeanObjectModel.ValueAt.byteArray_ofView hs.1
    (fun i hi => memReader_part hp _ _ (hs.2 i hi)) hd

/-- The two sides of a separating conjunction are parts of the memory that share no address. -/
theorem sep_disj {P Q : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ Q) :
    ∃ x y, P x ∧ Q y ∧ Part x m ∧ Part y m ∧ ∀ k, k ∈ x → k ∉ y := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := h
  refine ⟨x, y, hx, hy, ⟨Q, x, y, hu, hd, rfl, hy⟩, ⟨P, ?_⟩, ?_⟩
  · rw [Std.ExtHashMap.sep_comm]; exact ⟨x, y, hu, hd, hx, rfl⟩
  · intro k hk hy'
    exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hy'⟩)

/-- An address of a part of the memory is in the memory. -/
theorem Part.mem {m' m : Mem 64} (hp : Part m' m) {k : BitVec 64} (h : k ∈ m') : k ∈ m := by
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at h ⊢
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  rw [hp.get? hb]; rfl

/-- A byte that `memReader` reads at `p + o + i` is in the memory. -/
theorem mem_of_memReader {m : Mem 64} {p : BitVec 64} {o i : Nat} {b : UInt8}
    (h : memReader m (p.toNat + o + i) = some b) :
    p + BitVec.ofNat 64 o + BitVec.ofNat 64 i ∈ m := by
  unfold memReader at h
  split at h
  · have e : BitVec.ofNat 64 (p.toNat + o + i) = p + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← e, h]
    rfl
  · cases h

/-- The bytes of `m_size` of `SizeAt` are in the memory. -/
theorem SizeAt.mem {p : BitVec 64} {r : ByteArray} {m : Mem 64} (h : SizeAt p r m)
    {a : BitVec 64} (ha : Region (p + 8) 8 a) : a ∈ m := by
  obtain ⟨i, hi, rfl⟩ := ha
  exact mem_of_memReader (o := 8) (h.2 i (by simpa [LeanObjectModel.leBytes_length] using hi))

/-- The bytes of `m_size` of a `ByteArray` are in the memory. -/
theorem _root_.ByteArray.At.mem_size {p : BitVec 64} {b : ByteArray} {m : Mem 64}
    (h : ByteArray.At p b m) {a : BitVec 64} (ha : Region (p + 8) 8 a) : a ∈ m := by
  obtain ⟨i, hi, rfl⟩ := ha
  exact mem_of_memReader (o := 8) (LeanObjectModel.ValueAt.byteArray_size h i
    (by simpa [LeanObjectModel.leBytes_length] using hi))

/-- The bytes of the data of a `ByteArray` are in the memory. -/
theorem _root_.ByteArray.At.mem_data {p : BitVec 64} {b : ByteArray} {m : Mem 64}
    (h : ByteArray.At p b m) {a : BitVec 64} (ha : Region (p + 24) b.size a) : a ∈ m := by
  obtain ⟨i, hi, rfl⟩ := ha
  exact mem_of_memReader (o := 24) (LeanObjectModel.ValueAt.byteArray_bytes h i (by simpa using hi))

theorem memReader_outside {W : BitVec 64 → Prop} {m m' : Mem 64} (ho : Outside W m m') {a : Nat}
    (ha : ¬ W (BitVec.ofNat 64 a)) : memReader m' a = memReader m a := by
  simp only [memReader, ho _ ha]

/-- A `ByteArray` survives writes outside `m_size` and its data. -/
theorem _root_.ByteArray.At.outside {W : BitVec 64 → Prop} {p : BitVec 64} {b : ByteArray}
    {m m' : Mem 64} (h : ByteArray.At p b m) (ho : Outside W m m')
    (hW : ∀ a, Region (p + 8) 8 a ∨ Region (p + 24) b.size a → ¬ W a) : ByteArray.At p b m' := by
  refine LeanObjectModel.ValueAt.byteArray_ofView (LeanObjectModel.ValueAt.byteArray_addr h)
    (fun i hi => ?_) (fun i hi => ?_)
  · rw [memReader_outside ho, LeanObjectModel.ValueAt.byteArray_size h i hi]
    refine hW _ (.inl ⟨i, by simpa [LeanObjectModel.leBytes_length] using hi, ?_⟩)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, LeanObjectModel.Layout.offSize]
    lia
  · rw [memReader_outside ho, LeanObjectModel.ValueAt.byteArray_bytes h i hi]
    refine hW _ (.inr ⟨i, by simpa using hi, ?_⟩)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, LeanObjectModel.Layout.sarrayDataOff]
    lia

/-! ### No later step touches the count -/

section
variable {d : Nat} {t : MachineData} {g : Int32 × ByteArray} {Q : MachineState → Prop}

/-- A load that reads one of the count bytes, by any address, is not a checked body step. -/
theorem body_load_rc {s : MachineData} {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {i : Nat} (hi : i < w.bytes)
    (hrc : RcSpan t.regs.rdi.toBitVec (addr + .ofNat 64 i)) :
    ¬ Checked (bodySpans d t g).1 (bodySpans d t g).2 Q (s.load addr w ret) := by
  unfold MachineData.load
  rw [checked_require_read, bytes_toNat]
  rintro ⟨h, -⟩
  rcases h i hi with h | h
  · exact h.2 hrc
  · exact h.2 hrc

/-- A store that writes one of the count bytes, by any address, is not a checked body step. -/
theorem body_store_rc {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects} {i : Nat} (hi : i < w.bytes)
    (hrc : RcSpan t.regs.rdi.toBitVec (addr + .ofNat 64 i)) :
    ¬ Checked (bodySpans d t g).1 (bodySpans d t g).2 Q (s.store addr v ret) := by
  unfold MachineData.store
  rw [checked_require_write, bytes_toNat]
  rintro ⟨h, -⟩
  exact (h i hi).2 hrc

/-- **Only instruction 0 reads the count.** The guard, run again as a later step from a state
whose `rdi` is the entry's (a second read of the count, or a branch back to the guard), is not a
checked body step. -/
theorem guard_not_body {p : Program} [WellFormedLayout p] {ext : List (Kraken.Label × Int64)}
    {k : Nat} (hd : p[k]? = some (.instr guardInstr)) {s : MachineData}
    (hs : s.regs.rdi = t.regs.rdi) :
    ¬ step1CWith ext (bodySpans d t g).1 (bodySpans d t g).2 p.toExecutable
      ⟨s, p.toExecutable.addrOf k⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree ext hd]
  simp only [Profile.tree, guardInstr, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, checked_exec]
  letI : Labels := p.toExecutable.labelsWith ext
  have ha : effAddr ⟨some (.reg .rdi), none, .int64 0⟩ s
      ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩ = t.regs.rdi.toBitVec := by
    rw [effAddr_base]; simp; show s.regs.rdi.toBitVec = _; rw [hs]
  change ¬ Checked _ _ Q (s.load (effAddr _ s _) .W32 _)
  rw [ha]
  exact body_load_rc (i := 0) (by decide) ⟨0, by decide, rfl⟩

end

end AsmExtern
