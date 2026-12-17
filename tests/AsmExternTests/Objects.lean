/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import AsmExtern
import all Kraken.X64.Semantics
import all Kraken.Mem

/-! # Borrowed objects

* `sizeSum`, a routine with two borrowed `ByteArray` arguments that reads both size fields. Its
  precondition holds each object as a read-only fact about the same memory, so the two may be
  the same object: `Main` and `tests/objects` call it with an aliased pair. It is proved by
  `asm_exec`, and also by hand.
* Regressions for reads outside the footprint. Each of `readRc` (the
  reference count in the header), `readCross` (eight bytes from offset 12, across the end of
  `m_size`) and `readPast` (the first data byte of an empty array) passes the subset check, and
  no specification can be proved for it: from the entry state of
  `Implements.eventually_obj` its first load leaves the memory. `readPastF` is the same
  for a `FloatArray`: its first element.
* `xorBits`, a loop over the elements of a borrowed `FloatArray`, proved with a loop invariant.
  An element may be stored as any binary64 encoding of its value, so the routine canonicalizes
  NaN patterns before it combines them.
* `byteSize`, `length64` and `leadBytes` on a borrowed `String`: its byte count (`m_size - 1`),
  its number of characters (`m_length`), and the number of bytes that do not start with `10`,
  counted by a loop over the bytes. `readNul`, a read of the NUL after the bytes of a string that
  may be empty, cannot be proved.
* `byteAt`, the byte at an index of a `ByteArray` or `0` past the end, and `sizeXmm`, the size
  field read with an SSE load: loads from objects in `asm_exec`. `byteSize`, `length64`,
  `sizeSum` and `byteAt` are proved by `asm_exec`.
* `elemAt` and `elemXmm`, the element at an index of an `Array UInt64` or `0` past the end, read
  from its box with an integer or an SSE load, and `floatIn`, an SSE load at a scaled index of a
  `FloatArray`: scaled indices and boxes in `asm_exec`.
* The attribute's refusals of owned object arguments and of object results.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Objects

/-! ## An aliased pair -/

def sizeSum.prototype (a b : @& ByteArray) : UInt64 := a.size.toUInt64 + b.size.toUInt64

def sizeSumProg : Program := ⸨prog|
sizeSum:
  movq 8(%rdi), %rax
  movq 8(%rsi), %rcx
  addq %rcx, %rax
  ret
⸩

theorem size_of_bytes (n : Nat) (_hn : n < 2 ^ 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [ofBytes_toBytes]
  simp only [Int.take, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  lia

/-- `sizeSum` adds the two size fields. `asm_exec` reads each from its own `SysVObj.At` fact;
nothing relates the two pointers. -/
theorem sizeSum.spec : Implements sizeSumProg "sizeSum" sizeSum.prototype := by asm_exec

/-- The same, by hand: the steps `asm_exec` takes. -/
theorem sizeSum_spec_by_hand : Implements sizeSumProg "sizeSum" sizeSum.prototype := by
  refine Implements.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := SysVObj.Lawful.part ha0 hpart
  have hb := SysVObj.Lawful.part hb0 hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  obtain ⟨⟨-, -, hpa⟩, ⟨Ra, hsza⟩, -⟩ := SysVObj.Lawful.foot ha
  obtain ⟨⟨-, -, hpb⟩, ⟨Rb, hszb⟩, -⟩ := SysVObj.Lawful.foot hb
  have h_ret : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 0 (t.regs.rsp.toBitVec - 0#64) ⋆ (Consts sizeSumProg ⋆ R)) :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsza
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hszb
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
    exact Owned.intro h_ret (Int.toBytes_length _ _)
  · intro x hx y hy
    have hxa : x.data.toList = a0.data.toList := by rw [SysVObj.Lawful.unique hx ha]
    have hyb : y.data.toList = b0.data.toList := by rw [SysVObj.Lawful.unique hy hb]
    change Holds _ _
    rw [holds_uint64]
    have hla : a0.data.toList.length < 2 ^ 64 := by lia
    have hlb : b0.data.toList.length < 2 ^ 64 := by lia
    apply UInt64.toBitVec_inj.mp
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, size_of_bytes _ hla, size_of_bytes _ hlb]
    simp [sizeSum.prototype, ByteArray.size, ← Array.length_toList, hxa, hyb, BitVec.add_comm]
    rfl

theorem sizeSum_admits : Profile.admits sizeSumProg "sizeSum" = true := by decide +kernel

/-- The sum of the sizes of two byte arrays, which may be the same array. -/
@[asm_extern sizeSum.spec] def sizeSum := sizeSum.prototype

/-! ## Reads outside the footprint -/

theorem mapM_none {l : List (Option UInt8)} (h : none ∈ l) : l.mapM id = none := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · rfl
    · cases x <;> simp [ih h']

theorem loadInt_none {m : Mem 64} {a : BitVec 64} {n i : Nat} (hi : i < n)
    (h : m.get? (a + .ofNat 64 i) = none) : Mem.loadInt m a n = none := by
  unfold Mem.loadInt Mem.loadBytes
  rw [mapM_none]
  · rfl
  · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h⟩

theorem objEntryState_get?_none (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) (a : BitVec 64)
    (h1 : 2 ^ 33 ≤ a.toNat) (h2 : a.toNat < 2 ^ 33 + 8 ∨ 2 ^ 33 + 16 ≤ a.toNat) :
    (objEntryState p d k ra).dmem.get? a = none := by
  rw [Std.ExtHashMap.get?_eq_getElem?]
  refine Std.ExtHashMap.getElem?_eq_none fun ha => ?_
  simp only [objEntryState, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with ha | ha
  · have := entryState_lt p hl d k hd hk ra a ha
    lia
  · simp only [emptyObjMem, objAddr, mem_At_iff, Int.toBytes_length] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    bv_omega

/-- A byte outside the object memory `O`, below `2^33 + 2^32`, is not in the entry state. -/
theorem objEntryState_get?_none_of (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) {O : Mem 64} (a : BitVec 64)
    (h1 : 2 ^ 33 ≤ a.toNat) (hO : a ∉ O) :
    (objEntryState p d k ra O).dmem.get? a = none := by
  rw [Std.ExtHashMap.get?_eq_getElem?]
  refine Std.ExtHashMap.getElem?_eq_none fun ha => ?_
  simp only [objEntryState, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with ha | ha
  · have := entryState_lt p hl d k hd hk ra a ha
    lia
  · exact hO ha

/-- The first step of a routine whose label is its first directive and whose first instruction
follows, from the entry state of `Implements.eventually_obj` (with return address 0), for
an object type with a value `x0` whose footprint at `objAddr` is `O`. -/
theorem first_step {α β : Type} [SysVObj α] [SysVFn β] (x0 : α) {O : Mem 64}
    (hx0 : SysVObj.At objAddr x0 O) (hO : ObjMemAbove O) {prog : Program} {entry : Kraken.Label}
    {f : α → β} (h : Implements prog entry f) (hl : layoutOk prog = true)
    (hk : prog.findIdx? (·.isLabel entry) = some 0) (lb : Kraken.Label)
    (h0 : prog[0]? = some (.label lb)) {i : Instr} (h1 : prog[1]? = some (.instr i))
    (hpc : (@Kraken.Program.toExecutable _ _ prog (mkLayout prog hl).toLayout).addrOf 1 ≠ 0)
    (hpre : ∀ a m, SysVFn.Pre β a m := by intros; trivial) :
    letI := mkLayout prog hl
    ∃ mid, (@Profile.tree prog.toExecutable.labels i (objEntryState prog 0 0 0 O)
      ⟨prog.toExecutable.addrOf 1, prog.toExecutable.addrOf 2⟩).All mid := by
  letI := mkLayout prog hl
  obtain ⟨hm, hev⟩ := Implements.eventually_obj x0 hx0 hO h hl 0 hpre
  generalize hpc' : Option.get _ _ = pc at hev
  have : pc = prog.toExecutable.addrOf 1 := by
    rw [← hpc']
    simp only [Kraken.label?_eq_some_addrOf hk, Option.get_some]
    exact Profile.addrOf_eq_of_labels (Nat.le_succ 0) fun m h1 h2 => by
      obtain rfl : m = 0 := by lia
      exact ⟨lb, h0⟩
  subst this
  cases hev with
  | done _ hq => exact absurd hq.1 hpc
  | step _ mid hstep _ =>
    unfold step1 at hstep
    rw [Profile.step_eq_tree h1] at hstep
    exact ⟨mid, hstep⟩

/-- Reads the reference count, at offset 0 of the object. -/
def readRc : Program := ⸨prog|
readRc:
  movl (%rdi), %eax
  ret
⸩

/-- Reads eight bytes from offset 12: the last four bytes of `m_size` and the first four of
`m_capacity`. -/
def readCross : Program := ⸨prog|
readCross:
  movq 12(%rdi), %rax
  ret
⸩

/-- Reads the first data byte, which an empty array does not have. -/
def readPast : Program := ⸨prog|
readPast:
  movb 24(%rdi), %al
  ret
⸩

theorem readRc_admits : Profile.admits readRc "readRc" = true := by decide +kernel
theorem readCross_admits : Profile.admits readCross "readCross" = true := by decide +kernel
theorem readPast_admits : Profile.admits readPast "readPast" = true := by decide +kernel

theorem readRc_not (f : ByteArray → UInt32) : ¬ Implements readRc "readRc" f := by
  intro h
  obtain ⟨mid, hstep⟩ :=
    first_step ByteArray.empty byteArray_empty emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readRc (by decide)
  letI : Kraken.Labels := readRc.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| (%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readRc 0 0 0).dmem objAddr 4 = none :=
    loadInt_none (i := 0) (by lia)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

theorem readCross_not (f : ByteArray → UInt64) : ¬ Implements readCross "readCross" f := by
  intro h
  obtain ⟨mid, hstep⟩ :=
    first_step ByteArray.empty byteArray_empty emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readCross (by decide)
  letI : Kraken.Labels := readCross.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 12(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 12 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readCross 0 0 0).dmem (objAddr + 12) 8 = none :=
    loadInt_none (i := 4) (by lia)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

theorem readPast_not (f : ByteArray → UInt8) : ¬ Implements readPast "readPast" f := by
  intro h
  obtain ⟨mid, hstep⟩ :=
    first_step ByteArray.empty byteArray_empty emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readPast (by decide)
  letI : Kraken.Labels := readPast.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readPast 0 0 0).dmem (objAddr + 24) 1 = none :=
    loadInt_none (i := 0) (by lia)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

/-- Reads the first element of an empty `FloatArray`. -/
def readPastF : Program := ⸨prog|
readPastF:
  movq 24(%rdi), %rax
  ret
⸩

theorem readPastF_admits : Profile.admits readPastF "readPastF" = true := by decide +kernel

theorem readPastF_not (f : FloatArray → UInt64) :
    ¬ Implements readPastF "readPastF" f := by
  intro h
  obtain ⟨mid, hstep⟩ :=
    first_step (⟨#[]⟩ : FloatArray) floatArray_empty emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readPastF (by decide)
  letI : Kraken.Labels := readPastF.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readPastF 0 0 0).dmem (objAddr + 24) 8 = none :=
    loadInt_none (i := 0) (by lia)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

/-! ## A `FloatArray` -/

/-- The xor of the bit patterns (`Float.toBits`, so a NaN as `0x7ff8000000000000`) of the
elements. -/
def xorBits.prototype (a : @& FloatArray) : UInt64 := a.data.foldl (fun h x => h ^^^ x.toBits) 0

/-- Loads each element as eight bytes at `24 + 8 * i`, replaces a NaN pattern (exponent all ones,
mantissa nonzero, either sign) by the canonical `0x7ff8000000000000`, and xors it into `rax`. -/
def xorBits.prog : Program := ⸨prog|
xorBits:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
  movabsq $0x7fffffffffffffff, %r8
  movabsq $0x7ff0000000000000, %r10
  movabsq $0x7ff8000000000000, %r11
loop:
  cmpq %rcx, %rdx
  je done
  movq 24(%rdi,%rdx,8), %r9
  movq %r9, %rsi
  andq %r8, %rsi
  cmpq %r10, %rsi
  jbe keep
  movq %r11, %r9
keep:
  xorq %r9, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. At index `i = rdx` it either
leaves (when `i` is the size) or xors in `(Float.ofBits ws[i]).toBits`, the canonical bits of the
element stored as the word `ws[i]`. -/
theorem xorBits_loop_body [WellFormedLayout xorBits.prog] (s : MachineData) (ws : List UInt64)
    (i : Nat)
    {R0 : Mem 64 → Prop}
    (h : s.dmem =⋆ Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (s.regs.rdi.toBitVec + 24)) ⋆ R0)
    (hn : 8 * ws.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = ws.length) (hrdx : s.regs.rdx.toNat = i) (hi : i ≤ ws.length)
    (hr8 : s.regs.r8 = 0x7fffffffffffffff) (hr10 : s.regs.r10 = 0x7ff0000000000000)
    (hr11 : s.regs.r11 = 0x7ff8000000000000) :
    Eventually (step1 xorBits.prog.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.r11 = s.regs.r11 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = ws.length ∧ st.pc = xorBits.prog.toExecutable.addrOf 20 ∧
            st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < ws.length, st.pc = xorBits.prog.toExecutable.addrOf 7 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           st.data.regs.rax = s.regs.rax ^^^ (Float.ofBits ws[i]).toBits)))
      ⟨s, xorBits.prog.toExecutable.addrOf 7⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = ws.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by lia)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = ws.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      lia
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < ws.length := by lia
    have hm8 : BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) = s.regs.rdx.toBitVec * 8#64 := by
      apply BitVec.eq_of_toInt_eq
      simp [BitVec.toInt_mul]
    have e : s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24) = s.regs.rdx.toBitVec * 8#64 := by rw [hm8]; bv_omega
    have hidx : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat = 8 * i := by
      rw [e, BitVec.toNat_mul]
      have : s.regs.rdx.toBitVec.toNat = i := hrdx
      simp only [this, BitVec.toNat_ofNat]
      lia
    have hin' : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat + 8 ≤ (LeanFFI.wordBytes (ws.map UInt64.toNat)).length := by
      rw [hidx, LeanFFI.wordBytes_length, List.length_map]; lia
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExtern.FloatStep.consts_slice h (by rw [LeanFFI.wordBytes_length, List.length_map]; lia) hin'
    case h_len => exact AsmExtern.FloatStep.slice_length hin'
    kstep 4
    tactic =>
    have hb : BitVec.ofInt 64
        (Int.ofBytes (List.take 8 (List.drop (8 * i) (LeanFFI.wordBytes (ws.map UInt64.toNat))))) =
        ws[i].toBitVec := by
      rw [wordBytes_slice ws i hlt]
      apply BitVec.eq_of_toNat_eq
      rw [ofBytes_toBytes]
      have := ws[i].toNat_lt
      simp only [Int.take, BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
      lia
    split
    · rename_i hcf
      sym => kstep 3; tactic =>
      refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        .inr ⟨hlt, rfl, ?_, ?_⟩⟩
      · simp (config := { zetaDelta := true })
      · simp (config := { zetaDelta := true }) only [hidx, hb] at hcf ⊢
        simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr10] at hcf ⊢
        apply UInt64.toBitVec_inj.mp
        simp only [UInt64.toBitVec_xor, F64.toBits_ofBits, F64.canon, F64.isNaNBits]
        generalize ws[i].toBitVec = b at hcf ⊢
        simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          BitVec.zero_eq] at hcf
        simp only [show UInt64.toBitVec 9223372036854775807 = 0x7fffffffffffffff#64 from rfl,
          show UInt64.toBitVec 9218868437227405312 = 0x7ff0000000000000#64 from rfl] at hcf ⊢
        by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 <;>
          simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          | rfl
          | (exfalso; generalize b &&& 0x7fffffffffffffff#64 = a at hcf hn; bv_omega)
    · rename_i hcf
      sym => kstep 4; tactic =>
      refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        .inr ⟨hlt, rfl, ?_, ?_⟩⟩
      · simp (config := { zetaDelta := true })
      · simp (config := { zetaDelta := true }) only [hidx, hb] at hcf ⊢
        simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr10,
          hr11] at hcf ⊢
        apply UInt64.toBitVec_inj.mp
        simp only [UInt64.toBitVec_xor, F64.toBits_ofBits, F64.canon, F64.isNaNBits]
        generalize ws[i].toBitVec = b at hcf ⊢
        simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          BitVec.zero_eq] at hcf
        simp only [show UInt64.toBitVec 9223372036854775807 = 0x7fffffffffffffff#64 from rfl,
          show UInt64.toBitVec 9218868437227405312 = 0x7ff0000000000000#64 from rfl,
          show UInt64.toBitVec 9221120237041090560 = 0x7ff8000000000000#64 from rfl] at hcf ⊢
        by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 <;>
          simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          | rfl
          | (exfalso; generalize b &&& 0x7fffffffffffffff#64 = a at hcf hn; bv_omega)

/-- The xor of the bits of the first `i` elements: the loop invariant. -/
def xorTake (xs : List Float) (i : Nat) : UInt64 := (xs.take i).foldl (fun h x => h ^^^ x.toBits) 0

theorem xorTake_succ (xs : List Float) (i : Nat) (h : i < xs.length) :
    xorTake xs (i + 1) = xorTake xs i ^^^ xs[i].toBits := by
  simp only [xorTake, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The routine computes `xorBits.prototype`, with the invariant `rax = xorTake xs i`. The
elements are stored as words `ws` with `ws.map Float.ofBits = xs` (`SysVObj.Foot`), any NaN
encoding among them, and `(Float.ofBits w).toBits` is `F64.canon w`, which the routine computes. -/
theorem xorBits.spec : Implements xorBits.prog "xorBits" xorBits.prototype := by
  refine Implements.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := SysVObj.Lawful.part ha0 hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨ws, hws, R0, hdat⟩⟩ := SysVObj.Lawful.foot ha
  generalize hxs : a0.data.toList = xs at hpn hsz hws
  have hlen : xs.length = ws.length := by rw [← hws, List.length_map]
  have hn : 8 * ws.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; lia
  let Q (st : MachineState) : Prop :=
    st.pc = xorBits.prog.toExecutable.addrOf 20 ∧ st.data.regs.rax = xorTake xs xs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 5
    tactic =>
    rename_i v1 _ v2 _
    have hv1 : v1 = 0 := by grind
    have hv2 : v2 = 0 := by grind
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = xorBits.prog.toExecutable.addrOf 7 ∧ i ≤ xs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = xs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = xorTake xs i ∧
        st.data.regs.r8 = 0x7fffffffffffffff ∧ st.data.regs.r10 = 0x7ff0000000000000 ∧
        st.data.regs.r11 = 0x7ff8000000000000 ∧ st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => xs.length - i' < xs.length - i)
      (InvImage.wf (fun i => xs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl⟩
      ?_ (fun _ h => h)
    · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑xs.length))).toNat = xs.length
      rw [ofBytes_toBytes]
      simp only [Int.take, BitVec.toNat_ofInt]
      lia
    · simp (config := { zetaDelta := true }) [hv2]
    · simp (config := { zetaDelta := true }) [hv1, xorTake]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hr8, hr10, hr11, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hr8 hr10 hr11 hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆
          Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by
        rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_
        (xorBits_loop_body s ws i h hn (hlen ▸ hrcx) hrdx (hlen ▸ hi) hr8 hr10 hr11)
      rintro st ⟨hrdi', hrcx', hr8', hr10', hr11', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨hi', hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · obtain rfl : i = xs.length := by lia
        exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', by lia, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hr8'.trans hr8, hr10'.trans hr10, hr11'.trans hr11, hrsp'.trans hrsp,
          hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by lia) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; lia
        · rw [hrax', hrax, xorTake_succ xs i (by lia)]
          subst hws
          simp only [List.getElem_map]
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts xorBits.prog ⋆ R)) := by
      rw [hdm, hrsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
      rw [← hrsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)
    · intro x hx
      have hxa : x.data.toList = xs := by rw [SysVObj.Lawful.unique hx ha, hxs]
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      rw [hrax, xorBits.prototype, ← Array.foldl_toList, hxa, xorTake, List.take_length]

theorem xorBits_admits : Profile.admits xorBits.prog "xorBits" = true := by decide +kernel

@[asm_extern xorBits.spec] def xorBits := xorBits.prototype

/-! ## A `String` -/

def isLead (b : UInt8) : Bool := b &&& 0xc0 != 0x80

theorem lead_iff : ∀ b : BitVec 8, ((b &&& 192#8) - 128#8 == BitVec.zero 8) = !isLead ⟨b⟩ := by
  decide

def leadBytes.prototype (s : @& String) : UInt64 :=
  s.toByteArray.data.foldl (fun n b => if isLead b then n + 1 else n) 0

def leadBytes.prog : Program := ⸨prog|
leadBytes:
  movq 8(%rdi), %rcx
  decq %rcx
  xorl %eax, %eax
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movb 32(%rdi,%rdx), %r9b
  andb $0xc0, %r9b
  cmpb $0x80, %r9b
  je skip
  incq %rax
skip:
  incq %rdx
  jmp loop
done:
  ret
⸩

theorem leadBytes_admits : Profile.admits leadBytes.prog "leadBytes" = true := by decide +kernel

theorem leadBytes_loop_body [WellFormedLayout leadBytes.prog] (s : MachineData) (bs : List UInt8)
    (i : Nat) {R0 : Mem 64 → Prop} (h : s.dmem =⋆ Eq (bs.At (s.regs.rdi.toBitVec + 32)) ⋆ R0)
    (hn : bs.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = bs.length) (hrdx : s.regs.rdx.toNat = i) (hi : i ≤ bs.length) :
    Eventually (step1 leadBytes.prog.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = bs.length ∧ st.pc = leadBytes.prog.toExecutable.addrOf 16 ∧
            st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < bs.length, st.pc = leadBytes.prog.toExecutable.addrOf 5 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           st.data.regs.rax = if isLead bs[i] then s.regs.rax + 1 else s.regs.rax)))
      ⟨s, leadBytes.prog.toExecutable.addrOf 5⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = bs.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by lia)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = bs.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      lia
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < bs.length := by lia
    have e : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 32#64 - (s.regs.rdi.toBitVec + 32) =
        s.regs.rdx.toBitVec := by bv_omega
    have hin' : ((s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 32#64) -
        (s.regs.rdi.toBitVec + 32)).toNat + 1 ≤ bs.length := by
      rw [e]; show s.regs.rdx.toNat + 1 ≤ _; lia
    have hidx : (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 32#64 -
        (s.regs.rdi.toBitVec + 32)).toNat = i := by
      rw [e]; exact hrdx
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExtern.FloatStep.consts_slice h (by lia) hin'
    case h_len => exact AsmExtern.FloatStep.slice_length hin'
    kstep 3
    tactic =>
    rename_i _ _ vz _
    by_cases hcf : (vz == BitVec.zero 8) = true
    · simp only [hcf, ↓reduceIte]
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        .inr ⟨hlt, rfl, ?_, ?_⟩⟩
      · simp (config := { zetaDelta := true })
      · simp (config := { zetaDelta := true }) only [hidx, List.drop_eq_getElem_cons hlt,
          List.take_succ_cons, List.take_zero, Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, setWidth_replaceLow8, Int.ofBytes_cons] at hcf ⊢
        have hb : BitVec.ofInt 8 (Int.ofBytes [] * 256 + ↑bs[i].toNat) = bs[i].toBitVec := by
          apply BitVec.eq_of_toNat_eq
          have := bs[i].toNat_lt
          simp only [Int.ofBytes, BitVec.toNat_ofInt, UInt8.toNat_toBitVec]
          lia
        rw [hb] at hcf
        generalize bs[i] = b at hcf ⊢
        obtain ⟨b⟩ := b
        rw [lead_iff] at hcf
        cases hl : isLead ⟨b⟩ <;> simp [hl] at hcf ⊢
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 3; tactic =>
      refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        .inr ⟨hlt, rfl, ?_, ?_⟩⟩
      · simp (config := { zetaDelta := true })
      · simp (config := { zetaDelta := true }) only [hidx, List.drop_eq_getElem_cons hlt,
          List.take_succ_cons, List.take_zero, Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, setWidth_replaceLow8, Int.ofBytes_cons] at hcf ⊢
        have hb : BitVec.ofInt 8 (Int.ofBytes [] * 256 + ↑bs[i].toNat) = bs[i].toBitVec := by
          apply BitVec.eq_of_toNat_eq
          have := bs[i].toNat_lt
          simp only [Int.ofBytes, BitVec.toNat_ofInt, UInt8.toNat_toBitVec]
          lia
        rw [hb] at hcf
        generalize bs[i] = b at hcf ⊢
        obtain ⟨b⟩ := b
        rw [lead_iff] at hcf
        cases hl : isLead ⟨b⟩ <;> simp [hl] at hcf ⊢

/-- The count of lead bytes among the first `i`: the loop invariant. -/
def leadTake (bs : List UInt8) (i : Nat) : UInt64 :=
  (bs.take i).foldl (fun n b => if isLead b then n + 1 else n) 0

theorem leadTake_succ (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    leadTake bs (i + 1) = if isLead bs[i] then leadTake bs i + 1 else leadTake bs i := by
  simp only [leadTake, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem leadBytes.spec : Implements leadBytes.prog "leadBytes" leadBytes.prototype := by
  refine Implements.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨s0, hs0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have hs := SysVObj.Lawful.part hs0 hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  have L : s0.toByteArray.size = s0.toByteArray.data.toList.length := Array.length_toList.symm
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, -, ⟨R0, hdat⟩⟩ := SysVObj.Lawful.foot hs
  rw [L] at hpn hsz
  generalize hbs : s0.toByteArray.data.toList = bs at hpn hsz hdat
  have hn : bs.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; lia
  let Q (st : MachineState) : Prop :=
    st.pc = leadBytes.prog.toExecutable.addrOf 16 ∧ st.data.regs.rax = leadTake bs bs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 3
    tactic =>
    rename_i vc _ v1 _ v2 _
    have hv1 : v1 = 0 := by grind
    have hv2 : v2 = 0 := by grind
    have hvc : vc.toNat = bs.length := by
      simp (config := { zetaDelta := true }) only
      have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (↑bs.length + 1))) =
          BitVec.ofNat 64 (bs.length + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [ofBytes_toBytes]
        simp only [Int.take, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        lia
      rw [e]
      simp only [Nat.shiftRight_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      lia
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = leadBytes.prog.toExecutable.addrOf 5 ∧ i ≤ bs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = bs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = leadTake bs i ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => bs.length - i' < bs.length - i)
      (InvImage.wf (fun i => bs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, hvc, ?_, ?_, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      ?_ (fun _ h => h)
    · simp (config := { zetaDelta := true }) [hv2]
    · simp (config := { zetaDelta := true }) [hv1, leadTake]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆ Eq (bs.At (s.regs.rdi.toBitVec + 32)) ⋆ R0 := by
        rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_ (leadBytes_loop_body s bs i h hn hrcx hrdx hi)
      rintro st ⟨hrdi', hrcx', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨rfl, hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', hlt, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by lia) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; lia
        · rw [hrax', hrax, leadTake_succ bs i hlt]
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts leadBytes.prog ⋆ R)) := by
      rw [hdm, hrsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
      rw [← hrsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)
    · intro x hx
      have hxs : x = s0 := SysVObj.Lawful.unique hx hs
      subst hxs
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      rw [hrax, leadBytes.prototype, ← Array.foldl_toList, hbs, leadTake, List.take_length]

def byteSize.prototype (s : @& String) : UInt64 := s.utf8ByteSize.toUInt64

def byteSize.prog : Program := ⸨prog|
byteSize:
  movq 8(%rdi), %rax
  decq %rax
  ret
⸩

theorem byteSize_admits : Profile.admits byteSize.prog "byteSize" = true := by decide +kernel

theorem byteSize.spec : Implements byteSize.prog "byteSize" byteSize.prototype := by
  asm_exec

def length64.prototype (s : @& String) : UInt64 := s.length.toUInt64

def length64.prog : Program := ⸨prog|
length64:
  movq 24(%rdi), %rax
  ret
⸩

theorem length64_admits : Profile.admits length64.prog "length64" = true := by decide +kernel

theorem length64.spec : Implements length64.prog "length64" length64.prototype := by
  asm_exec

/-- Reads the byte after the last one of a `String` that may be empty: its NUL terminator, which
is outside the footprint. -/
def readNul : Program := ⸨prog|
readNul:
  movb 32(%rdi), %al
  ret
⸩

theorem readNul_admits : Profile.admits readNul "readNul" = true := by decide +kernel

theorem readNul_not (f : String → UInt8) : ¬ Implements readNul "readNul" f := by
  intro h
  obtain ⟨mid, hstep⟩ :=
    first_step "" string_empty emptyStringMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readNul (by decide)
  letI : Kraken.Labels := readNul.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 32(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 32 := by rw [← hA]; rfl
  have hO : objAddr + 32 ∉ emptyStringMem := by
    intro ha
    simp only [emptyStringMem, objAddr, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      mem_At_iff, Int.toBytes_length] at ha
    rcases ha with ⟨i, hi, he⟩ | ⟨i, hi, he⟩ <;> bv_omega
  have hn : Mem.loadInt (objEntryState readNul 0 0 0 emptyStringMem).dmem (objAddr + 32) 1 =
      none :=
    loadInt_none (i := 0) (by lia)
      (objEntryState_get?_none_of _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide)
        (by simpa using hO))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

/-! ## Loads with an index, and an SSE load

`asm_exec` reads the byte at `24 + i` from the bytes of the array. The bounds goal of the load
follows from the branch, and is closed. The two paths join at `done`, where the result is an
`if` on the comparison: one functional goal is left. -/

def byteAt.prototype (a : @& ByteArray) (i : UInt64) : UInt8 :=
  if h : i.toNat < a.size then a[i.toNat] else 0

def byteAt.prog : Program := ⸨prog|
byteAt:
  xorl %eax, %eax
  movq 8(%rdi), %rcx
  cmpq %rcx, %rsi
  jae done
  movb 24(%rdi,%rsi), %al
done:
  ret
⸩

theorem byteAt_admits : Profile.admits byteAt.prog "byteAt" = true := by decide +kernel

theorem byteAt.spec : Implements byteAt.prog "byteAt" byteAt.prototype := by
  asm_exec
  by_cases h0 : i.toNat < a.size
  · have h1 : i.toBitVec < BitVec.ofNat 64 a.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [byteAt.prototype, h0, h1]
    rfl
  · have h1 : ¬ i.toBitVec < BitVec.ofNat 64 a.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [byteAt.prototype, h0, h1]

def sizeXmm.prototype (a : @& ByteArray) : UInt64 := a.size.toUInt64

/-- The size field, read through `xmm0`: an SSE load from an object. -/
def sizeXmm.prog : Program := ⸨prog|
sizeXmm:
  movsd 8(%rdi), %xmm0
  movq %xmm0, %rax
  ret
⸩

theorem sizeXmm_admits : Profile.admits sizeXmm.prog "sizeXmm" = true := by decide +kernel

theorem sizeXmm.spec : Implements sizeXmm.prog "sizeXmm" sizeXmm.prototype := by
  asm_exec

/-! ## Scaled indices and boxes

An index scaled by 8 is read as `8 * i.toNat` where the bounds goal shows that the product does
not wrap, so the element word `i` of an `Array` reads back as `ws[i.toNat]?.getD 0`. A load through
it reads the box of the element, from the box facts of the array, with the index inside the array
as two more bounds goals, here closed. -/

def elemAt.prototype (a : @& Array UInt64) (i : UInt64) : UInt64 :=
  if h : i.toNat < a.size then a[i.toNat] else 0

def elemAt.prog : Program := ⸨prog|
elemAt:
  xorl %eax, %eax
  movq 8(%rdi), %rcx
  cmpq %rcx, %rsi
  jae done
  movq 24(%rdi,%rsi,8), %r9
  movq 8(%r9), %rax
done:
  ret
⸩

theorem elemAt_admits : Profile.admits elemAt.prog "elemAt" = true := by decide +kernel

/-- The functional goal of `elemAt` and `elemXmm`. -/
theorem elemAt_close {a : Array UInt64} {i : UInt64} (hs : a.size < 2 ^ 64) :
    (if ¬i.toBitVec < BitVec.ofNat 64 a.size then 0#64 else (a[i.toNat]?.getD 0).toBitVec) =
      (elemAt.prototype a i).toBitVec := by
  by_cases h : i.toNat < a.size
  · have h1 : i.toBitVec < BitVec.ofNat 64 a.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [elemAt.prototype, h, h1]
  · have h1 : ¬ i.toBitVec < BitVec.ofNat 64 a.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [elemAt.prototype, h, h1]

theorem elemAt.spec : Implements elemAt.prog "elemAt" elemAt.prototype := by
  asm_exec
  exact elemAt_close (by lia)

/-- The same, with the box read through `xmm0`: an SSE load from a box. -/
def elemXmm.prog : Program := ⸨prog|
elemXmm:
  xorl %eax, %eax
  movq 8(%rdi), %rcx
  cmpq %rcx, %rsi
  jae done
  movq 24(%rdi,%rsi,8), %r9
  movsd 8(%r9), %xmm0
  movq %xmm0, %rax
done:
  ret
⸩

theorem elemXmm_admits : Profile.admits elemXmm.prog "elemXmm" = true := by decide +kernel

theorem elemXmm.spec : Implements elemXmm.prog "elemXmm" elemAt.prototype := by
  asm_exec
  exact elemAt_close (by lia)

def floatIn.prototype (a : @& FloatArray) (i : UInt64) : Bool := decide (i.toNat < a.data.size)

/-- An SSE load of the element at a scaled index of a `FloatArray`, inside the array. -/
def floatIn.prog : Program := ⸨prog|
floatIn:
  xorl %eax, %eax
  movq 8(%rdi), %rcx
  cmpq %rcx, %rsi
  jae done
  movsd 24(%rdi,%rsi,8), %xmm0
  movl $1, %eax
done:
  ret
⸩

theorem floatIn_admits : Profile.admits floatIn.prog "floatIn" = true := by decide +kernel

theorem floatIn.spec : Implements floatIn.prog "floatIn" floatIn.prototype := by
  asm_exec
  have hs : a.data.size < 2 ^ 64 := by lia
  by_cases h : i.toNat < a.data.size
  · have h1 : i.toBitVec < BitVec.ofNat 64 a.data.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [floatIn.prototype, h, h1]
  · have h1 : ¬ i.toBitVec < BitVec.ofNat 64 a.data.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [floatIn.prototype, h, h1]

@[asm_extern byteAt.spec] def byteAt := byteAt.prototype
@[asm_extern byteSize.spec] def byteSize := byteSize.prototype
@[asm_extern length64.spec] def length64 := length64.prototype
@[asm_extern leadBytes.spec] def leadBytes := leadBytes.prototype

/-! ## Refusals -/

def ownedSize.prototype (b : ByteArray) : UInt64 := b.size.toUInt64

-- An owned object argument.
/--
error: asm_extern: argument `b` is an owned `ByteArray`. An object argument must be borrowed, `(b : @& ByteArray)`: the callee of an owned object must release it (`lean_dec`), a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern sizeSum.spec] def ownedSize := ownedSize.prototype

def mkBytes.prototype (x : UInt8) : ByteArray := ⟨#[x]⟩

-- An object result.
/--
error: asm_extern: the result has the object type `ByteArray`. Returning an object needs an allocation, a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern sizeSum.spec] def mkBytes := mkBytes.prototype

end AsmExternTests.Objects
