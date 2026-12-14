/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
public import AsmExternal
import all Kraken.X64.Semantics
import all Kraken.Mem

/-! # Borrowed objects (`docs/objects.md`)

* `sizeSum`, a routine with two borrowed `ByteArray` arguments that reads both size fields. Its
  precondition holds each object as a read-only fact about the same memory, so the two may be
  the same object: `Main` and `tests/objects` call it with an aliased pair.
* Regressions for reads outside the footprint (`docs/objects.md` §6). Each of `readRc` (the
  reference count in the header), `readCross` (eight bytes from offset 12, across the end of
  `m_size`) and `readPast` (the first data byte of an empty array) passes the subset check, and
  no specification can be proved for it: from the entry state of
  `ImplementsFloat.eventually_byteArray` its first load leaves the memory.
* The attribute's refusals of owned object arguments and of object results.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Objects

/-! ## An aliased pair -/

def sizeSum_prototype (a b : @& ByteArray) : UInt64 := a.size.toUInt64 + b.size.toUInt64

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
  omega

/-- `sizeSum` adds the two size fields. The proof reads each from its own `leanByteArray` fact;
nothing relates the two pointers. -/
theorem sizeSum_spec : ImplementsFloat sizeSumProg "sizeSum" sizeSum_prototype := by
  refine ImplementsFloat.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := ha0.part hpart
  have hb := hb0.part hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  obtain ⟨⟨-, -, hpa⟩, ⟨Ra, hsza⟩, -⟩ := ha
  obtain ⟨⟨-, -, hpb⟩, ⟨Rb, hszb⟩, -⟩ := hb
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
    have hxa : x.data.toList = a0.data.toList := hx.unique (ha0.part hpart)
    have hyb : y.data.toList = b0.data.toList := hy.unique (hb0.part hpart)
    change Holds _ _
    rw [holds_uint64]
    have hla : a0.data.toList.length < 2 ^ 64 := by omega
    have hlb : b0.data.toList.length < 2 ^ 64 := by omega
    apply UInt64.toBitVec_inj.mp
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, size_of_bytes _ hla, size_of_bytes _ hlb]
    simp [sizeSum_prototype, ByteArray.size, ← Array.length_toList, hxa, hyb, BitVec.add_comm]
    rfl

theorem sizeSum_admits : FloatProfile.admits sizeSumProg "sizeSum" = true := by decide +kernel

/-- The sum of the sizes of two byte arrays, which may be the same array. -/
@[asm_extern sizeSum_spec] def sizeSum := sizeSum_prototype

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

theorem objEntryState_get?_none (p : Program) (hl : floatLayoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) (a : BitVec 64)
    (h1 : 2 ^ 33 ≤ a.toNat) (h2 : a.toNat < 2 ^ 33 + 8 ∨ 2 ^ 33 + 16 ≤ a.toNat) :
    (objEntryState p d k ra).dmem.get? a = none := by
  rw [Std.ExtHashMap.get?_eq_getElem?]
  refine Std.ExtHashMap.getElem?_eq_none fun ha => ?_
  simp only [objEntryState, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with ha | ha
  · have := floatEntryState_lt p hl d k hd hk ra a ha
    omega
  · simp only [emptyObjMem, objAddr, mem_At_iff, Int.toBytes_length] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    bv_omega

/-- The first step of a routine whose label is its first directive and whose first instruction
follows, from the entry state of `ImplementsFloat.eventually_byteArray` (with return address 0). -/
theorem first_step {β : Type} [SysVFnF β] {prog : Program} {entry : Kraken.Label}
    {f : ByteArray → β} (h : ImplementsFloat prog entry f) (hl : floatLayoutOk prog = true)
    (hk : prog.findIdx? (·.isLabel entry) = some 0) (lb : Kraken.Label)
    (h0 : prog[0]? = some (.label lb)) {i : Instr} (h1 : prog[1]? = some (.instr i))
    (hpc : (@Kraken.Program.toExecutable _ _ prog (mkFloatLayout prog hl).toLayout).addrOf 1 ≠ 0)
    (hpre : ∀ a m, SysVFnF.Pre β a m := by intros; trivial) :
    letI := mkFloatLayout prog hl
    ∃ mid, (@IntProfile.tree prog.toExecutable.labels i (objEntryState prog 0 0 0)
      ⟨prog.toExecutable.addrOf 1, prog.toExecutable.addrOf 2⟩).All mid := by
  letI := mkFloatLayout prog hl
  obtain ⟨hm, hev⟩ := ImplementsFloat.eventually_byteArray h hl 0 hpre
  generalize hpc' : Option.get _ _ = pc at hev
  have : pc = prog.toExecutable.addrOf 1 := by
    rw [← hpc']
    simp only [Kraken.label?_eq_some_addrOf hk, Option.get_some]
    exact IntProfile.addrOf_eq_of_labels (Nat.le_succ 0) fun m h1 h2 => by
      obtain rfl : m = 0 := by omega
      exact ⟨lb, h0⟩
  subst this
  cases hev with
  | done _ hq => exact absurd hq.1 hpc
  | step _ mid hstep _ =>
    unfold step1 at hstep
    rw [IntProfile.step_eq_tree h1] at hstep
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

theorem readRc_admits : FloatProfile.admits readRc "readRc" = true := by decide +kernel
theorem readCross_admits : FloatProfile.admits readCross "readCross" = true := by decide +kernel
theorem readPast_admits : FloatProfile.admits readPast "readPast" = true := by decide +kernel

theorem readRc_not (f : ByteArray → UInt32) : ¬ ImplementsFloat readRc "readRc" f := by
  intro h
  obtain ⟨mid, hstep⟩ := first_step h (by decide) rfl _ rfl rfl (by decide)
  letI := mkFloatLayout readRc (by decide)
  letI : Kraken.Labels := readRc.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [IntProfile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| (%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readRc 0 0 0).dmem objAddr 4 = none :=
    loadInt_none (i := 0) (by omega)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

theorem readCross_not (f : ByteArray → UInt64) : ¬ ImplementsFloat readCross "readCross" f := by
  intro h
  obtain ⟨mid, hstep⟩ := first_step h (by decide) rfl _ rfl rfl (by decide)
  letI := mkFloatLayout readCross (by decide)
  letI : Kraken.Labels := readCross.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [IntProfile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 12(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 12 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readCross 0 0 0).dmem (objAddr + 12) 8 = none :=
    loadInt_none (i := 4) (by omega)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

theorem readPast_not (f : ByteArray → UInt8) : ¬ ImplementsFloat readPast "readPast" f := by
  intro h
  obtain ⟨mid, hstep⟩ := first_step h (by decide) rfl _ rfl rfl (by decide)
  letI := mkFloatLayout readPast (by decide)
  letI : Kraken.Labels := readPast.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [IntProfile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readPast 0 0 0).dmem (objAddr + 24) 1 = none :=
    loadInt_none (i := 0) (by omega)
      (objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide) (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

/-! ## Refusals -/

def ownedSize_prototype (b : ByteArray) : UInt64 := b.size.toUInt64

-- An owned object argument.
/--
error: asm_extern: argument `b` is an owned `ByteArray`. An object argument must be borrowed, `(b : @& ByteArray)`: the callee of an owned object must release it (`lean_dec`), a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern sizeSum_spec] def ownedSize := ownedSize_prototype

def mkBytes_prototype (x : UInt8) : ByteArray := ⟨#[x]⟩

-- An object result.
/--
error: asm_extern: the result has the object type `ByteArray`. Returning an object needs an allocation, a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern sizeSum_spec] def mkBytes := mkBytes_prototype

end AsmExternalTests.Objects
