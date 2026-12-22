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
  for a `FloatArray`: its first element. On `readRc` and `readCross`, `asm_exec` fails with an
  error that names the argument and the field.
* `xorBits`, a loop over the elements of a borrowed `FloatArray`, proved by `asm_exec` from one
  iteration of the loop (`Block.loop`).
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

/-- `sizeSum` adds the two size fields. `asm_exec` reads each from its own `ByteArray.At` fact;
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
  have ha := ha0.part hpart
  have hb := hb0.part hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  have hpa := (ByteArray.At.bounds ha).2.2
  have hpb := (ByteArray.At.bounds hb).2.2
  obtain ⟨Ra, hsza⟩ := ByteArray.At.size_sep ha
  obtain ⟨Rb, hszb⟩ := ByteArray.At.size_sep hb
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
    obtain rfl := ByteArray.At.unique hx ha
    obtain rfl := ByteArray.At.unique hy hb
    change Holds _ _
    rw [holds_uint64]
    have hla : x.size < 2 ^ 64 := by lia
    have hlb : y.size < 2 ^ 64 := by lia
    apply UInt64.toBitVec_inj.mp
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, size_of_bytes _ hla, size_of_bytes _ hlb]
    simp [sizeSum.prototype, BitVec.add_comm]
    rfl

theorem sizeSum_admits : Profile.admits sizeSumProg "sizeSum" [] = true := by decide +kernel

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

theorem readRc_admits : Profile.admits readRc "readRc" [] = true := by decide +kernel
theorem readCross_admits : Profile.admits readCross "readCross" [] = true := by decide +kernel
theorem readPast_admits : Profile.admits readPast "readPast" [] = true := by decide +kernel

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

/-! `asm_exec` names the argument and the field that a load outside the footprint reads. -/

/--
error: asm_exec: a load of 4 bytes at offset 0 of the `ByteArray` argument `b` (rdi) reads its header (offsets 0 to 7: the reference count and the tag), which is not in the object's footprint (`m_size` at offset 8 and the data from 24); the memory there may hold anything.
-/
#guard_msgs in
example : Implements readRc "readRc" (fun (b : @& ByteArray) => b.size.toUInt32) := by
  asm_exec

/--
error: asm_exec: a load of 8 bytes at offset 12 of the `ByteArray` argument `b` (rdi) reads across `m_size` (offsets 8 to 15) and `m_capacity`, which is not in the object's footprint (`m_size` at offset 8 and the data from 24); the memory there may hold anything.
-/
#guard_msgs in
example : Implements readCross "readCross" (fun (b : @& ByteArray) => b.size.toUInt64) := by
  asm_exec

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

theorem readPastF_admits : Profile.admits readPastF "readPastF" [] = true := by decide +kernel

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

/-- The xor of the bits of the elements of `a` from `i` on, into `h`. -/
def xorFrom (a : FloatArray) (i : Nat) (h : UInt64) : UInt64 :=
  (a.data.toList.drop i).foldl (fun h x => h ^^^ x.toBits) h

/-- Past the last element there is nothing left to xor. -/
theorem xorFrom_size {a : FloatArray} {i : Nat} (hi : a.data.size ≤ i) (h : UInt64) :
    xorFrom a i h = h := by
  simp [xorFrom, List.drop_eq_nil_of_le (show a.data.toList.length ≤ i by simpa using hi)]

/-- One element xored in. -/
theorem xorFrom_step {a : FloatArray} {i : Nat} (hi : i < a.data.size) (h : UInt64) :
    xorFrom a (i + 1) (h ^^^ a.data[i].toBits) = xorFrom a i h := by
  simp [xorFrom, List.drop_eq_getElem_cons (show i < a.data.toList.length by simpa using hi)]

/-- The routine's test on a stored word `b`: kept when its magnitude bits are at most those of
infinity, replaced by the canonical NaN otherwise. That is `F64.canon b`, the bits of the `Float`
it encodes (`F64.toBits_ofBits`). -/
theorem canon_test (b : BitVec 64) :
    (if (decide (b &&& 0x7fffffffffffffff#64 < 0x7ff0000000000000#64) ||
        (b &&& 0x7fffffffffffffff#64) - 0x7ff0000000000000#64 == 0#64) = true
      then b else 0x7ff8000000000000#64) = F64.canon b := by
  have h : ((decide (b &&& 0x7fffffffffffffff#64 < 0x7ff0000000000000#64) ||
      (b &&& 0x7fffffffffffffff#64) - 0x7ff0000000000000#64 == 0#64) = true) ↔
      ¬ 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    bv_omega
  rw [F64.canon, F64.isNaNBits]
  by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64
  · rw [ite_eq_right (by rw [h]; exact fun h' => h' hn)]; simp [hn]
  · rw [ite_eq_left (h.2 hn)]; simp [hn]

/-- What an iteration needs: the object at `rdi`, its size in `rcx`, the index `rdx` inside it,
and the masks in `r8`, `r10` and `r11`. -/
def xorBits.Pre (a : FloatArray) (s : MachineData) : Prop :=
  FloatArray.At s.regs.rdi.toBitVec a s.dmem ∧ s.regs.rcx.toNat = a.data.size ∧
    s.regs.rdx.toNat ≤ a.data.size ∧ s.regs.r8 = 0x7fffffffffffffff ∧
    s.regs.r10 = 0x7ff0000000000000 ∧ s.regs.r11 = 0x7ff8000000000000

/-- One iteration, from `loop:`: back to it with the bits of the element at `rdx` xored in, or on
to `done:`. The element is stored as a word `w` (`FloatArray.At.words`), any NaN encoding of it,
and the routine computes its bits `(Float.ofBits w).toBits`, `F64.canon w`. -/
theorem xorBits.iter_blk [WellFormedLayout xorBits.prog] (a : FloatArray) :
    Block xorBits.prog "loop" ["loop", "done"] (xorBits.Pre a) (fun e s s' => Keeps s s' ∧
      (e = "loop" → xorBits.Pre a s' ∧
        a.data.size - s'.regs.rdx.toNat < a.data.size - s.regs.rdx.toNat ∧
        xorFrom a s'.regs.rdx.toNat s'.regs.rax = xorFrom a s.regs.rdx.toNat s.regs.rax) ∧
      (e ≠ "loop" → s'.regs.rax = xorFrom a s.regs.rdx.toNat s.regs.rax)) := by
  unfold xorBits.Pre
  asm_exec
  · rw [xorFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < a.data.size := by asm_lia
    rw [← xorFrom_step hi, ← h_pre₁.ofBits_words (by simpa using hi), hrdx₁, h_pre₄, h_pre₅, h_pre₆]
    congr 2
    · simp [UInt64.toNat_add]; lia
    · apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_xor, F64.toBits_ofBits, ← canon_test]
      rfl

/-- The loop, from one iteration (`Block.loop`). -/
theorem xorBits.loop_blk [WellFormedLayout xorBits.prog] (a : FloatArray) :
    Block xorBits.prog "loop" ["done"] (xorBits.Pre a) (fun _ s₀ s' => Keeps s₀ s' ∧
      s'.regs.rax = xorFrom a s₀.regs.rdx.toNat s₀.regs.rax) :=
  Block.loop (fun s => a.data.size - s.regs.rdx.toNat)
    (fun s => xorFrom a s.regs.rdx.toNat s.regs.rax) (fun _ s' v => s'.regs.rax = v)
    (xorBits.iter_blk a)

/-- The routine computes `xorBits.prototype`: the prologue reads the size, then the loop. -/
theorem xorBits.spec : Implements xorBits.prog "xorBits" xorBits.prototype := by
  asm_exec using xorBits.loop_blk a
  simp [xorFrom, xorBits.prototype]

theorem xorBits_admits : Profile.admits xorBits.prog "xorBits" [] = true := by decide +kernel

@[asm_extern xorBits.spec] def xorBits := xorBits.prototype

/-! ## A `String` -/

def isLead (b : UInt8) : Bool := b &&& 0xc0 != 0x80

theorem lead_iff : ∀ b : BitVec 8, ((b &&& 192#8) - 128#8 == BitVec.zero 8) = !isLead ⟨b⟩ := by
  decide

/-- The `andb`, `cmpb` and `je` of an iteration: the count, plus one for a lead byte. -/
theorem lead_step (b : UInt8) (n : UInt64) :
    (if (b.toBitVec &&& 192#8) - 128#8 = 0#8 then n else { toBitVec := n.toBitVec + 1#64 }) =
      if isLead b then n + 1 else n := by
  obtain ⟨b⟩ := b
  have := lead_iff b
  cases hl : isLead ⟨b⟩ <;> simp_all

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

theorem leadBytes_admits : Profile.admits leadBytes.prog "leadBytes" [] = true := by decide +kernel

/-- The count of lead bytes of `s` from byte `i` on, added to `n`. -/
def leadFrom (s : String) (i : Nat) (n : UInt64) : UInt64 :=
  (s.toByteArray.data.toList.drop i).foldl (fun n b => if isLead b then n + 1 else n) n

/-- Past the last byte there is nothing left to count. -/
theorem leadFrom_size {s : String} {i : Nat} (hi : s.utf8ByteSize ≤ i) (n : UInt64) :
    leadFrom s i n = n := by
  simp [leadFrom,
    List.drop_eq_nil_of_le (show s.toByteArray.data.toList.length ≤ i by simpa using hi)]

/-- One byte counted. -/
theorem leadFrom_step {s : String} {i : Nat} (hi : i < s.utf8ByteSize) (n : UInt64) :
    leadFrom s (i + 1) (if isLead (s.toByteArray[i]'(by simpa using hi)) then n + 1 else n) =
      leadFrom s i n := by
  simp [leadFrom,
    List.drop_eq_getElem_cons (show i < s.toByteArray.data.toList.length by simpa using hi),
    ByteArray.getElem_eq_getElem_data]

/-- What an iteration needs: the string at `rdi`, its number of bytes in `rcx`, and the index
`rdx` inside them. -/
def leadBytes.Pre (s : String) (st : MachineData) : Prop :=
  String.At st.regs.rdi.toBitVec s st.dmem ∧ st.regs.rcx.toNat = s.utf8ByteSize ∧
    st.regs.rdx.toNat ≤ s.utf8ByteSize

/-- One iteration, from `loop:`: back to it with the byte at `rdx` counted, or on to `done:`. -/
theorem leadBytes.iter_blk [WellFormedLayout leadBytes.prog] (str : String) :
    Block leadBytes.prog "loop" ["loop", "done"] (leadBytes.Pre str) (fun e st st' => Keeps st st' ∧
      (e = "loop" → leadBytes.Pre str st' ∧
        str.utf8ByteSize - st'.regs.rdx.toNat < str.utf8ByteSize - st.regs.rdx.toNat ∧
        leadFrom str st'.regs.rdx.toNat st'.regs.rax = leadFrom str st.regs.rdx.toNat st.regs.rax) ∧
      (e ≠ "loop" → st'.regs.rax = leadFrom str st.regs.rdx.toNat st.regs.rax)) := by
  unfold leadBytes.Pre
  asm_exec
  · rw [leadFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < str.utf8ByteSize := by asm_lia
    rw [← leadFrom_step hi, hrdx₁]
    congr 2
    · simp [UInt64.toNat_add]; lia
    · exact lead_step _ _

/-- The loop, from one iteration (`Block.loop`). -/
theorem leadBytes.loop_blk [WellFormedLayout leadBytes.prog] (s : String) :
    Block leadBytes.prog "loop" ["done"] (leadBytes.Pre s) (fun _ st₀ st' => Keeps st₀ st' ∧
      st'.regs.rax = leadFrom s st₀.regs.rdx.toNat st₀.regs.rax) :=
  Block.loop (fun st => s.utf8ByteSize - st.regs.rdx.toNat)
    (fun st => leadFrom s st.regs.rdx.toNat st.regs.rax) (fun _ st' v => st'.regs.rax = v)
    (leadBytes.iter_blk s)

/-- The routine computes `leadBytes.prototype`: the prologue reads the size, then the loop. -/
theorem leadBytes.spec : Implements leadBytes.prog "leadBytes" leadBytes.prototype := by
  asm_exec using leadBytes.loop_blk s
  simp [leadFrom, leadBytes.prototype]

def byteSize.prototype (s : @& String) : UInt64 := s.utf8ByteSize.toUInt64

def byteSize.prog : Program := ⸨prog|
byteSize:
  movq 8(%rdi), %rax
  decq %rax
  ret
⸩

theorem byteSize_admits : Profile.admits byteSize.prog "byteSize" [] = true := by decide +kernel

theorem byteSize.spec : Implements byteSize.prog "byteSize" byteSize.prototype := by
  asm_exec

def length64.prototype (s : @& String) : UInt64 := s.length.toUInt64

def length64.prog : Program := ⸨prog|
length64:
  movq 24(%rdi), %rax
  ret
⸩

theorem length64_admits : Profile.admits length64.prog "length64" [] = true := by decide +kernel

theorem length64.spec : Implements length64.prog "length64" length64.prototype := by
  asm_exec

/-- Reads the byte after the last one of a `String` that may be empty: its NUL terminator, which
is outside the footprint. -/
def readNul : Program := ⸨prog|
readNul:
  movb 32(%rdi), %al
  ret
⸩

theorem readNul_admits : Profile.admits readNul "readNul" [] = true := by decide +kernel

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

theorem byteAt_admits : Profile.admits byteAt.prog "byteAt" [] = true := by decide +kernel

theorem byteAt.spec : Implements byteAt.prog "byteAt" byteAt.prototype := by
  asm_exec
  by_cases h0 : i.toNat < a.size
  · have h1 : i.toBitVec < BitVec.ofNat 64 a.size := by
      have := UInt64.toNat_toBitVec i; bv_omega
    simp [byteAt.prototype, h0, h1, AsmExtern.Exec.setWidth_replaceLow_8]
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

theorem sizeXmm_admits : Profile.admits sizeXmm.prog "sizeXmm" [] = true := by decide +kernel

theorem sizeXmm.spec : Implements sizeXmm.prog "sizeXmm" sizeXmm.prototype := by
  asm_exec

/-! ## Scaled indices and boxes

An index scaled by 8 is read as `8 * i.toNat` where the bounds goal shows that the product does
not wrap, so the element word `i` of an `Array` reads back as `h_a.words[i.toNat]`. A load
through it reads the box of the element (`Array.At.box_sep`), as the element `a[i.toNat]`; the bounds
goals are closed. -/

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

theorem elemAt_admits : Profile.admits elemAt.prog "elemAt" [] = true := by decide +kernel

/-- The functional goal of `elemAt` and `elemXmm`: the element, or `0` past the end. -/
theorem elemAt_close {a : Array UInt64} {i : UInt64} (hs : a.size < 2 ^ 64) :
    (if h : ¬i.toBitVec < BitVec.ofNat 64 a.size then 0#64
      else (a[i.toNat]'(by have := UInt64.toNat_toBitVec i; bv_omega)).toBitVec) =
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

theorem elemXmm_admits : Profile.admits elemXmm.prog "elemXmm" [] = true := by decide +kernel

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

theorem floatIn_admits : Profile.admits floatIn.prog "floatIn" [] = true := by decide +kernel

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

-- An owned object argument, which is not an in-place routine's: the result is not a `ByteArray`.
/--
error: asm_extern: the first argument `b` is an owned `ByteArray`, but the result is not a `ByteArray`. An in-place routine returns the `ByteArray` it updates; any other routine takes its object arguments borrowed (`@&`).
-/
#guard_msgs in
@[asm_extern sizeSum.spec] def ownedSize := ownedSize.prototype

def mkBytes.prototype (x : UInt8) : ByteArray := ⟨#[x]⟩

-- A `ByteArray` result, with no `ByteArray` argument to update in place.
/--
error: asm_extern: the result is a `ByteArray`, which only an in-place routine returns, but the first argument is not a `ByteArray`. An in-place routine takes the `ByteArray` it updates as its first argument, owned.
-/
#guard_msgs in
@[asm_extern sizeSum.spec] def mkBytes := mkBytes.prototype

end AsmExternTests.Objects
