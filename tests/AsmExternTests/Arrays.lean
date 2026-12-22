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
import AsmExternTests.Objects
import all Kraken.X64.Semantics
import all Kraken.Mem

/-! # Borrowed arrays of scalars

An `Array` is a `lean_array_object` whose elements are `lean_object*` words (`IsArray`).

* `sumU8` and `sumU32`, one program (`sumBoxedProg`) over a borrowed `Array UInt8` or
  `Array UInt32`, whose element words are boxed scalars `2 * x + 1`: the sum of the elements,
  each word shifted right by one. `sumBoxed.iter_blk` proves an iteration for any element type
  boxed that way.
* `sumU64`, over a borrowed `Array UInt64`: each element word points to a box, read at offset 8.
* `xorF`, over a borrowed `Array Float`: as `sumU64`, and the box holds some binary64 encoding
  of the element, so the routine canonicalizes NaN patterns before it combines them.
* Regressions for reads outside the footprint: `readPastA` (the first
  element word of an empty array) and `readBoxRc` (the reference count in the header of the box
  of the first element of `#[0]`, whose footprint `boxMem` holds the size, the element word, and
  of the box only the tag byte and the value) have no specification: the read leaves the memory.

Each is proved by `asm_exec` with a block spec for the loop, from one iteration (`Block.loop`),
and the attribute admits each.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Arrays

/-! ## Boxed scalars -/

/-- Adds `w >>> 1` for each element word `w`, at `24 + 8 * i`. -/
def sumBoxedProg : Program := ⸨prog|
sumBoxed:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movq 24(%rdi,%rdx,8), %r9
  shrq $1, %r9
  addq %r9, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

theorem sumBoxed_admits : Profile.admits sumBoxedProg "sumBoxed" [] = true := by decide +kernel

/-- The sum of `val` over the elements of `a` from `i` on, added to `n`. -/
def sumFrom {α : Type} (val : α → UInt64) (a : Array α) (i : Nat) (n : UInt64) : UInt64 :=
  (a.toList.drop i).foldl (fun n x => n + val x) n

/-- Past the last element there is nothing left to add. -/
theorem sumFrom_size {α : Type} {val : α → UInt64} {a : Array α} {i : Nat} (hi : a.size ≤ i)
    (n : UInt64) : sumFrom val a i n = n := by
  simp [sumFrom, List.drop_eq_nil_of_le (show a.toList.length ≤ i by simpa using hi)]

/-- One element added. -/
theorem sumFrom_step {α : Type} {val : α → UInt64} {a : Array α} {i : Nat} (hi : i < a.size)
    (n : UInt64) : sumFrom val a (i + 1) (n + val a[i]) = sumFrom val a i n := by
  simp [sumFrom, List.drop_eq_getElem_cons (show i < a.toList.length by simpa using hi)]

/-- What an iteration needs: the array at `rdi`, its size in `rcx` and the index `rdx` inside
it. -/
def sumBoxed.Pre {α : Type} [LeanObjectModel.LeanRepr α] (a : Array α) (s : MachineData) : Prop :=
  Array.At s.regs.rdi.toBitVec a s.dmem ∧ s.regs.rcx.toNat = a.size ∧ s.regs.rdx.toNat ≤ a.size

/-- One iteration, for elements boxed so that the word `w` of an element `x` has
`w >>> 1 = val x`. -/
theorem sumBoxed.iter_blk {α : Type} [LeanObjectModel.LeanRepr α] [WellFormedLayout sumBoxedProg]
    (val : α → UInt64) (a : Array α)
    (hval : ∀ {p m} (h : Array.At p a m) i (hi : i < h.words.length),
      h.words[i] >>> 1 = val (a[i]'(by simpa using hi))) :
    Block sumBoxedProg "loop" ["loop", "done"] (sumBoxed.Pre a) (fun e s s' => Keeps s s' ∧
      (e = "loop" → sumBoxed.Pre a s' ∧ a.size - s'.regs.rdx.toNat < a.size - s.regs.rdx.toNat ∧
        sumFrom val a s'.regs.rdx.toNat s'.regs.rax = sumFrom val a s.regs.rdx.toNat s.regs.rax) ∧
      (e ≠ "loop" → s'.regs.rax = sumFrom val a s.regs.rdx.toNat s.regs.rax)) := by
  unfold sumBoxed.Pre
  asm_exec
  · rw [sumFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < a.size := by asm_lia
    rw [← sumFrom_step hi, ← hval h_pre₁ _ (by simpa using hi), hrdx₁]
    congr 2
    · simp [UInt64.toNat_add]; lia
    · apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_add, UInt64.toBitVec_shiftRight]
      rw [BitVec.add_comm]
      rfl

/-- The loop, from one iteration (`Block.loop`). -/
theorem sumBoxed.loop_blk {α : Type} [LeanObjectModel.LeanRepr α] [WellFormedLayout sumBoxedProg]
    (val : α → UInt64) (a : Array α)
    (hval : ∀ {p m} (h : Array.At p a m) i (hi : i < h.words.length),
      h.words[i] >>> 1 = val (a[i]'(by simpa using hi))) :
    Block sumBoxedProg "loop" ["done"] (sumBoxed.Pre a) (fun _ s₀ s' => Keeps s₀ s' ∧
      s'.regs.rax = sumFrom val a s₀.regs.rdx.toNat s₀.regs.rax) :=
  Block.loop (fun s => a.size - s.regs.rdx.toNat) (fun s => sumFrom val a s.regs.rdx.toNat s.regs.rax)
    (fun _ s' v => s'.regs.rax = v) (sumBoxed.iter_blk val a hval)

def sumU8.prototype (a : @& Array UInt8) : UInt64 := a.foldl (fun n x => n + x.toUInt64) 0

def sumU32.prototype (a : @& Array UInt32) : UInt64 := a.foldl (fun n x => n + x.toUInt64) 0

theorem boxScalar_shift {w : UInt64} {x : Nat} (h : w.toNat = 2 * x + 1) :
    w >>> 1 = UInt64.ofNat x := by
  apply UInt64.toNat_inj.mp
  have := w.toNat_lt
  have e : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, h, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', e]
  lia

theorem sumU8.spec : Implements sumBoxedProg "sumBoxed" sumU8.prototype := by
  asm_exec using sumBoxed.loop_blk UInt8.toUInt64 a fun h _ hi => by
    rw [boxScalar_shift (h.toNat_words_uint8 hi)]; exact UInt64.toNat_inj.mp (by simp)
  simp [sumFrom, sumU8.prototype]

theorem sumU32.spec : Implements sumBoxedProg "sumBoxed" sumU32.prototype := by
  asm_exec using sumBoxed.loop_blk UInt32.toUInt64 a fun h _ hi => by
    rw [boxScalar_shift (h.toNat_words_uint32 hi)]; exact UInt64.toNat_inj.mp (by simp)
  simp [sumFrom, sumU32.prototype]

@[asm_extern sumU8.spec] def sumU8 := sumU8.prototype
@[asm_extern sumU32.spec] def sumU32 := sumU32.prototype

/-! ## Boxed 64-bit values

`asm_exec` proves one iteration of the loop (`iter_blk`): the element word at `24 + 8 * i`, read
from the element words at index `i` (`rdx`), points to a box, whose value at offset 8 it reads
as the element (`Array.At.box_sep`). `Block.loop` gives the loop from it, and `asm_exec using` the
routine. -/

/-- Adds the eight bytes at offset 8 of the box each element word points to. -/
def sumU64.prog : Program := ⸨prog|
sumU64:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movq 24(%rdi,%rdx,8), %r9
  movq 8(%r9), %r9
  addq %r9, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

theorem sumU64_admits : Profile.admits sumU64.prog "sumU64" [] = true := by decide +kernel

/-- What an iteration needs at `loop:`: the array at `rdi`, its size in `rcx` and the index `rdx`
inside it. -/
def sumU64.Pre (a : Array UInt64) (s : MachineData) : Prop :=
  Array.At s.regs.rdi.toBitVec a s.dmem ∧ s.regs.rcx.toNat = a.size ∧ s.regs.rdx.toNat ≤ a.size

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. -/
theorem sumU64.iter_blk [WellFormedLayout sumU64.prog] (a : Array UInt64) :
    Block sumU64.prog "loop" ["loop", "done"] (sumU64.Pre a) (fun e s s' => Keeps s s' ∧
      (e = "loop" → sumU64.Pre a s' ∧ a.size - s'.regs.rdx.toNat < a.size - s.regs.rdx.toNat ∧
        sumFrom id a s'.regs.rdx.toNat s'.regs.rax = sumFrom id a s.regs.rdx.toNat s.regs.rax) ∧
      (e ≠ "loop" → s'.regs.rax = sumFrom id a s.regs.rdx.toNat s.regs.rax)) := by
  unfold sumU64.Pre
  asm_exec
  · rw [sumFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < a.size := by asm_lia
    rw [← sumFrom_step hi, hrdx₁]
    congr 2
    · simp [UInt64.toNat_add]; lia
    · apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_add, id]
      rw [BitVec.add_comm]

/-- The loop, from one iteration (`Block.loop`). -/
theorem sumU64.loop_blk [WellFormedLayout sumU64.prog] (a : Array UInt64) :
    Block sumU64.prog "loop" ["done"] (sumU64.Pre a) (fun _ s₀ s' => Keeps s₀ s' ∧
      s'.regs.rax = sumFrom id a s₀.regs.rdx.toNat s₀.regs.rax) :=
  Block.loop (fun s => a.size - s.regs.rdx.toNat) (fun s => sumFrom id a s.regs.rdx.toNat s.regs.rax)
    (fun _ s' v => s'.regs.rax = v) (sumU64.iter_blk a)

def sumU64.prototype (a : @& Array UInt64) : UInt64 := a.foldl (· + ·) 0

/-- The routine computes `sumU64.prototype`, from the loop. -/
theorem sumU64.spec : Implements sumU64.prog "sumU64" sumU64.prototype := by
  asm_exec using sumU64.loop_blk a
  simp [sumFrom, sumU64.prototype]

@[asm_extern sumU64.spec] def sumU64 := sumU64.prototype

/-! ## Boxed `Float` values

As `sumU64`: the box of element `i` holds some binary64 encoding of it, which `asm_exec` writes
`h.boxBits i`, and `Array.At.ofBits_boxBits` relates to the element. -/

/-- The xor of the bit patterns (`Float.toBits`, so a NaN as `0x7ff8000000000000`) of the
elements. -/
def xorF.prototype (a : @& Array Float) : UInt64 := a.foldl (fun h x => h ^^^ x.toBits) 0

/-- Loads each element word at `24 + 8 * i`, then the eight bytes at offset 8 of the box it
points to; replaces a NaN pattern by the canonical `0x7ff8000000000000`, and xors it into
`rax`. -/
def xorF.prog : Program := ⸨prog|
xorF:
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
  movq 8(%r9), %r9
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

/-- What an iteration needs at `loop:`, as for `sumU64`, and the three masks in `r8`, `r10` and
`r11`. -/
def xorF.Pre (a : Array Float) (s : MachineData) : Prop :=
  Array.At s.regs.rdi.toBitVec a s.dmem ∧ s.regs.rcx.toNat = a.size ∧ s.regs.rdx.toNat ≤ a.size ∧
    s.regs.r8 = 0x7fffffffffffffff ∧ s.regs.r10 = 0x7ff0000000000000 ∧
    s.regs.r11 = 0x7ff8000000000000

/-- The xor of the bits of the elements of `a` from `i` on, into `h`. -/
def xorFrom (a : Array Float) (i : Nat) (h : UInt64) : UInt64 :=
  (a.toList.drop i).foldl (fun h x => h ^^^ x.toBits) h

/-- Past the last element there is nothing left to xor. -/
theorem xorFrom_size {a : Array Float} {i : Nat} (hi : a.size ≤ i) (h : UInt64) :
    xorFrom a i h = h := by
  simp [xorFrom, List.drop_eq_nil_of_le (show a.toList.length ≤ i by simpa using hi)]

/-- One element xored in. -/
theorem xorFrom_step {a : Array Float} {i : Nat} (hi : i < a.size) (h : UInt64) :
    xorFrom a (i + 1) (h ^^^ a[i].toBits) = xorFrom a i h := by
  simp [xorFrom, List.drop_eq_getElem_cons (show i < a.toList.length by simpa using hi)]

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. `asm_exec` reads the encoding
`h_pre₁.boxBits i` that the box of element `i` holds, whose canonical bits (`F64.canon`) are the
bits of the element (`Array.At.ofBits_boxBits`). -/
theorem xorF.iter_blk [WellFormedLayout xorF.prog] (a : Array Float) :
    Block xorF.prog "loop" ["loop", "done"] (xorF.Pre a) (fun e s s' => Keeps s s' ∧
      (e = "loop" → xorF.Pre a s' ∧ a.size - s'.regs.rdx.toNat < a.size - s.regs.rdx.toNat ∧
        xorFrom a s'.regs.rdx.toNat s'.regs.rax = xorFrom a s.regs.rdx.toNat s.regs.rax) ∧
      (e ≠ "loop" → s'.regs.rax = xorFrom a s.regs.rdx.toNat s.regs.rax)) := by
  unfold xorF.Pre
  asm_exec
  · rw [xorFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < a.size := by asm_lia
    rw [← xorFrom_step hi, ← h_pre₁.ofBits_boxBits (by simpa using hi), hrdx₁, h_pre₄, h_pre₅,
      h_pre₆]
    congr 2
    · simp [UInt64.toNat_add]; lia
    · apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_xor, F64.toBits_ofBits, ← Objects.canon_test]
      rfl

/-- The loop, from one iteration (`Block.loop`). -/
theorem xorF.loop_blk [WellFormedLayout xorF.prog] (a : Array Float) :
    Block xorF.prog "loop" ["done"] (xorF.Pre a) (fun _ s₀ s' => Keeps s₀ s' ∧
      s'.regs.rax = xorFrom a s₀.regs.rdx.toNat s₀.regs.rax) :=
  Block.loop (fun s => a.size - s.regs.rdx.toNat) (fun s => xorFrom a s.regs.rdx.toNat s.regs.rax)
    (fun _ s' v => s'.regs.rax = v) (xorF.iter_blk a)

/-- The routine computes `xorF.prototype`. Each box holds some binary64 encoding of its element,
any NaN pattern among them, and the routine canonicalizes it. -/
theorem xorF.spec : Implements xorF.prog "xorF" xorF.prototype := by
  asm_exec using xorF.loop_blk a
  simp [xorFrom, xorF.prototype]

theorem xorF_admits : Profile.admits xorF.prog "xorF" [] = true := by decide +kernel

@[asm_extern xorF.spec] def xorF := xorF.prototype

/-! ## Reads outside the footprint -/

/-- The address of the box of `boxMem`. -/
def boxPtr : BitVec 64 := objAddr + 64

/-- The box of `boxMem`: its tag byte `m_tag = 0` at `boxPtr + 7` and the value `0` at
`boxPtr + 8`. -/
def boxBytes : Mem 64 :=
  ((Int.toBytes 1 0).At (boxPtr + 7)).union ((Int.toBytes 8 0).At (boxPtr + 8))

/-- The footprint of the `Array UInt64` `#[0]` at `objAddr`: `m_size = 1` at `objAddr + 8`, the
element word `boxPtr` at `objAddr + 24`, and of the box, the tag byte `0` at `boxPtr + 7` and the
value `0` at `boxPtr + 8`. The rest of the header of the box, from `boxPtr` to `boxPtr + 6`, is
not part of it. -/
def boxMem : Mem 64 :=
  ((Int.toBytes 8 1).At (objAddr + 8)).union
    (((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)).union boxBytes)

open Std.ExtHashMap in
theorem boxMem_disjoint₀ :
    ((Int.toBytes 1 0).At (boxPtr + 7)).inter ((Int.toBytes 8 0).At (boxPtr + 8)) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]
  simp only [boxPtr, objAddr, mem_At_iff, Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩⟩
  bv_omega

open Std.ExtHashMap in
theorem boxMem_disjoint₁ :
    ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)).inter boxBytes = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff, boxBytes, union_eq, mem_union_iff]
  simp only [boxPtr, objAddr, mem_At_iff, Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩ <;> bv_omega

open Std.ExtHashMap in
theorem boxMem_disjoint₂ :
    ((Int.toBytes 8 1).At (objAddr + 8)).inter
      (((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)).union boxBytes) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff, boxBytes, union_eq, mem_union_iff, union_eq, mem_union_iff]
  simp only [boxPtr, objAddr, mem_At_iff, Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩ <;> bv_omega

theorem boxMem_above : ObjMemAbove boxMem := by
  intro a ha
  simp only [boxMem, boxBytes, boxPtr, objAddr, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> bv_omega

open Std.ExtHashMap in
/-- The element word of `boxMem`. -/
theorem boxMem_word :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)) ⋆ R := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  exact sep_of_sep_right h1 fun m hm => hm ▸ ⟨_, h2⟩

open Std.ExtHashMap in
/-- The size field of `boxMem`. -/
theorem boxMem_size :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 8 1).At (objAddr + 8)) ⋆ R :=
  ⟨_, sep_union_of_disjoint (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂⟩

open Std.ExtHashMap in
/-- The payload of the box of `boxMem`. -/
theorem boxMem_box :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 8 0).At (boxPtr + 8)) ⋆ R := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  have h3 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 1 0).At (boxPtr + 7))) rfl boxMem_disjoint₀
  exact sep_of_sep_right h1 fun m hm => hm ▸ sep_of_sep_right h2 fun m' hm' =>
    hm' ▸ ⟨_, by rw [sep_comm]; exact h3⟩

open Std.ExtHashMap in
/-- The tag byte of the box of `boxMem`. -/
theorem boxMem_tag :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 1 0).At (boxPtr + 7)) ⋆ R := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  have h3 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 1 0).At (boxPtr + 7))) rfl boxMem_disjoint₀
  exact sep_of_sep_right h1 fun m hm => hm ▸ sep_of_sep_right h2 fun m' hm' => hm' ▸ ⟨_, h3⟩

/-- `boxMem` holds the `Array UInt64` `#[0]` at `objAddr`: a heap of the array and its box. -/
theorem array_box : Array.At objAddr (#[0] : Array UInt64) boxMem := by
  obtain ⟨_, hs⟩ := boxMem_size
  obtain ⟨_, hw⟩ := boxMem_word
  obtain ⟨_, hb⟩ := boxMem_box
  obtain ⟨_, ht⟩ := boxMem_tag
  refine LeanObjectModel.ValueAt.arrayUInt64_ofView [2 ^ 33 + 64] rfl (by decide) ?_ ?_
    (fun i hw _ => ?_)
    (fun i j hi hj hne => absurd (by simp at hi hj; subst hi hj; rfl) hne)
    (fun i hi => by
      simp at hi; subst hi; exact .inr (by simp [objAddr, LeanObjectModel.Layout.arrayDataOff]))
  · show LeanObjectModel.BytesAt _ _ (LeanObjectModel.leBytes 8 1)
    rw [leBytes_eq_toBytes]; exact bytesAt_of_sep hs (by decide)
  · have : LeanObjectModel.wordBytes [2 ^ 33 + 64] = Int.toBytes 8 boxPtr.toNat := by
      simp [LeanObjectModel.wordBytes, leBytes_eq_toBytes, boxPtr, objAddr]
    show LeanObjectModel.BytesAt _ _ (LeanObjectModel.wordBytes _)
    rw [this]; exact bytesAt_of_sep hw (by decide)
  · obtain rfl : i = 0 := by simp at hw; lia
    refine ⟨show LeanObjectModel.ObjAddrOK .x86_64_4level (2 ^ 33 + 64) 16 by decide,
      bytesAt_of_sep ht (by decide) 0 (by decide), ?_⟩
    show LeanObjectModel.BytesAt _ _ (LeanObjectModel.leBytes 8 _)
    rw [leBytes_eq_toBytes]; exact bytesAt_of_sep hb (by decide)

theorem eventually_cases {σ : Type} {trans : σ → (σ → Prop) → Prop} {post : σ → Prop} {s : σ}
    (h : Eventually trans post s) :
    post s ∨ ∃ mid, trans s mid ∧ ∀ m, mid m → Eventually trans post m := by
  cases h with
  | done _ hq => exact .inl hq
  | step _ mid hs hr => exact .inr ⟨mid, hs, hr⟩

/-- Loads the first element word and reads the header of the box it points to. -/
def readBoxRc : Program := ⸨prog|
readBoxRc:
  movq 24(%rdi), %rax
  movq (%rax), %rax
  ret
⸩

theorem readBoxRc_admits : Profile.admits readBoxRc "readBoxRc" [] = true := by decide +kernel

theorem readBoxRc_not (f : Array UInt64 → UInt64) : ¬ Implements readBoxRc "readBoxRc" f := by
  intro h
  letI := mkLayout readBoxRc (by decide)
  obtain ⟨hm, hev⟩ := Implements.eventually_obj (#[0] : Array UInt64) array_box
    boxMem_above h (by decide) 0
  generalize hpc' : Option.get _ _ = pc at hev
  have : pc = readBoxRc.toExecutable.addrOf 1 := by
    rw [← hpc']
    simp only [Kraken.label?_eq_some_addrOf (show readBoxRc.findIdx? (·.isLabel "readBoxRc") = some 0
      from rfl), Option.get_some]
    exact Profile.addrOf_eq_of_labels (Nat.le_succ 0) fun m h1 h2 => by
      obtain rfl : m = 0 := by lia
      exact ⟨_, rfl⟩
  subst this
  cases hev with
  | done _ hq => exact absurd hq.1 (by decide)
  | step _ mid hstep hrest =>
    unfold step1 at hstep
    rw [Profile.step_eq_tree (k := 1) rfl] at hstep
    letI : Kraken.Labels := readBoxRc.toExecutable.labels
    letI : AddressSize := ⟨.W64⟩
    simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, Kraken.require_access, Kraken.Effects.All] at hstep
    generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
    obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
    obtain ⟨R1, hR1⟩ := boxMem_word
    have hload : Mem.loadInt (objEntryState readBoxRc 0 0 0 boxMem).dmem (objAddr + 24) 8 =
        some (Int.ofBytes (Int.toBytes 8 boxPtr.toNat)) :=
      AsmExtern.Frame.loadInt_union (Mem.loadInt_sep _ _ _ _ _ hR1 (Int.toBytes_length _ _) (by decide))
    simp only [hload] at hstep
    simp only [show (objAddr + 24).toNat + 8 ≤ UInt64.size from by decide, ↓reduceDIte] at hstep
    simp [Kraken.Effects.All, MachineData.set] at hstep
    rcases eventually_cases (hrest _ hstep) with hq | ⟨mid2, hstep2, -⟩
    · exact absurd hq.1 (by decide)
    · unfold step1 at hstep2
      rw [Profile.step_eq_tree (k := 2) rfl] at hstep2
      simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        MachineData.load, Kraken.require_access] at hstep2
      generalize hA2 : AddrExpr.interp (⸨mem| (%rax) ⸩ : AddrExpr) _ _ = A at hstep2
      obtain rfl : A = boxPtr := by rw [← hA2]; rfl
      have hO : boxPtr ∉ boxMem := by
        simp only [boxMem, boxBytes, boxPtr, objAddr, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨i, hi, h⟩ <;> bv_omega
      have hn : Mem.loadInt (objEntryState readBoxRc 0 0 0 boxMem).dmem boxPtr 8 = none :=
        Objects.loadInt_none (i := 0) (by lia)
          (Objects.objEntryState_get?_none_of _ (by decide) 0 0 (by decide) (by decide) 0 _
            (by decide) hO)
      simp only [MachineData.setReg] at hstep2
      simp only [hn] at hstep2
      split at hstep2 <;> exact hstep2

/-- Reads the first element word, which an empty array does not have. -/
def readPastA : Program := ⸨prog|
readPastA:
  movq 24(%rdi), %rax
  ret
⸩

theorem readPastA_admits : Profile.admits readPastA "readPastA" [] = true := by decide +kernel

theorem readPastA_not (f : Array UInt64 → UInt64) :
    ¬ Implements readPastA "readPastA" f := by
  intro h
  obtain ⟨mid, hstep⟩ := Objects.first_step (#[] : Array UInt64) array_empty
    emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readPastA (by decide)
  letI : Kraken.Labels := readPastA.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readPastA 0 0 0).dmem (objAddr + 24) 8 = none :=
    Objects.loadInt_none (i := 0) (by lia)
      (Objects.objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide)
        (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

end AsmExternTests.Arrays
