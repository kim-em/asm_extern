/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Stores to an indexed address, and the checked step

`Profile.admits` with `stores := true` admits `mov` of a register or an immediate to an indexed
address (`Profile.heapStore`), at every integer width; with the default `stores := false` it does
not. `@[asm_extern]` and `Certified` use the default.

The checked step (`AsmExtern.Checked`) allows such a store only inside the write span. With a
16-byte write span at `rdi`, stores at its start and at its last valid offset are allowed, and
stores outside it or straddling its end are not (`st_checked` and the tests after it). A routine
that overwrites a borrowed input and then restores it has no `CallSpecC` whose write span leaves
out that input (`restore_rejected`), although its memory is unchanged when it returns. A routine
that stores only inside its write span has one (`fill_spec`). -/

open Kraken (WellFormedLayout)
open Std.ExtHashMap (sep_comm_l)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Stores

/-! ## The profile -/

/-- Every store form, at each width, from a register and from an immediate. -/
def storeForms : Program := ⸨prog|
f:
  movq %rax, (%rdi)
  movl %ecx, 4(%rdi)
  movw %dx, 2(%rsi,%rcx,2)
  movb %r8b, -1(%rdi,%rdx)
  movq $-1, 8(%rdi)
  movl $7, (%rsi,%rax,4)
  movw $300, 6(%r10)
  movb $1, 15(%rdi)
  ret
⸩

theorem storeForms_admits : Profile.admits storeForms "f" [] 0 0 true = true := by decide +kernel

theorem storeForms_default : Profile.admits storeForms "f" [] = false := by decide +kernel

/-- An `add` into memory. -/
def rmw : Program := ⸨prog| f: addq %rax, (%rdi); ret⸩

/-- A store to a constant. -/
def toConst : Program :=
  ⸨prog| f: movq %rax, .LT(%rip); ret; .LT:⸩ ++ [.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩]

/-- A store to the stack outside the reservation. -/
def pastRes : Program := ⸨prog| f: movq %rax, -16(%rsp); ret⸩

/-- A 64-bit immediate that does not sign-extend from 32 bits. -/
def wideImm : Program := ⸨prog| f: movq $0x100000000, (%rdi); ret⸩

/-- A store of a vector register. -/
def vecStore : Program := ⸨prog| f: movsd %xmm0, (%rdi); ret⸩

theorem rejected :
    [rmw, toConst, pastRes, wideImm, vecStore].all
      (fun p => !Profile.admits p "f" [] 8 0 true) = true := by decide +kernel

/-- The emitter refuses a store to an indexed address, as `@[asm_extern]` runs it for a routine
that is not in place; with the store row (`stores`, which only `Emit.admitInPlace` sets) it admits
every store form, and still rejects the other programs. -/
def emitReason (p : Program) (stores : Bool) : String :=
  match Emit.admitProgram p "f" [] 8 0 stores with
  | .error m => m
  | .ok _ => "admitted"

/-- info: "directive 1: memory destinations are not allowed" -/
#guard_msgs in
#eval emitReason storeForms false

/--
info: ["admitted", "directive 1: memory destinations are not allowed",
  "directive 1: a store to a constant (`%rip`-relative) is not allowed: the constants are read-only",
  "directive 1: the 8-byte stack store at -16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset -16, outside the reservation [-8, 0) (the return address and the caller's frame are never written)",
  "directive 1: immediate 4294967296 does not fit in 64 bits", "directive 1: stores are not allowed"]
-/
#guard_msgs in
#eval [storeForms, rmw, toConst, pastRes, wideImm, vecStore].map (emitReason · true)

/-! ## The checked step -/

/-- `mov` of the low `w` bits of `rax` to `d(%rdi)`. -/
def st (w : Width) (d : Int64) : Instr :=
  .regular .W64 w (.mov (.mem ⟨some (.reg .rdi), none, .int64 d⟩) (.regOrMem (.reg (.low .rax w))))

theorem st_heapStore (w : Width) {d : Int64} (hd : Profile.immFits .W64 d = true) :
    Profile.heapStore w ⟨some (.reg .rdi), none, .int64 d⟩ (.regOrMem (.reg (.low .rax w)))
      = true := by
  simp only [Profile.heapStore, Profile.indexedOk, hd]
  cases w <;> decide

/-- The bytes `[b + o, b + o + n)` lie in the 16 bytes at `b`. -/
theorem region_offsets (b : BitVec 64) (o n : Nat) :
    (∀ i < n, Region b 16 (b + .ofNat 64 o + .ofNat 64 i)) ↔ ∀ i < n, (o + i) % 2 ^ 64 < 16 := by
  refine forall₂_congr fun i _ => ?_
  have h : BitVec.ofNat 64 (o + i) = .ofNat 64 ((o + i) % 2 ^ 64) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h]
  exact region_add_iff b (by decide) (Nat.mod_lt _ (by decide))

/-- The store `st w d` with a 16-byte write span at `rdi`: allowed if and only if the `w` bytes
at `d` lie in the span. -/
theorem st_checked [Kraken.Labels] {rd : BitVec 64 → Prop} {P : MachineState → Prop}
    (w : Width) {d : Int64} (hd : Profile.immFits .W64 d = true) (s : MachineData)
    (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) {j : Int}
    (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + d.toBitVec) w.bytes = some j) :
    Checked rd (Region (s.regs.get64 .rdi) 16) P ((st w d).interp s p next jmp) ↔
      (∀ i < w.bytes, (d.toBitVec.toNat + i) % 2 ^ 64 < 16) ∧
        Checked rd (Region (s.regs.get64 .rdi) 16) P (next { s with
          dmem := Mem.storeInt s.dmem (s.regs.get64 .rdi + d.toBitVec) w.bytes
            (srcValue s p (.regOrMem (.reg (.low .rax w)))).toInt }) := by
  rw [st, heapStore_checked (st_heapStore w hd) s p next jmp (by rwa [effAddr_base]), effAddr_base,
    ← region_offsets, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Kraken.Labels] {rd : BitVec 64 → Prop} {P : MachineState → Prop} (s : MachineData)
  (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) {j : Int}

/-- An 8-byte store at the start of the span. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (0 : Int64).toBitVec) 8 = some j)
    (hk : ∀ m, Checked rd (Region (s.regs.get64 .rdi) 16) P (next m)) :
    Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W64 0).interp s p next jmp) :=
  (st_checked .W64 (d := 0) (by decide) s p next jmp hm).mpr ⟨by decide, hk _⟩

/-- An 8-byte store at the last offset where it fits. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (8 : Int64).toBitVec) 8 = some j)
    (hk : ∀ m, Checked rd (Region (s.regs.get64 .rdi) 16) P (next m)) :
    Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W64 8).interp s p next jmp) :=
  (st_checked .W64 (d := 8) (by decide) s p next jmp hm).mpr ⟨by decide, hk _⟩

/-- A 1-byte store at the last byte of the span. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (15 : Int64).toBitVec) 1 = some j)
    (hk : ∀ m, Checked rd (Region (s.regs.get64 .rdi) 16) P (next m)) :
    Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W8 15).interp s p next jmp) :=
  (st_checked .W8 (d := 15) (by decide) s p next jmp hm).mpr ⟨by decide, hk _⟩

/-- An 8-byte store straddling the end of the span. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (9 : Int64).toBitVec) 8 = some j) :
    ¬ Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W64 9).interp s p next jmp) := by
  rw [st_checked .W64 (d := 9) (by decide) s p next jmp hm]
  exact fun h => absurd (h.1 7 (by decide)) (by decide)

/-- An 8-byte store just past the span. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (16 : Int64).toBitVec) 8 = some j) :
    ¬ Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W64 16).interp s p next jmp) := by
  rw [st_checked .W64 (d := 16) (by decide) s p next jmp hm]
  exact fun h => absurd (h.1 0 (by decide)) (by decide)

/-- A 1-byte store just past the span. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (16 : Int64).toBitVec) 1 = some j) :
    ¬ Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W8 16).interp s p next jmp) := by
  rw [st_checked .W8 (d := 16) (by decide) s p next jmp hm]
  exact fun h => absurd (h.1 0 (by decide)) (by decide)

/-- An 8-byte store just below the span. -/
example (hm : Mem.loadInt s.dmem (s.regs.get64 .rdi + (-8 : Int64).toBitVec) 8 = some j) :
    ¬ Checked rd (Region (s.regs.get64 .rdi) 16) P ((st .W64 (-8)).interp s p next jmp) := by
  rw [st_checked .W64 (d := (-8)) (by decide) s p next jmp hm]
  exact fun h => absurd (h.1 0 (by decide)) (by decide)

end

/-! ## Write and restore -/

/-- Overwrites the 8 bytes at `rsi` and then restores them: memory is unchanged at `ret`. -/
def restore : Program := ⸨prog|
f:
  movq (%rsi), %rax
  movq $0, (%rsi)
  movq %rax, (%rsi)
  ret
⸩

/-- `restore` has no `CallSpecC` from an entry state whose write span leaves out the byte at
`rsi`, for any precondition that holds there and any postcondition: the second instruction writes
it. -/
theorem restore_rejected [L : WellFormedLayout restore] (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr restore ra)
    (spans : MachineData → (BitVec 64 → Prop) × (BitVec 64 → Prop))
    (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop)
    (t : MachineData) (ht : Pre t) {j : Int}
    (hm : Mem.loadInt t.dmem (t.regs.get64 .rsi) 8 = some j)
    (hx : ¬ (spans t).2 (t.regs.get64 .rsi)) :
    ¬ CallSpecC restore "f" ra spans Pre Post := by
  intro hc
  have h := hc t ht
  have h1 : restore.toExecutable.addrOf 1 = L.start := by
    rw [← Profile.addrOf_eq_of_labels (k := 0) (by decide)
      (fun m _ h1 => ⟨"f", by rw [show m = 0 by lia]; rfl⟩), Kraken.Executable.addrOf_zero]
    rfl
  rw [Profile.entry_pc rfl (by decide), ← h1] at h
  letI : Kraken.Labels := restore.toExecutable.labels
  have hne : ∀ k (i : Instr), restore[k]? = some (.instr i) → ra ≠ restore.toExecutable.addrOf k :=
    fun k i hk he => hra (he ▸ Profile.containsAddr_instr hk)
  -- The load.
  obtain ⟨mid, hstep, hrest⟩ := h.first_step fun hq => hne 1 _ rfl hq.1.symm
  unfold step1C at hstep
  rw [Profile.step_eq_tree (k := 1) rfl] at hstep
  simp only [Profile.tree, checked_exec, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp] at hstep
  have ha : ∀ (s : MachineData) (q : Std.Rco Int64),
      effAddr ⟨some (.reg .rsi), none, .int64 0⟩ s q = s.regs.get64 .rsi :=
    fun s q => by rw [effAddr_base]; simp
  have hm1 : Mem.loadInt t.dmem (effAddr ⟨some (.reg .rsi), none, .int64 0⟩ t
      ⟨restore.toExecutable.addrOf 1, restore.toExecutable.addrOf (1 + 1)⟩) Width.W64.bytes
      = some j := by rwa [ha]
  have hl := (checked_load hm1).mp hstep
  simp only [MachineData.set, checked_done] at hl
  have h2 := hrest _ hl.2
  -- The store.
  obtain ⟨mid, hstep, -⟩ := h2.first_step fun hq => hne 2 _ rfl hq.1.symm
  unfold step1C at hstep
  rw [Profile.step_eq_tree (k := 2) rfl] at hstep
  simp only [Profile.tree] at hstep
  have hs := ((heapStore_checked (by decide) _ _ _ _ (by rwa [ha])).mp hstep).1 0 (by decide)
  rw [ha] at hs
  simp only [BitVec.add_zero] at hs
  exact hx hs

/-! ## A checked specification -/

/-- Stores `rsi` at offset 8 of the 16 bytes at `rdi`. -/
def fill : Program := ⸨prog|
f:
  movq %rsi, 8(%rdi)
  ret
⸩

/-- `fill` writes only the 16 bytes at `rdi` and reads only the return slot. -/
theorem fill_spec [L : WellFormedLayout fill] (ra : Int64) (R : Mem 64 → Prop) :
    CallSpecC fill "f" ra (fun t => (Region t.regs.rsp.toBitVec 8, Region (t.regs.get64 .rdi) 16))
      (fun t => t.dmem =⋆ Owned 16 (t.regs.get64 .rdi) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))
      (fun t s => s.dmem =⋆ Owned 16 (t.regs.get64 .rdi) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))
      := by
  intro t ht
  have h1 : fill.toExecutable.addrOf 1 = L.start := by
    rw [← Profile.addrOf_eq_of_labels (k := 0) (by decide)
      (fun m _ h1 => ⟨"f", by rw [show m = 0 by lia]; rfl⟩), Kraken.Executable.addrOf_zero]
    rfl
  dsimp only
  rw [Profile.entry_pc rfl (by decide), ← h1]
  letI : Kraken.Labels := fill.toExecutable.labels
  have hd : (8 : Int64).toBitVec = .ofNat 64 8 := rfl
  have ha : ∀ (s : MachineData) (q : Std.Rco Int64),
      effAddr ⟨some (.reg .rdi), none, .int64 8⟩ s q = s.regs.get64 .rdi + .ofNat 64 8 :=
    fun s q => by rw [effAddr_base, hd]
  obtain ⟨v, hv⟩ := Profile.loadInt_owned ht (by decide) 8 8 (by decide) (by decide)
  -- The store.
  refine stepC_instr (k := 1) rfl ?_
  simp only [Profile.tree]
  refine (heapStore_checked (by decide) _ _ _ _ (by rw [ha]; exact hv)).mpr
    ⟨by rw [ha, region_offsets]; decide, ?_⟩
  rw [checked_done]
  have hm := Profile.storeInt_owned ht (by decide) 8 8 (by decide)
    (srcValue t ⟨fill.toExecutable.addrOf 1, fill.toExecutable.addrOf (1 + 1)⟩
      (.regOrMem (.reg (.low .rsi .W64)))).toInt
  rw [← ha t ⟨fill.toExecutable.addrOf 1, fill.toExecutable.addrOf (1 + 1)⟩] at hm
  -- The return.
  refine stepC_instr (k := 2) rfl ?_
  rw [sep_comm_l] at hm
  refine (ret_checked _ ra _ _ hm).mpr ⟨fun i hi => .inl ?_, .done _ ⟨rfl, ?_⟩⟩
  · exact (region_add_iff _ (by decide) (by lia)).mpr hi
  · rw [sep_comm_l]
    exact hm

end AsmExternTests.Stores
