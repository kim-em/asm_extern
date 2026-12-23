/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Certificate
import all Kraken.Separation

/-!
# Non-vacuity of `Implements`

`Implements.exists_run`: in the layout
`mkLayout`, whose data starts at `2^32` (a multiple of 16, so the constants are aligned), the state with `rsp = 2^32 - 8 - 8k - argPad k` and
memory holding the `d`-byte reservation, the return address and `k` zero stack argument words, as
one contiguous list of bytes at `rsp - d`, and the constants at `2^32`, satisfies the call
precondition with the empty frame. So a proof of `Implements` is about at least one
execution, which returns.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExtern

/-- The padding a caller places above `k` stack argument words to keep `rsp` 16-byte aligned at
the call: one word when `k` is odd. -/
def argPad (k : Nat) : Nat := 8 * (k % 2)

/-- The entry state of `Implements.exists_run`: `rsp = 2^32 - 8 - 8k - argPad k`; at
`rsp - d` the `d` zero bytes of the reservation, the return address and `k` zero stack argument
words; and at `2^32` the program's data bytes. -/
def entryState (p : Program) (d k : Nat) (ra : Int64) : MachineData :=
  { regs := { rsp := 0xfffffff8 - UInt64.ofNat (8 * k + argPad k) }, df := false,
    dmem := ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++
      stackBytes (List.replicate k 0)).At
      ((0xfffffff8 : BitVec 64) - .ofNat 64 (8 * k + argPad k) - .ofNat 64 d)).union
      ((dataBytes p).At (.ofNat 64 (2 ^ 32))) }

/-- Two byte lists placed `g` bytes apart do not overlap. -/
theorem disjoint_At_gap (bs1 bs2 : List UInt8) (a : BitVec 64) (g : Nat)
    (h_len : bs1.length + g + bs2.length ≤ 2 ^ 64) :
    (bs1.At a).inter (bs2.At (a + .ofNat 64 (bs1.length + g))) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k
  rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  rw [mem_At_iff] at h1 h2; rcases h1 with ⟨i, hi, rfl⟩; rcases h2 with ⟨j, hj, h_eq2⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h_eq2
  have h_cancel := congrArg (fun x => (x - a).toNat) h_eq2
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia),
    Nat.mod_eq_of_lt (by lia)] at h_cancel
  lia

/-- The precondition `SysV.Call d (Consts p ⋆ (StackArgs sa rsp ⋆ emp)) ra`, with `k` zero stack
argument words `sa`, is satisfiable in the layout `mkLayout` for every budget `d ≤ maxStack` and
every `k ≤ maxStackArgs`. -/
theorem call_satisfiable (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) :
    SysV.Call d (@Consts p (mkLayout p hl) ⋆
      (StackArgs (List.replicate k 0) (entryState p d k ra).regs.rsp.toBitVec ⋆ emp)) ra
      (entryState p d k ra) := by
  have hlen : p.length + (dataBytes p).length < 2 ^ 32 := by
    simp only [layoutOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.1.2
  unfold maxStack at hd
  unfold maxStackArgs at hk
  have hpad : argPad k ≤ 8 ∧ (8 * k + argPad k) % 16 = 0 := by unfold argPad; lia
  have hrsp : (entryState p d k ra).regs.rsp.toBitVec =
      (0xfffffff8 : BitVec 64) - .ofNat 64 (8 * k + argPad k) := by
    simp only [entryState, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat]
    rfl
  refine ⟨?_, rfl, ?_⟩
  · show (entryState p d k ra).regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]
    have : (8 * k + argPad k) < 2 ^ 64 := by lia
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; simp; lia)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    simp; lia
  rw [hrsp]
  simp only [sep_emp]
  have hsb : (stackBytes (List.replicate k (0 : UInt64))).length = 8 * k := by simp
  generalize hb : (0xfffffff8 : BitVec 64) - .ofNat 64 (8 * k + argPad k) - .ofNat 64 d = b
  have hdisj := disjoint_At_gap (List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++
      stackBytes (List.replicate k 0)) (dataBytes p) b (argPad k)
    (by simp only [List.length_append, List.length_replicate, Int.toBytes_length, hsb]; lia)
  have h4 : b + BitVec.ofNat 64 ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++
      stackBytes (List.replicate k 0)).length + argPad k) = BitVec.ofNat 64 (2 ^ 32) := by
    simp only [List.length_append, List.length_replicate, Int.toBytes_length, hsb, ← hb]
    bv_omega
  rw [h4] at hdisj
  have hm : (Eq ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++
      stackBytes (List.replicate k 0)).At b) ⋆ Eq ((dataBytes p).At (.ofNat 64 (2 ^ 32))))
      (entryState p d k ra).dmem := by
    rw [← hb]; exact ⟨_, _, rfl, hb ▸ hdisj, rfl, rfl⟩
  have h2 := Mem.At_append_sep (List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt)
    (stackBytes (List.replicate k 0)) b
    (by simp only [List.length_append, List.length_replicate, Int.toBytes_length, hsb]; lia)
  have h3 := Mem.At_append_sep (List.replicate d (0 : UInt8)) (Int.toBytes 8 ra.toBitVec.toInt) b
    (by simp [Int.toBytes_length]; lia)
  simp only [List.length_append, List.length_replicate, Int.toBytes_length] at h2 h3
  have h5 : b + BitVec.ofNat 64 (d + 8) =
      (0xfffffff8 : BitVec 64) - BitVec.ofNat 64 (8 * k + argPad k) + 8 := by
    rw [← hb]; bv_omega
  have h6 : b + BitVec.ofNat 64 d = (0xfffffff8 : BitVec 64) - BitVec.ofNat 64 (8 * k + argPad k) := by
    rw [← hb]; bv_omega
  rw [h5] at h2
  rw [h6] at h3
  rw [h2, h3, sep_assoc, sep_assoc, sep_comm_l] at hm
  have hD : ((@Kraken.Program.toExecutable _ _ p (mkLayout p hl).toLayout).addrOf
      (dataIdx p)).toBitVec = BitVec.ofNat 64 (2 ^ 32) := by
    rw [mkLayout_addrOf_dataIdx]; rfl
  rw [← hb] at hm
  refine sep_mono (fun _ h => h) (fun _ h => Owned.intro (bs := List.replicate d 0) ?_
    List.length_replicate) hm
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  rw [sep_comm] at h
  exact sep_mono (fun _ h => by unfold Consts; rw [hD]; exact h.symm) (fun _ h => h) h

/-- **Non-vacuity of `Implements`.** A proof of `Implements`, for a program meeting
`layoutOk`, yields a well-formed layout, `k` stack argument words and an entry state
satisfying the call precondition (with the empty frame), from which every execution reaches the
return address in a state satisfying the postcondition. This is for a signature whose arguments
require nothing of memory (`hpre`, which `trivial` proves for every signature without object
arguments); for borrowed objects, see `Implements.exists_run_byteArray`. -/
theorem Implements.exists_run {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {d k : Nat} (h : Implements prog entry f d k) (hl : layoutOk prog = true)
    (ra : Int64) (hpre : ∀ t sa, SysVFn.Pre α (entryArgs t sa) ∅ := by intros; trivial) :
    ∃ (_ : WellFormedLayout prog) (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData)
      (sa : List UInt64), sa.length = k ∧
      SysV.Call d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ emp)) ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧
          SysV.Ret d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ emp)) ra t st.data ∧
          SysVFn.Spec f (entryArgs t sa) st.data)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ := by
  obtain ⟨hd, hk, hm, hspec⟩ := h
  letI := mkLayout prog hl
  have ht := call_satisfiable prog hl d k hd hk ra
  refine ⟨mkLayout prog hl, hm, _, _, by simp, ht,
    hspec (constsAligned_of_mod16 (by rw [mkLayout_addrOf_dataIdx]; rfl)) emp ra
      (List.replicate k 0) (by simp) _ ⟨ht.1, ht.2.1, ?_⟩⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hm => ⟨hm, ?_⟩) h) h) h) ht.2.2
  have hm' : m = ∅ := hm
  subst hm'
  exact hpre _ _

/-- Non-vacuity of the certificate. -/
theorem Certified.exists_run {α : Sort u} [SysVFn α] {lit : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} {caps : Profile.Caps} (c : Certified lit entry f stack stackArgs caps) (ra : Int64)
    (hpre : ∀ t sa, SysVFn.Pre α (entryArgs t sa) ∅ := by intros; trivial) :
    ∃ (_ : WellFormedLayout lit) (hm : entry ∈ Kraken.Program.labels lit) (t : MachineData)
      (sa : List UInt64), sa.length = stackArgs ∧
      SysV.Call stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ emp)) ra t ∧
      Eventually (step1 lit.toExecutable)
        (fun st => st.pc = ra ∧
          SysV.Ret stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ emp)) ra t st.data ∧
          SysVFn.Spec f (entryArgs t sa) st.data)
        ⟨t, (lit.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ :=
  c.implements.exists_run c.layout ra hpre

end AsmExtern
