/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import Kraken.Tactics
public import Kraken.X64.Sep
public import AsmExtern.ABI.FloatStep
public import AsmExtern.ABI.StackStep
public import AsmExtern.ABI.Object
public import AsmExtern.ObjRead
public import Kraken.SeparationTactics
public import AsmExtern.Block
public import AsmExtern.BlockC
import all Kraken.Separation
public meta import Lean.Elab.Tactic.Grind.Main

/-!
# `asm_exec`: the calling convention, discharged once

`asm_exec` proves the System V part of a goal `Implements prog entry f`, for a leaf routine, and
leaves only the functional goal or goals.

The steps are those of a proof by hand (`tests/AsmExternTests/Double.lean` keeps one):

1. `Implements.intro` with the budget of the goal, then `CallSpec` and the entry state `t`;
2. Kraken's `kstep` from the entry to the `ret`, one instruction at a time. At a conditional jump
   or a `cmov` `kstep` stops at an `if`; `asm_exec` splits it, records the condition as a
   hypothesis `hb₁`, `hb₂`, …, and steps each side. The two sides of a branch are joined again
   at its immediate post-dominator (the first instruction that every path from the branch
   reaches), so that the paths do not multiply: a register that the two sides leave with
   different values `a` and `b` becomes a variable `x` with `hx : x = if c then a else b` (or
   `c → x = a` and `¬c → x = b` when the values mention what one side alone introduced). The
   value that an instruction writes to a register is named after it, `rax₁`, `rax₂`, …;
3. on every path, the return address, `rsp`, the direction flag, the callee-saved registers and the
   caller's memory;
4. the functional goal `SysVFn.Spec f (entryArgs t) s`: each argument is introduced under the name
   of the prototype's binder, its register is replaced by it, and the goal becomes an equation in
   `BitVec`. The named values stay variables, each with its definition as a hypothesis
   (`hrax₁ : rax₁ = …`, put in the form of `asm_clean`), so that the goal and each definition are
   small; a value used once, or only in the conditions of `if`s (the difference a `cmp`
   computes), is substituted into its use. The machine state is cleared where the goal no longer
   mentions it.

A routine with a `Float32` or `Float` argument or result, an object or stack argument, a stack
budget, constants or a memory operand is started with `Implements.introConsts` (or
`Implements.introArgs`, `Implements.introObj`), and the steps are the same, with the routine's
constants in the frame (`h_consts`), and with loads from memory. At an SSE load
(`movss`/`movsd`/`movd` from memory), where `kstep` stops, `asm_exec` rewrites it with
`FloatStep.load_consts`, which reads the bytes at the load's offset from the start of the
constants. At an integer `mov` from memory, `kstep` applies its own load lemma and stops at its
premise, the bytes at the address, which `asm_exec` proves with `FloatStep.consts_slice`. A
program with a `movaps`, `movapd`, `movdqa` or `pcmpeqb` load is started with the `Aligned` form
of the intro theorem, whose hypothesis `ConstsAligned` gives the alignment of the constants
(`FloatStep.aligned_at_code`), and its loads are rewritten with `FloatStep.loadAvx_consts`, whose
alignment premise follows from it. A `movdqu` load, which does not check alignment, is rewritten
with `Exec.movdqu_consts`, or with `Exec.movdqu_obj` from an object. In all cases the side
condition, that the access lies inside the constants, is the bounds goal of the load: `asm_exec`
normalizes it to arithmetic on the registers that form the address, tries `lia` and `asm_lia`, and leaves it, tagged `bound`, if they do not close it. The
functional goal of a `Float32` result is an equation on the low 32 bits of `xmm0`.

With borrowed object arguments, the statement is started with
`Implements.introObj`, and each object's value `x` is introduced under the binder's name with
its fact `h_x : X.At p x t.dmem` about the entry memory. A load from an object reads the field
or element its address points to (`pickObj`), reads back as that field's number or that element
(`readBack`), and its bounds goal is tried with the branch conditions put in terms of the
objects' fields. A load outside the object's footprint is an error (`outsideFoot`).

`asm_exec` then tries to close each functional goal with `simp` (unfolding the prototype),
`simp_all` with the comparison lemmas of the fixed-width types, and `decide`, each within a small
heartbeat budget, and leaves the goals they do not close.
## Blocks

On a goal `Block p start exits P Q` (`AsmExtern/Block.lean`), `asm_exec` runs the same way from
`start` (by `Block.intro`, with the entry state `s` and `h_pre : P s`, split into `h_pre₁`,
`h_pre₂`, … at its conjunctions) and stops each path at the first exit it reaches, where it
applies `Block.exit_label`, `Block.exit_idx` or `Block.exit_ret`. A precondition
`Writes t s regs` gives the state `s` itself; one about memory, `(Eq (bs.At a) ⋆ R) s.dmem` or an
object fact `X.At p x s.dmem` (with its bounds as `h_preᵢ_1`, `h_preᵢ_2`, `h_preᵢ_3`), is read by
the loads as an object argument is; `(Consts p ⋆ R) s.dmem` is the constants (`h_consts`). The
postcondition at each exit is unfolded (`Writes`, `Keeps`), split into one goal per register or
fact, put over the named values as an equation of bits, and closed where `asm_close` or the
closers above close it.

`asm_exec using h₁, h₂, …`, on a `Block` or an `Implements` goal, takes block specs (proofs of
`Block p start' exits' P' Q'`). Where a path reaches the start of one, it applies the spec
(`Block.apply_at`) instead of running the region: the spec's precondition is a goal (closed if it
can be, otherwise left first, tagged `pre`), and the path continues from each of the spec's exits,
in the state the postcondition gives: with `Writes`, that state; otherwise the state's fields as
variables (`rax₃`, …), with the equations of the postcondition for them substituted (`Keeps`
gives the frame) and its other facts as hypotheses `h_blk₁`, `h_blk₂`, …. A spec at a loop's head, proved by `Block.loop`, lets
`asm_exec` prove a routine with a loop.

## Checked blocks

On a goal `BlockC rd wr p start exits P Q` (`AsmExtern/BlockC.lean`), `asm_exec` runs the block
as it runs a `Block`, over the checked step, and each instruction in two parts (`stepC_at`): its
data requests, reduced to one span condition `SpanAt A addr n` per load or store, and then the
step itself. A span condition is stated as arithmetic, `(addr - b).toNat + n ≤ len` for a
conjunct `Region b len` of the span whose base `b` (or an expression that a hypothesis equates
to `b`, such as `s.regs.rdi.toBitVec = r`) is a summand of the address; `lia` and `asm_lia` close
it where they can, and otherwise it is left first, tagged `span`. A store to the bytes `bs` of a
separating fact of the precondition, `(… ⋆ Eq (bs.At base) ⋆ …) s.dmem`, replaces them in the fact
(`obj_store`: `bs.take N ++ (Int.toBytes n v ++ bs.drop (N + n))`), and the memory after it is a
fresh variable `m₁`, `m₂`, …; a later load at the same offset and width reads the stored value
(`slice_store`). `h_out : Outside wr s.dmem mₖ` records that memory outside the write span is that
of the block's start, and closes the memory part of a postcondition `KeepsOut wr s s'`. A loop
that stores is `BlockC.loopMem` of a checked block for one iteration, and `BlockC.callSpec` turns a
checked block from the entry to the `ret`s into a `CallSpecC`. In a checked block `asm_exec`
handles integer loads and stores and instructions without a memory operand; `asm_exec using`
takes checked specs only, and does not extend `h_out` past them.
-/

open Lean Meta Elab Tactic
open Kraken.X64 Kraken.X64.Stack

public section

namespace AsmExtern

/-- `Holds`, unfolded: the low `width` bits of the register are the encoding. -/
theorem holds_iff_setWidth {α : Type} [SysVScalar α] (r : UInt64) (v : α) :
    Holds r v ↔ r.toBitVec.setWidth (SysVScalar.width α) = SysVScalar.encode v := .rfl

/-- A register holds a `USize` exactly when it is its zero extension. -/
theorem holds_usize (r : UInt64) (x : USize) : Holds r x ↔ r = x.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toUInt64.toBitVec ↔ _
  rw [BitVec.setWidth_eq, UInt64.toBitVec_inj]

/-- A register holds an `Int64` exactly when it is its bits. -/
theorem holds_int64_eq (r : UInt64) (x : Int64) : Holds r x ↔ r = x.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toBitVec ↔ _
  rw [BitVec.setWidth_eq, ← Int64.toBitVec_toUInt64, UInt64.toBitVec_inj]

/-- A register holds an `ISize` exactly when it is its sign extension. -/
theorem holds_isize (r : UInt64) (x : ISize) : Holds r x ↔ r = x.toInt64.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toInt64.toBitVec ↔ _
  rw [BitVec.setWidth_eq, ← Int64.toBitVec_toUInt64, UInt64.toBitVec_inj]

/-- A conjunct of a separating conjunction, pinned to the part of memory it holds in. -/
theorem sep_pin {P Q : Mem 64 → Prop} {M : Mem 64} (h : (P ⋆ Q) M) :
    ∃ b, Q b ∧ (P ⋆ fun x => x = b ∧ Q x) M := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := h
  exact ⟨b, hb, a, b, hu, hd, ha, rfl, hb⟩

/-- `Implements` for a routine with object arguments, a stack budget and stack arguments: in every
layout in which the constants are aligned, the frame is `Consts prog ⋆ (StackArgs sa rsp ⋆ R)`,
and a part `m'` of every memory that `R` holds in holds what the arguments require
(`SysVFn.Pre`). The objects stay readable after the routine's stores, which leave the frame `R`
alone. -/
theorem Implements.introObjArgsAligned {α : Sort u} [SysVFn α] {prog : Program}
    {entry : Kraken.Label} {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [Kraken.WellFormedLayout prog], ConstsAligned prog →
      ∀ (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64), sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t ∧
          ∃ m', SysVFn.Pre α (entryArgs t sa) m' ∧ ∀ m, R m → Part m' m)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h) :
    Implements prog entry f stack stackArgs :=
  Implements.introAligned hd hk h fun hcal R ra sa hsa t ht => by
    obtain ⟨hal, hdf, hm⟩ := ht
    simp only [← Std.ExtHashMap.sep_assoc] at hm
    obtain ⟨b, ⟨-, hP⟩, hm⟩ := sep_pin hm
    simp only [Std.ExtHashMap.sep_assoc] at hm
    exact eventually_weaken _ _ _ _ (fun _ hst => ⟨hst.1, SysV.Ret.frame_mono (fun _ =>
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ => Std.ExtHashMap.sep_mono (fun _ h => h)
        fun _ (h : _ = b ∧ _) => h.2.1)) hst.2.1, hst.2.2⟩)
      (spec hcal (fun x => x = b ∧ WithPre R (SysVFn.Pre α (entryArgs t sa)) x) ra sa hsa t
        ⟨⟨hal, hdf, hm⟩, b, hP, fun m hm => hm.1 ▸ ⟨Std.ExtHashMap.emp, by rw [Std.ExtHashMap.sep_emp]⟩⟩)

/-- `Implements.introObjArgsAligned`, for a proof that holds in every layout. This is the form
`asm_exec` starts from when the routine has object arguments and a stack budget or stack
arguments, unless the program's constants need alignment. -/
theorem Implements.introObjArgs {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (hd : stack ≤ maxStack := by decide)
    (hk : stackArgs ≤ maxStackArgs := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [Kraken.WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) (sa : List UInt64),
      sa.length = stackArgs →
      CallSpec prog entry ra
        (fun t => SysV.Call stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t ∧
          ∃ m', SysVFn.Pre α (entryArgs t sa) m' ∧ ∀ m, R m → Part m' m)
        (fun t s => SysV.Ret stack (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t s ∧
          SysVFn.Spec f (entryArgs t sa) s) h) :
    Implements prog entry f stack stackArgs :=
  Implements.introObjArgsAligned hd hk h fun _ => spec

namespace Exec

/-- A branch of the routine: both sides of an `if` in Kraken's effects. -/
theorem all_ite {Data : Type} {P : Kraken.MachineState Data → Prop} {c : Prop} [Decidable c]
    {a b : Kraken.Effects Data} (ha : c → a.All P) (hb : ¬c → b.All P) :
    (if c then a else b).All P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- `G f`, from `G x` for every `x` equal to `f` (`generalizeProto`). -/
theorem gen_at.{u} {α : Sort u} (f : α) (G : α → Prop) (h : ∀ x, f = x → G x) : G f := h f rfl

theorem all_ite_pos {Data : Type} {P : Kraken.MachineState Data → Prop} {c : Prop} [Decidable c]
    {a b : Kraken.Effects Data} (h : c) (ha : a.All P) : (if c then a else b).All P := by
  split
  · exact ha
  · exact absurd h ‹_›

theorem all_ite_neg {Data : Type} {P : Kraken.MachineState Data → Prop} {c : Prop} [Decidable c]
    {a b : Kraken.Effects Data} (h : ¬c) (hb : b.All P) : (if c then a else b).All P := by
  split
  · exact absurd ‹_› h
  · exact hb

theorem all_ite_true {Data : Type} {P : Kraken.MachineState Data → Prop}
    {a b : Kraken.Effects Data} (ha : a.All P) : (if True then a else b).All P := ha

theorem all_ite_false {Data : Type} {P : Kraken.MachineState Data → Prop}
    {a b : Kraken.Effects Data} (hb : b.All P) : (if False then a else b).All P := hb

/-- Writing the low bits of a register (`sete %al`, `movl`) and reading them back. -/
theorem setWidth_replaceLow {w n : Nat} (r : BitVec w) (b : BitVec n) (h : n ≤ w) :
    (r.replaceLow b).setWidth n = b := by
  ext i hi
  simp only [BitVec.replaceLow, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [show (r.drop n).append b = r.drop n ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]
  lia

/-- The low bits of a value joined from two paths: the low bits of each. -/
theorem setWidth_ite {w : Nat} (n : Nat) (c : Prop) [Decidable c] (a b : BitVec w) :
    (if c then a else b).setWidth n = if c then a.setWidth n else b.setWidth n := by
  split <;> rfl

theorem setWidth_replaceLow_8 (r : BitVec 64) (b : BitVec 8) : (r.replaceLow b).setWidth 8 = b :=
  setWidth_replaceLow r b (by decide)

theorem setWidth_replaceLow_16 (r : BitVec 64) (b : BitVec 16) :
    (r.replaceLow b).setWidth 16 = b :=
  setWidth_replaceLow r b (by decide)

theorem setWidth_replaceLow_32 (r : BitVec 64) (b : BitVec 32) :
    (r.replaceLow b).setWidth 32 = b :=
  setWidth_replaceLow r b (by decide)

/-- A register read at width `n`, as Kraken writes it. -/
theorem ofNat_toNat_uint64 (n : Nat) (r : UInt64) :
    BitVec.ofNat n r.toNat = r.toBitVec.setWidth n := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

/-- A word read back from its bytes. -/
theorem ofNat_toNat_uint64_64 (r : UInt64) : BitVec.ofNat 64 r.toNat = r.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The byte that `setcc` writes. -/
theorem ofNat_toNat_bool (b : Bool) : BitVec.ofNat 8 b.toNat = b.toUInt8.toBitVec := by
  cases b <;> rfl

theorem toUInt8_toBitVec_inj (a b : Bool) : a.toUInt8.toBitVec = b.toUInt8.toBitVec ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The carry flag of `sub` and `cmp`, as Kraken computes it, is the unsigned comparison. -/
theorem borrow_eq {w : Nat} (x y : BitVec w) :
    (((x - y).toNat : Int) != (x.toNat : Int) - (y.toNat : Int)) = decide (x < y) := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.lt_def, BitVec.toNat_sub]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by lia)]
    simp only [h, decide_true, bne_iff_ne, ne_eq]; lia
  · rw [show 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w by lia,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
    simp only [h, decide_false, bne_eq_false_iff_eq]; lia

/-- The test of an instruction's width (`w == .W8` in `mul`), decided. -/
theorem width_beq (a b : Width) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-! The width tests of Kraken's semantics (`w == .W8` in `mul`), for `kstep`: each pair of
widths, decided. -/

theorem width_beq_W8_W8 : ((Width.W8 == Width.W8) = true) = True := by decide
theorem width_beq_W8_W16 : ((Width.W8 == Width.W16) = true) = False := by decide
theorem width_beq_W8_W32 : ((Width.W8 == Width.W32) = true) = False := by decide
theorem width_beq_W8_W64 : ((Width.W8 == Width.W64) = true) = False := by decide
theorem width_beq_W16_W8 : ((Width.W16 == Width.W8) = true) = False := by decide
theorem width_beq_W16_W16 : ((Width.W16 == Width.W16) = true) = True := by decide
theorem width_beq_W16_W32 : ((Width.W16 == Width.W32) = true) = False := by decide
theorem width_beq_W16_W64 : ((Width.W16 == Width.W64) = true) = False := by decide
theorem width_beq_W32_W8 : ((Width.W32 == Width.W8) = true) = False := by decide
theorem width_beq_W32_W16 : ((Width.W32 == Width.W16) = true) = False := by decide
theorem width_beq_W32_W32 : ((Width.W32 == Width.W32) = true) = True := by decide
theorem width_beq_W32_W64 : ((Width.W32 == Width.W64) = true) = False := by decide
theorem width_beq_W64_W8 : ((Width.W64 == Width.W8) = true) = False := by decide
theorem width_beq_W64_W16 : ((Width.W64 == Width.W16) = true) = False := by decide
theorem width_beq_W64_W32 : ((Width.W64 == Width.W32) = true) = False := by decide
theorem width_beq_W64_W64 : ((Width.W64 == Width.W64) = true) = True := by decide

attribute [ksimp] width_beq_W8_W8 width_beq_W8_W16 width_beq_W8_W32 width_beq_W8_W64 width_beq_W16_W8 width_beq_W16_W16 width_beq_W16_W32 width_beq_W16_W64 width_beq_W32_W8 width_beq_W32_W16 width_beq_W32_W32 width_beq_W32_W64 width_beq_W64_W8 width_beq_W64_W16 width_beq_W64_W32 width_beq_W64_W64

/-- A remainder of a number below twice the divisor. -/
theorem mod_of_lt_two_mul {k N : Nat} (h : k < 2 * N) : k % N = if k < N then k else k - N := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]

/-- The carry flag of `sbb`, with carry in `c`: whether `x < y + c`. -/
theorem sbb_borrow_eq {w : Nat} (x y : BitVec w) (c : Bool) :
    (((x - y - BitVec.ofNat w c.toNat).toNat : Int) != (x.toNat : Int) - (y.toNat : Int) -
      (c.toNat : Int)) = decide (x.toNat < y.toNat + c.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  have hN : 0 < 2 ^ w := Nat.two_pow_pos w
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  generalize 2 ^ w = N at *
  generalize c.toNat = c at *
  rw [mod_of_lt_two_mul (k := N - y.toNat + x.toNat) (by lia)]
  rcases Nat.lt_or_ge c N with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split <;> rw [mod_of_lt_two_mul (by lia)] <;> split <;> lia
  · have : N = 1 := by lia
    subst this
    simp only [Nat.mod_one]; lia

/-- A two-word comparison (`cmp` of the low words, `sbb` of the high words): the high word
of `a` is below that of `b` plus the borrow of the low words exactly when `a < b` as numbers of
two words. -/
theorem lt_add_borrow_iff {w : Nat} (a₀ a₁ b₀ b₁ : BitVec w) :
    a₁.toNat < b₁.toNat + (decide (a₀ < b₀)).toNat ↔
      a₁.toNat * 2 ^ w + a₀.toNat < b₁.toNat * 2 ^ w + b₀.toNat := by
  have ha := a₀.isLt; have hb := b₀.isLt
  generalize hN : 2 ^ w = N at *
  by_cases h : a₀ < b₀
  · rw [BitVec.lt_def] at h
    simp only [BitVec.lt_def, h, decide_true, Bool.toNat_true]
    constructor
    · intro h1
      have : a₁.toNat * N ≤ b₁.toNat * N := Nat.mul_le_mul_right _ (by lia)
      lia
    · intro h1
      rcases Nat.lt_or_ge b₁.toNat a₁.toNat with h2 | h2
      · have : (b₁.toNat + 1) * N ≤ a₁.toNat * N := Nat.mul_le_mul_right _ h2
        rw [Nat.add_mul, Nat.one_mul] at this; lia
      · lia
  · rw [BitVec.lt_def] at h
    simp only [BitVec.lt_def, h, decide_false, Bool.toNat_false, Nat.add_zero]
    constructor
    · intro h1
      have : (a₁.toNat + 1) * N ≤ b₁.toNat * N := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at this; lia
    · intro h1
      rcases Nat.lt_or_ge a₁.toNat b₁.toNat with h2 | h2
      · exact h2
      · have : b₁.toNat * N ≤ a₁.toNat * N := Nat.mul_le_mul_right _ h2
        lia

/-- The high word of `mul` (`rdx`): the product divided by `2 ^ w`. -/
theorem mul_hi_eq {w : Nat} (n : Nat) (a b : BitVec w) :
    BitVec.ofInt n (((a.toNat : Int) * (b.toNat : Int)) >>> w) =
      BitVec.ofNat n (a.toNat * b.toNat / 2 ^ w) := by
  rw [← Int.natCast_mul, Int.shiftRight_eq_div_pow, ← Int.natCast_ediv,
    BitVec.ofInt_natCast]

/-- The product of `mulx` in its low word, from the integer product. -/
theorem mul_lo_eq {w : Nat} (n : Nat) (a b : BitVec w) :
    BitVec.ofInt n ((a.toNat : Int) * (b.toNat : Int)) = BitVec.ofNat n (a.toNat * b.toNat) := by
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]

/-! ### Carry chains and the double-word product

The carry out of `adc`, `adcx` and `adox` with carry in `c` is Kraken's
`(v.toNat : Int) != a.toNat + b.toNat + c.toNat`, for the sum `v = a + b + c`. Where `asm_exec`
substitutes the sum, `asm_clean` rewrites the carry to
`decide (2 ^ w ≤ a.toNat + b.toNat + c.toNat)` (`adc_carry_eq`). Where the sum is a named value
`v` with its definition `h`, `adc_carry h` states the sum and its carry as one equation over
`Nat`, `v.toNat + 2 ^ w * carry = a.toNat + b.toNat + c.toNat`, for `lia`. The two words of the
product of `mulx` satisfy `hi.toNat * 2 ^ w + lo.toNat = a.toNat * b.toNat` (`mulx_split`;
`mul_split` for `mul`), with `hi.toNat ≤ 2 ^ w - 2` (`mulx_hi_le`). `addmul_limb` is one limb of
`addmul_1`, whose carries run in two chains, through `CF` (`adcx`) and `OF` (`adox`).
`submul_limb` is one limb of `submul_1`, which runs the second chain on complemented limbs.
`carry_lt_of_eq` bounds the carry at the end of such a loop. -/

/-- The carry of `adc`, `adcx` and `adox` with carry in `c`: the sum does not fit in `w` bits. -/
theorem adc_carry_eq {w : Nat} (x y : BitVec w) (c : Bool) :
    (((x + y + BitVec.ofNat w c.toNat).toNat : Int) != (x.toNat : Int) + (y.toNat : Int) +
      (c.toNat : Int)) = decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize 2 ^ w = N at *
  rw [Nat.mod_add_mod, Nat.add_mod_mod, mod_of_lt_two_mul (by lia)]
  split <;> lia

/-- The sum of `adc`, `adcx` or `adox` with carry in `c`, named `r`, and its carry, as one
equation over `Nat`. -/
theorem adc_carry {w : Nat} {r x y : BitVec w} {c : Bool}
    (h : r = x + y + BitVec.ofNat w c.toNat) :
    r.toNat + 2 ^ w * ((r.toNat : Int) != (x.toNat : Int) + (y.toNat : Int) +
      (c.toNat : Int)).toNat = x.toNat + y.toNat + c.toNat := by
  subst h
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rw [adc_carry_eq]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize 2 ^ w = N at *
  rw [Nat.mod_add_mod, Nat.add_mod_mod, mod_of_lt_two_mul (by lia)]
  by_cases hS : x.toNat + y.toNat + c.toNat < N
  · simp [hS, Nat.not_le.mpr hS]
  · simp [hS, Nat.not_lt.mp hS]

/-- The high word of a product of two words fits in a word. -/
theorem toNat_mul_hi {w : Nat} (a b : BitVec w) :
    (BitVec.ofNat w (a.toNat * b.toNat / 2 ^ w)).toNat = a.toNat * b.toNat / 2 ^ w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.isLt b.isLt))]

/-- The two halves of the product of `mul`: the high word (`rdx`) and the low word (`rax`). -/
theorem mul_split {w : Nat} (a b : BitVec w) :
    (BitVec.ofNat w (a.toNat * b.toNat / 2 ^ w)).toNat * 2 ^ w + (a * b).toNat =
      a.toNat * b.toNat := by
  rw [toNat_mul_hi, BitVec.toNat_mul, Nat.div_add_mod']

/-- The two halves of the product of `mulx`, from the integer product `v` that `asm_exec` names:
the high word `v >>> w` and the low word `v`, both modulo `2 ^ w`. -/
theorem mulx_split {w : Nat} {v : Int} {a b : BitVec w} (hv : v = (a.toNat : Int) * b.toNat) :
    (BitVec.ofInt w (v >>> w)).toNat * 2 ^ w + (BitVec.ofInt w v).toNat = a.toNat * b.toNat := by
  subst hv
  rw [mul_hi_eq, mul_lo_eq, toNat_mul_hi, BitVec.toNat_ofNat, Nat.div_add_mod']

/-- The high word of the product is at most `2 ^ w - 2`. -/
theorem mulx_hi_le {w : Nat} {v : Int} {a b : BitVec w} (hv : v = (a.toNat : Int) * b.toNat) :
    (BitVec.ofInt w (v >>> w)).toNat ≤ 2 ^ w - 2 := by
  subst hv
  rw [mul_hi_eq, toNat_mul_hi]
  have ha := a.isLt; have hb := b.isLt
  generalize 2 ^ w = N at *
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have : a.toNat = 0 := by lia
    simp [this]
  · have h₁ : a.toNat * b.toNat ≤ (N - 1) * (N - 1) := Nat.mul_le_mul (by lia) (by lia)
    have h₂ : (N - 1) * (N - 1) < (N - 1) * N := (Nat.mul_lt_mul_left (by lia)).mpr (by lia)
    have := (Nat.div_lt_iff_lt_mul (by lia)).mpr (Nat.lt_of_le_of_lt h₁ h₂)
    lia

/-- One limb of `addmul_1`: the product `a * b` of `mulx`, its low word plus the carry limb `c`
and `CF` (`adcx`), then plus the limb `m` and `OF` (`adox`). The limb `s₂` and the carry out,
the high word plus the two carry flags, are the sum `a * b + m + (c + CF + OF)`. -/
theorem addmul_limb {w : Nat} {v : Int} {a b c m s₁ s₂ : BitVec w} {cf of : Bool}
    (hv : v = (a.toNat : Int) * b.toNat)
    (h₁ : s₁ = c + BitVec.ofInt w v + BitVec.ofNat w cf.toNat)
    (h₂ : s₂ = m + s₁ + BitVec.ofNat w of.toNat) :
    s₂.toNat + 2 ^ w * ((BitVec.ofInt w (v >>> w)).toNat +
      ((s₁.toNat : Int) != (c.toNat : Int) + ((BitVec.ofInt w v).toNat : Int) +
        (cf.toNat : Int)).toNat +
      ((s₂.toNat : Int) != (m.toNat : Int) + (s₁.toNat : Int) + (of.toNat : Int)).toNat) =
      a.toNat * b.toNat + m.toNat + (c.toNat + cf.toNat + of.toNat) := by
  have e₁ := adc_carry h₁
  have e₂ := adc_carry h₂
  have e := mulx_split hv
  rw [Nat.mul_add, Nat.mul_add, ← e, Nat.mul_comm (2 ^ w)]
  lia

/-- One limb of `submul_1`, in the complement form `m - p - b = ~(~m + p + b)`: the product
`a * b` of `mulx`, its low word plus the carry limb `c` and `CF` (`adcx`), then plus the
complement of the limb `m` and `OF` (`adox`). The complement of the sum `s₂` is the limb of
`m - (a * b + (c + CF + OF))`, and the borrow out is the high word plus the two carry flags. -/
theorem submul_limb {w : Nat} {v : Int} {a b c m s₁ s₂ : BitVec w} {cf of : Bool}
    (hv : v = (a.toNat : Int) * b.toNat)
    (h₁ : s₁ = c + BitVec.ofInt w v + BitVec.ofNat w cf.toNat)
    (h₂ : s₂ = s₁ + ~~~m + BitVec.ofNat w of.toNat) :
    (~~~s₂).toNat + (a.toNat * b.toNat + (c.toNat + cf.toNat + of.toNat)) =
      m.toNat + 2 ^ w * ((BitVec.ofInt w (v >>> w)).toNat +
        ((s₁.toNat : Int) != (c.toNat : Int) + ((BitVec.ofInt w v).toNat : Int) +
          (cf.toNat : Int)).toNat +
        ((s₂.toNat : Int) != (s₁.toNat : Int) + ((~~~m).toNat : Int) + (of.toNat : Int)).toNat) := by
  have e₁ := adc_carry h₁
  have e₂ := adc_carry h₂
  have e := mulx_split hv
  have hm : (~~~m).toNat = 2 ^ w - 1 - m.toNat := BitVec.toNat_not
  have hs : (~~~s₂).toNat = 2 ^ w - 1 - s₂.toNat := BitVec.toNat_not
  have := m.isLt; have := s₂.isLt
  rw [Nat.mul_add, Nat.mul_add, ← e, Nat.mul_comm (2 ^ w)]
  lia

/-- The carry `C` out of a sum `R + v * X` of numbers `R, X < B` and `v < N`, kept as
`R' + B * C`, is below `N`: at the end of `mul_1`, `addmul_1` or `submul_1` it fits in a limb. -/
theorem carry_lt_of_eq {B N R R' X C v : Nat} (hR : R < B) (hX : X < B) (hv : v < N)
    (h : R' + B * C = R + v * X) : C < N := by
  have h₁ : v * X ≤ v * (B - 1) := Nat.mul_le_mul_left _ (by lia)
  have h₂ : (v + 1) * (B - 1) ≤ N * (B - 1) := Nat.mul_le_mul_right _ (by lia)
  rw [Nat.succ_mul] at h₂
  have h₃ : B * C < B * N := by
    rw [Nat.mul_comm B N]
    have : N * (B - 1) + N = N * B := by
      rw [← Nat.mul_succ]; congr 1; lia
    lia
  exact Nat.lt_of_mul_lt_mul_left h₃

theorem beq_uint8 (x y : UInt8) : (x == y) = (x.toBitVec == y.toBitVec) := rfl
theorem beq_uint16 (x y : UInt16) : (x == y) = (x.toBitVec == y.toBitVec) := rfl
theorem beq_uint32 (x y : UInt32) : (x == y) = (x.toBitVec == y.toBitVec) := rfl
theorem beq_uint64 (x y : UInt64) : (x == y) = (x.toBitVec == y.toBitVec) := rfl

/-! ### Loads from objects -/

/-- An offset `x * c` into bytes that a load reads `n` of, at most `L ≤ 2 ^ 64`: the product
does not wrap. -/
theorem toNat_mul_of_le {x : BitVec 64} {c n L : Nat} (hc : c < 2 ^ 64) (hL : L ≤ 2 ^ 64)
    (hn : 0 < n) (h : c * x.toNat + n ≤ L) : (x * BitVec.ofNat 64 c).toNat = c * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by lia)]
  lia

/-- An offset `x * c + k`, as `toNat_mul_of_le`. -/
theorem toNat_mul_add_of_le {x : BitVec 64} {c k n L : Nat} (hc : c < 2 ^ 64) (hk : k < 2 ^ 64)
    (hL : L ≤ 2 ^ 64) (hn : 0 < n) (h : c * x.toNat + k + n ≤ L) :
    (x * BitVec.ofNat 64 c + BitVec.ofNat 64 k).toNat = c * x.toNat + k := by
  rw [BitVec.toNat_add, toNat_mul_of_le hc hL (n := k + n) (by lia) (by lia), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by lia)]

theorem obj_slice_ex {bs : List UInt8} {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr o : BitVec 64}
    (ho : addr - base = o) {N : Nat} (hN : o.toNat = N) {n : Nat} (h_in : N + n ≤ bs.length) :
    ∃ R' : Mem 64 → Prop, m =⋆ Eq (((bs.drop N).take n).At addr) ⋆ R' := by
  subst ho hN
  exact FloatStep.consts_slice_ex h_mem h_len h_in

/-- The bytes at `addr`, at offset `o` into bytes `bs` that memory holds at `base`, with `N` the
number of `o` (`o.toNat`, or `c * x.toNat + k` for an index `o = x * c + k` that does not wrap):
the premise of `kstep`'s load lemma at an integer load from an object. -/
theorem obj_slice {bs : List UInt8} {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr o : BitVec 64}
    (ho : addr - base = o) {N : Nat} (hN : o.toNat = N) {n : Nat} (h_in : N + n ≤ bs.length) :
    m =⋆ Eq (((bs.drop N).take n).At addr) ⋆
      Classical.choose (obj_slice_ex h_mem h_len ho hN h_in) :=
  Classical.choose_spec (obj_slice_ex h_mem h_len ho hN h_in)

/-- `FloatStep.load_consts` at offset `o` into bytes `bs` that memory holds at `base`, with `N`
as for `obj_slice`: an SSE load from an object. -/
theorem load_obj (s : MachineData) (addr base : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (hm : s.dmem = m)
    (h_len : bs.length ≤ 2 ^ 64) {o : BitVec 64} (ho : addr - base = o) {N : Nat}
    (hN : o.toNat = N) (h_in : N + w.bytes ≤ bs.length) :
    MachineData.load s addr w ret =
      Kraken.require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret (.ofInt w.bits (Int.ofBytes ((bs.drop N).take w.bytes))) s) := by
  subst ho hN
  exact FloatStep.load_consts s addr base w ret bs R m h_mem hm h_len h_in

/-- A vector load without the alignment check (`movdqu`) from bytes `bs` that memory holds at
`base`, at offset `addr - base`: one read, then the bytes there. -/
theorem movdqu_consts (s : MachineData) (addr base : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (hm : s.dmem = m)
    (h_len : bs.length ≤ 2 ^ 64) (h_in : (addr - base).toNat + w.bytes ≤ bs.length) :
    MachineData.loadAvx s addr w ret =
      Kraken.require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret (.ofInt _ (Int.ofBytes ((bs.drop (addr - base).toNat).take w.bytes))) s) := by
  subst hm
  obtain ⟨R', hR'⟩ := FloatStep.consts_slice_ex h_mem h_len h_in
  have hw : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  simp only [MachineData.loadAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Mem.loadInt_sep _ addr w.bytes R' s.dmem hR' (FloatStep.slice_length h_in) hw]

/-- `movdqu_consts` at offset `o` into bytes `bs` that memory holds at `base`: a 16-byte load
from an object. -/
theorem movdqu_obj (s : MachineData) (addr base : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (hm : s.dmem = m)
    (h_len : bs.length ≤ 2 ^ 64) {o : BitVec 64} (ho : addr - base = o) {N : Nat}
    (hN : o.toNat = N) (h_in : N + w.bytes ≤ bs.length) :
    MachineData.loadAvx s addr w ret =
      Kraken.require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret (.ofInt _ (Int.ofBytes ((bs.drop N).take w.bytes))) s) := by
  subst ho hN
  exact movdqu_consts s addr base w ret bs R m h_mem hm h_len h_in

theorem toBytes_take (n : Nat) (x : Int) : (Int.toBytes n x).take n = Int.toBytes n x :=
  List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl _)

/-- A byte read: the byte at the offset, or `0` past the end. -/
theorem ofInt_ofBytes_take_one (bs : List UInt8) :
    BitVec.ofInt 8 (Int.ofBytes (bs.take 1)) = (bs[0]?.getD 0).toBitVec := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [List.take_succ_cons, List.take_zero, Int.ofBytes_cons, List.getElem?_cons_zero,
      Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    have := b.toNat_lt
    simp only [Int.ofBytes, List.foldr_nil, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
      UInt8.toNat_toBitVec]
    lia

/-- A word field, read back: its value modulo `2 ^ 64`. -/
theorem ofInt_ofBytes_toBytes (x : Int) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x)) = BitVec.ofInt 64 x := by
  rw [ofBytes_toBytes, Int.take]
  simp [BitVec.ofInt]

/-- A word of an array of words: the word at the index, or `0` past the end. -/
theorem ofInt_ofBytes_wordBytes (ws : List UInt64) (i : Nat) :
    BitVec.ofInt 64
        (Int.ofBytes (((LeanObjectModel.wordBytes (ws.map UInt64.toNat)).drop (8 * i)).take 8)) =
      (ws[i]?.getD 0).toBitVec := by
  by_cases hi : i < ws.length
  · rw [wordBytes_slice ws i hi, ofInt_ofBytes_toBytes, List.getElem?_eq_getElem hi,
      Option.getD_some, BitVec.ofInt_natCast]
    simp
  · rw [List.drop_eq_nil_of_le (by rw [LeanObjectModel.wordBytes_length, List.length_map]; lia),
      List.getElem?_eq_none (by lia)]
    rfl

theorem ofInt_ofBytes_wordBytes_zero (ws : List UInt64) :
    BitVec.ofInt 64 (Int.ofBytes ((LeanObjectModel.wordBytes (ws.map UInt64.toNat)).take 8)) =
      (ws[0]?.getD 0).toBitVec := by
  simpa using ofInt_ofBytes_wordBytes ws 0

/-- A part `m₀` of every memory that `R` holds in is a part of a memory that `R ⋆ Q` holds in. -/
theorem part_of_frame {R Q : Mem 64 → Prop} {m₀ M : Mem 64} (hR : ∀ m, R m → Part m₀ m)
    (h : (R ⋆ Q) M) : Part m₀ M := by
  rw [Std.ExtHashMap.sep_comm] at h
  obtain ⟨a, ha, hp⟩ := Part.right h
  exact (hR a ha).trans hp

/-- A memory that a conjunction holds in has `m₀` as a part, when one that its left conjunct holds
in does. -/
theorem part_sep_left {P Q : Mem 64 → Prop} {m₀ : Mem 64} (h : ∀ m, P m → Part m₀ m) :
    ∀ m, (P ⋆ Q) m → Part m₀ m :=
  fun _ hm => part_of_frame h hm

/-- A memory that a conjunction holds in has `m₀` as a part, when one that its right conjunct
holds in does. -/
theorem part_sep_right {P Q : Mem 64 → Prop} {m₀ : Mem 64} (h : ∀ m, Q m → Part m₀ m) :
    ∀ m, (P ⋆ Q) m → Part m₀ m := fun _ hm => by
  obtain ⟨a, ha, hp⟩ := Part.right hm
  exact (h a ha).trans hp

/-- A fact `(P ⋆ R) m₀` about a part `m₀` of `M`, about `M`. -/
theorem sep_part_ex {P R : Mem 64 → Prop} {m₀ M : Mem 64} (h : (P ⋆ R) m₀) (hp : Part m₀ M) :
    ∃ R' : Mem 64 → Prop, (P ⋆ R') M := by
  obtain ⟨F, hF⟩ := hp
  refine ⟨R ⋆ F, ?_⟩
  rw [← Std.ExtHashMap.sep_assoc]
  exact Std.ExtHashMap.sep_mono (fun m0 (e : m₀ = m0) => e ▸ h) (fun _ h => h) hF

/-! ### Stores to memory (checked runs) -/

/-- A store of `n` bytes at offset `o` into bytes `bs` that memory holds at `base`, with `N` the
number of `o` as for `obj_slice`: memory then holds the bytes with the stored ones in place, and
the rest of the fact. The arguments before `v` are those of `obj_slice`. -/
theorem obj_store {bs : List UInt8} {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr o : BitVec 64}
    (ho : addr - base = o) {N : Nat} (hN : o.toNat = N) {n : Nat} (h_in : N + n ≤ bs.length)
    (v : Int) :
    Mem.storeInt m addr n v =⋆ Eq ((bs.take N ++ (Int.toBytes n v ++ bs.drop (N + n))).At base) ⋆ R := by
  subst ho hN
  have ha : base + .ofNat 64 (addr - base).toNat = addr := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have h := Profile.storeInt_eq h_mem h_len (addr - base).toNat n h_in v
  rwa [ha] at h

/-- A load of the bytes that a store at the same offset and width wrote reads them back. The
hypothesis is the bounds goal of the load. -/
theorem slice_store {bs : List UInt8} {N n : Nat} (x : Int)
    (h : N + n ≤ (bs.take N ++ (Int.toBytes n x ++ bs.drop (N + n))).length) :
    ((bs.take N ++ (Int.toBytes n x ++ bs.drop (N + n))).drop N).take n = Int.toBytes n x := by
  have hN : N ≤ bs.length := by
    simp only [List.length_append, List.length_take, List.length_drop, Int.toBytes_length] at h
    lia
  rw [List.drop_append_of_le_length (by simp; lia), List.drop_eq_nil_of_le (by simp; lia),
    List.nil_append, List.take_append_of_le_length (by simp [Int.toBytes_length]),
    List.take_of_length_le (by simp [Int.toBytes_length])]

end Exec

end AsmExtern

/-- `asm_clean`: the cleanup of the terms that `kstep` leaves, for a proof that steps through
instructions itself and in the goals of `asm_exec`.

* Register reads: `BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0)` is `x`, and a
  narrow read of a narrow write is the narrow read.
* Widths: `w == .W8` for the width of an instruction is decided.
* Flags: the carry of `sub`, `cmp` and `sbb` is the unsigned comparison, `decide (x < y)` for
  `sub` and `cmp`, `decide (x.toNat < y.toNat + c.toNat)` for `sbb` with carry `c`; the carry of
  `adc`, `adcx` and `adox` with carry `c` is `decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat)`.
* Products: the high word of `mul` is `BitVec.ofNat w (a.toNat * b.toNat / 2 ^ w)`.
* Vector registers: reads of `xmmOf`, `get512` of a `set512`, and the low bits of a
  `replaceLow`.

Then, as a second step, the value of a `UInt64` (and of the narrower types) as a number is put in
the form `x.toNat` rather than `x.toBitVec.toNat`, so that it matches hypotheses about `x.toNat`.
The second step comes last, after the rewrites of the first step that are stated over
`BitVec.toNat`. A two-word comparison, from `cmp` and `sbb`, is turned into one over numbers by
`AsmExtern.Exec.lt_add_borrow_iff`, which is not part of `asm_clean`. `asm_clean` has no rewrite
of `BitVec.toNat` of a product (`BitVec.toNat_mul`): over a product with a 64-bit literal the
kernel would take very long to check it. With no goals, `asm_clean` does nothing. For `bv_omega`,
which relates `x.toBitVec.toNat` to the bit vectors, `asm_lia` puts the numbers back in that
form first. -/
syntax "asm_clean" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| asm_clean $[$loc]?) =>
    `(tactic| all_goals ((simp (config := { failIfUnchanged := false }) (disch := decide) only
        [Nat.shiftRight_zero, AsmExtern.Exec.ofNat_toNat_uint64, BitVec.ofNat_toNat,
         BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, BitVec.unsigned, BitVec.signed,
         BitVec.ofInt_toInt, Width.bits, AsmExtern.Exec.width_beq, reduceCtorEq, AsmExtern.Exec.borrow_eq,
         AsmExtern.Exec.sbb_borrow_eq, AsmExtern.Exec.adc_carry_eq, AsmExtern.Exec.mul_hi_eq,
         AsmExtern.Exec.mul_lo_eq, AsmExtern.Exec.ofNat_toNat_bool, decide_eq_true_eq, decide_true,
         decide_false, Bool.false_eq_true, ite_true, ite_false,
         AsmExtern.xmmOf, AvxReg.base, AsmExtern.FloatStep.get512_set512_self,
         AsmExtern.FloatStep.get512_set512_ne, AsmExtern.FloatStep.low_replaceLow,
         AsmExtern.FloatStep.low_replaceLow64, AsmExtern.FloatStep.setWidth_replaceLow_le,
         AsmExtern.Exec.setWidth_replaceLow_8, AsmExtern.Exec.setWidth_replaceLow_16,
         AsmExtern.Exec.setWidth_replaceLow_32, AsmExtern.Exec.setWidth_ite] $[$loc]?) <;>
               (simp (config := { failIfUnchanged := false }) only [UInt64.toNat_toBitVec,
                 UInt32.toNat_toBitVec, UInt16.toNat_toBitVec, UInt8.toNat_toBitVec] $[$loc]?)))

/-- `lia` over bit vectors: the numbers `x.toNat` of `UInt64` values (and of the narrower types) are
put back in terms of their bits, `x.toBitVec.toNat`, and statements about `BitVec` turned into
statements about `Nat` (as `bv_omega` does), before `lia`. `asm_clean` leaves `x.toNat`, the form
of hypotheses about the arguments. -/
macro "asm_lia" : tactic =>
  `(tactic| first
    | ((try simp only [← UInt64.toNat_toBitVec, ← UInt32.toNat_toBitVec,
        ← UInt16.toNat_toBitVec, ← UInt8.toNat_toBitVec] at *) <;>
       (try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    -- `lia` does not prove some of the bounds of `Utf8Hash.Blocks`; `bv_omega` does.
    | ((try simp only [← UInt64.toNat_toBitVec, ← UInt32.toNat_toBitVec,
        ← UInt16.toNat_toBitVec, ← UInt8.toNat_toBitVec] at *) <;> bv_omega))

/-- `asm_ite`: resolve each `if c then a else b` of the goal whose condition follows from the
hypotheses (by `assumption`, `lia` or `asm_lia`, within a small budget), by rewriting with
`ite_eq_left h` or `ite_eq_right h`. Rewriting with the proof of the condition keeps the kernel
from evaluating the condition or the branches, which closing such a goal by `decide`, `rfl` or
`simp` can make it do. Never fails. -/
syntax (name := asm_ite) "asm_ite" : tactic

/-- `asm_close`: `asm_ite` and `rfl`, or `asm_clean`, then `asm_ite` again and `rfl`, `lia`,
`asm_lia`, `simp_all` or `decide` on what is left. It succeeds when `asm_clean` alone closes
the goal (or there is no goal), so a proof that uses it does not change when a change to the
cleanup starts closing goals, and its steps are not reported by the linters for unused tactics or
simp arguments. It fails if a goal remains. -/
macro "asm_close" : tactic =>
  `(tactic| (asm_ite; all_goals first
    | rfl
    | (asm_clean; all_goals
        (asm_ite; first | rfl | lia | asm_lia | (simp_all; done) | decide))))

/-- Rewrites that inline Kraken's address arithmetic and put register reads in the form
`r.toBitVec` or `r.toBitVec.setWidth n`; then `asm_clean`. -/
syntax "asm_exec_norm" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| asm_exec_norm $[$loc]?) =>
    `(tactic| ((simp (config := { zetaDelta := true, failIfUnchanged := false }) only
        [Nat.shiftRight_zero, AsmExtern.Exec.ofNat_toNat_uint64, BitVec.ofNat_toNat,
         BitVec.setWidth_eq, BitVec.ofInt_toInt, Int.mul_one, Int64.toInt_zero, BitVec.ofInt_ofNat,
         BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.unsigned, BitVec.zero_eq,
         Int.natCast_one, BitVec.and_self, BitVec.or_self, AsmExtern.Exec.ofNat_toNat_bool,
         AsmExtern.Exec.borrow_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true,
         Bool.not_eq_false, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, ne_eq, Bool.not_not]
        $[$loc]?) <;> (asm_clean $[$loc]?)))

namespace AsmExtern.Exec

/-- Run `x`; if it fails, or logs an error, report `msg` above the underlying error. -/
meta def withMsg {β : Type} (msg : MessageData) (x : TacticM β) : TacticM β := do
  try Term.withoutErrToSorry x
  catch e => throwError "asm_exec: {msg}\n\n{e.toMessageData}"

/-- The names of the prototype's arguments, from the binders of its type, their types, whether
each is a proof (an erased `Prop` argument), and whether it is an enumeration (an inductive type,
other than `Bool`, whose constructors have no relevant fields), on which `tryClose` may case
split. Unnamed binders become `x1`, `x2`, …. -/
meta def argBinders (f : Expr) : MetaM (Array (Name × Expr × Bool × Bool)) := do
  forallTelescopeReducing (← inferType f) fun xs _ => do
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let n ← x.fvarId!.getUserName
      let n := if n.hasMacroScopes || n.isAnonymous then Name.mkSimple s!"x{i+1}" else n
      let α ← instantiateMVars (← inferType x)
      let ty ← whnfR α
      let enum ← match ty with
        | .const c [] =>
          if c == ``Bool then pure false
          else match (← getEnv).find? c with
            | some (.inductInfo info) =>
              pure (info.numParams == 0 && info.numIndices == 0 && info.ctors.length ≥ 2 &&
                (← info.ctors.allM fun c => do
                  forallTelescopeReducing (← getConstInfoCtor c).type fun ys _ =>
                    ys.allM fun y => do isProp (← inferType y)))
            | _ => pure false
        | _ => pure false
      -- A `Prop` or a type argument is erased: no register.
      out := out.push (n, α, (← isProp ty) || ty.isSort, enum)
    return out

/-- Run Kraken's `kstep` on `g` in `sym` mode, and return the goals it leaves.

This is `sym => kstep` without the requirement that `sym` close the goal. With `count`, at most
that many instructions are entered (`kstep n`): `0` finishes the instruction under way and stops at
the next address. -/
meta def runKStep (g : MVarId) (count : Option Nat := none) : TacticM (List MVarId) :=
  g.withContext do
  -- `kstep` logs the spec lemmas it applies and the separation goals it finds; drop them.
  let msgs := (← getThe Core.State).messages
  try runKStep' g finally modifyThe Core.State fun s => { s with messages := msgs }
where
  runKStep' (g : MVarId) : TacticM (List MVarId) := do
    let params ← mkGrindParams { splits := 0, ematch := 0, ring := false, linarith := false, lia := false, ac := false, mbtc := false, lookahead := false } false #[] g (identity := `sym)
    let (gs, _) ← Grind.GrindTacticM.runAtGoal g params (sym := true) do
      -- `grind` closes a goal with contradictory hypotheses (an infeasible branch) on entry.
      if (← get).goals.isEmpty then return []
      match count with
      | none => Grind.evalGrindTactic (← `(grind| kstep))
      | some n => Grind.evalGrindTactic (← `(grind| kstep $(Syntax.mkNumLit (toString n)):num))
      Grind.pruneSolvedGoals
      return (← get).goals.map (·.mvarId)
    return gs

/-- The name of the `n`th branch hypothesis, `hbₙ`. -/
meta def branchHypName (n : Nat) : Name := Name.mkSimple s!"hb{n.toSubscriptString}"

/-- Whether `n` is the name of a branch hypothesis `hbₙ`. -/
meta def isBranchHypName (n : Name) : Bool :=
  match n with
  | .str .anonymous s => s.startsWith "hb" && s.length > 2 &&
      (s.drop 2).all fun c => "₀₁₂₃₄₅₆₇₈₉".toList.contains c
  | _ => false

/-- The largest number of `if`s `asm_exec` splits. -/
meta def maxBranches : Nat := 4096

/-- The values read from objects, in terms of the objects: a word field as its value, a byte as
the byte at its index. -/
meta def objNorm (loc : Option (TSyntax `Lean.Parser.Tactic.location) := none) : TacticM Unit := do
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [List.drop_zero, AsmExtern.Exec.toBytes_take, AsmExtern.Exec.ofInt_ofBytes_toBytes,
     AsmExtern.Exec.ofInt_ofBytes_take_one, List.getElem?_drop, Nat.add_zero,
     AsmExtern.Exec.ofInt_ofBytes_wordBytes, AsmExtern.Exec.ofInt_ofBytes_wordBytes_zero,
     BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, BitVec.add_sub_cancel,
     Array.length_toList, ByteArray.size_data, BitVec.xor_self, BitVec.setWidth_zero,
     decide_eq_false_iff_not, Array.getElem?_toList, AsmExtern.Exec.ofNat_toNat_uint64_64]
     $[$loc]?))

/-- The names of the branch hypotheses `hb₁`, `hb₂`, … in the context of `g`. -/
meta def branchHyps (g : MVarId) : MetaM (Array Name) := g.withContext do
  return (← getLCtx).foldl (init := #[]) fun acc d =>
    if isBranchHypName d.userName then acc.push d.userName else acc

/-- The branch hypotheses `hb₁`, `hb₂`, … of the main goal, normalized as the functional goal is:
register reads, and the values read from objects. -/
meta def normBranchHyps : TacticM Unit := do
  for h in ← branchHyps (← getMainGoal) do
    if (← getGoals).isEmpty then return
    let hid := mkIdent h
    evalTactic (← `(tactic| asm_exec_norm at $hid:ident))
    if (← getGoals).isEmpty then return
    objNorm (← `(Lean.Parser.Tactic.location| at $hid:ident))

/-- The branch conditions as facts that `lia` reads: a displacement `Int64.toInt 16` as a
literal, and a condition `(a && b) = false` as its cases. -/
meta def factBranchHyps : TacticM Unit := do
  for h in ← branchHyps (← getMainGoal) do
    if (← getGoals).isEmpty then return
    let hid := mkIdent h
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Int64.reduceToInt, BitVec.ofInt_ofNat, Bool.and_eq_false_iff, Bool.and_eq_true,
       Bool.not_eq_false', Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
       beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, ne_eq] at $hid:ident))

/-- The instruction index that a side of a branch continues at, if it is a literal. -/
meta def branchTarget? (side : Expr) : Option Nat := do
  let e ← side.find? (·.isAppOfArity ``Kraken.Executable.addrOf 4)
  let n := e.appArg!
  n.nat? <|> n.rawNatLit?

/-- The subterms `x &&& m` of `e` in a `BitVec` type. -/
meta partial def andTerms (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if e.isAppOfArity ``HAnd.hAnd 6 && (e.getArg! 0).isAppOf ``BitVec then
      acc.push e else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- Replace the bit widths that `kstep` leaves as matcher applications on the address size (in
the instances of `BitVec` arithmetic, which `simp` does not rewrite) by their literals, so that
the `BitVec` lemmas apply. -/
meta def normWidths (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty' ← Meta.transform ty (pre := fun e => do
    if let some n := e.getAppFn.constName? then
      if (← Meta.isMatcher n) then
        if (← whnfR (← inferType e)).isConstOf ``Nat then
          let e' ← whnfD e
          if let some n := e'.nat? <|> e'.rawNatLit? then return .done (mkNatLit n)
    return .continue)
  if ty == ty' then return g
  g.replaceTargetDefEq ty'

/-- A negative integer literal `-n`, or `Int64.toInt` (or `Int32`, `Int16`, `Int8`) of a negative
literal `-n`, as `n`. -/
meta def negIntLit? (i : Expr) : Option Nat :=
  let negLit (x : Expr) : Option Nat :=
    if x.isAppOfArity ``Neg.neg 3 then
      let y := x.getArg! 2
      if y.isAppOfArity ``OfNat.ofNat 3 then
        ((y.getArg! 1).rawNatLit? <|> (y.getArg! 1).nat?).filter (· > 0)
      else none
    else none
  if i.isAppOfArity ``Int64.toInt 1 || i.isAppOfArity ``Int32.toInt 1 ||
      i.isAppOfArity ``Int16.toInt 1 || i.isAppOfArity ``Int8.toInt 1 then
    negLit i.appArg!
  else negLit i

/-- A `BitVec` literal of at least `2^16`, the size from which unfolding it in unary is slow: a
literal `n`, or `BitVec.ofInt w i` of a negative literal `i`, which is `2 ^ w - n` (a negative
displacement, as Kraken's `ofInt` of an address leaves it). -/
meta def isLargeBitVecLit (e : Expr) : Bool :=
  let n? : Option Nat :=
    if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? <|> (e.getArg! 1).nat?
    else if e.isAppOfArity ``BitVec.ofNat 2 then (e.getArg! 1).rawNatLit? <|> (e.getArg! 1).nat?
    else none
  match n? with
  | some n => n ≥ 2 ^ 16
  | none => e.isAppOfArity ``BitVec.ofInt 2 && (negIntLit? (e.getArg! 1)).isSome

/-- The sums `a + c` of the expression with `c` a large `BitVec` literal and `a` not one. -/
meta def litRightAdds (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc :=
      if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isAppOf ``BitVec &&
          isLargeBitVecLit (e.getArg! 5) && !isLargeBitVecLit (e.getArg! 4) &&
          !e.hasLooseBVars && !acc.contains e then
        acc.push e
      else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- `e` with each `have` (or `let`) unfolded whose body has a sum `a + c` with `c` a large literal
that depends on it: the sums as `litRightAdds` finds them. Unchanged if there is none. -/
meta partial def zetaLitAdds (e : Expr) : Expr :=
  match e with
  | .letE n t v b nd =>
    let v' := zetaLitAdds v
    let b' := zetaLitAdds b
    let hidden := hasLitRightAdd b' && b'.hasLooseBVars
    if hidden then zetaLitAdds (b'.instantiate1 v') else .letE n t v' b' nd
  | .app f a => .app (zetaLitAdds f) (zetaLitAdds a)
  | .mdata d b => .mdata d (zetaLitAdds b)
  | e => e
where
  /-- A sum `a + c` with `c` a large literal, `a` possibly under binders. -/
  hasLitRightAdd (e : Expr) : Bool :=
    (e.find? fun x => x.isAppOfArity ``HAdd.hAdd 6 && (x.getArg! 0).isAppOf ``BitVec &&
      isLargeBitVecLit (x.getArg! 5) && !isLargeBitVecLit (x.getArg! 4)).isSome

/-- Write each named value `a + c` with `c` a large literal as `c + a` (by `BitVec.add_comm`, a
rewrite).

This works around a kernel behaviour. When a definitional check reduces `Nat.add n c` with `c` a
literal and `n` not one, the kernel unfolds `Nat.add` on `c` in unary. For example,
`example (x : BitVec 64) : (x + 1000000#64).toNat = (x.toNat + 1000000) % 2^64 := rfl` takes
about 30 s. `kstep`'s definitional casts, unfolding a later instruction, can put a named value in
weak head normal form, and `a + c` reaches that `Nat.add`. `c + a` gets stuck on `a` at once.
A negative displacement is such a literal: `leaq -24(%r11), %rax` leaves
`rax = r11 + BitVec.ofInt 64 (Int64.toInt (-24))`, which is `2 ^ 64 - 24`, in the state of the
target, under the `have`s of Kraken's address arithmetic. Checking a fact about another register
of that state (`SavedRegs`) can make the kernel compare the register records field by field and
reduce that sum (asm_extern#165); `commuteStateLitAdds` rewrites those.
`run` calls this after each `kstep`, at one place. Remove both once the kernel reduces such
sums without unfolding the literal (`tests/memory/Literals.lean` checks it). -/
meta def commuteLitAdds (g : MVarId) : MetaM MVarId := g.withContext do
  let mut fvars : Array FVarId := #[]
  for d in (← getLCtx) do
    if let some v := d.value? then
      if !(litRightAdds (← instantiateMVars v)).isEmpty then fvars := fvars.push d.fvarId
  if fvars.isEmpty then return g
  let (reverted, g) ← g.revert fvars (preserveOrder := true)
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let mut g := g
    for e in litRightAdds ty do
      let pf ← mkAppM ``BitVec.add_comm #[e.getArg! 4, e.getArg! 5]
      let r ← g.rewrite (← instantiateMVars (← g.getType)) pf
      g ← g.replaceTargetEq r.eNew r.eqProof
    return g
  let (_, g) ← g.introNP reverted.size
  return g

/-- Rewrite each `label! L` of the main goal to the address of its index, as `kstep` does. -/
meta partial def resolveLabels : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some app := ty.find? (fun e =>
      e.isAppOfArity ``Kraken.Labels.label! 2 &&
      (e.getArg! 0).isAppOfArity ``Kraken.Executable.labels 3 &&
      ((e.getArg! 0).getArg! 2).isAppOfArity ``Kraken.Layout.apply 4 &&
      !(e.getArg! 1).hasLooseBVars)
    | return
  let lbl := app.getArg! 1
  let_expr Kraken.Layout.apply instrType constType p l := (app.getArg! 0).getArg! 2 | return
  g.withContext do
    let isLabelPred ← mkAppOptM ``Kraken.Directive.isLabel #[instrType, constType, lbl]
    let findIdx ← mkAppM ``List.findIdx? #[isLabelPred, p]
    let r ← whnfD findIdx
    unless r.isAppOfArity ``Option.some 2 do return
    let k ← reduce (r.getArg! 1)
    let some k := k.nat? <|> k.rawNatLit? | return
    let someK ← mkAppM ``Option.some #[mkNatLit k]
    let hk ← mkExpectedTypeHint (← mkEqRefl someK) (← mkEq findIdx someK)
    let heq ← mkAppOptM ``Kraken.label?_eq_some_addrOf
      #[instrType, constType, p, l, lbl, mkNatLit k, hk]
    let heq ← mkAppM ``Kraken.Labels.label!_of_label? #[heq]
    let r ← g.rewrite ty heq false
    replaceMainGoal ((← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)
  resolveLabels

/-- The closed subterms `(addrOf k).toBitVec` of `e`. -/
meta partial def tailAddrs (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc :=
    if e.isAppOfArity ``Int64.toBitVec 1 &&
        e.appArg!.isAppOfArity ``Kraken.Executable.addrOf 4 &&
        !e.hasLooseBVars && !acc.contains e then acc.push e
    else acc
  match e with
  | .app f a => tailAddrs a (tailAddrs f acc)
  | .lam _ t b _ | .forallE _ t b _ => tailAddrs b (tailAddrs t acc)
  | .letE _ t v b _ => tailAddrs b (tailAddrs v (tailAddrs t acc))
  | .mdata _ b | .proj _ _ b => tailAddrs b acc
  | _ => acc

/-- Rewrite each `(addrOf k).toBitVec` of the main goal, for an index `k` inside the tail but after
the start of the constants (the address in `h_consts`), to that start plus the data bytes before
`k` (`toBitVec_addrOf_tail`), so that a load at a later label of the constants is an offset from
their start, as one at the first label is. Returns whether it rewrote anything. -/
meta partial def resolveTailAddrs : TacticM Bool := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let natLit? (e : Expr) : MetaM (Option Nat) := do
    let e ← reduce e
    return e.nat? <|> e.rawNatLit?
  let found ← g.withContext do
    -- The start of the constants, `(addrOf c).toBitVec` in `h_consts`, whose `c` is a literal.
    let some hc := (← getLCtx).findFromUserName? `h_consts | return none
    let some base := (tailAddrs (← instantiateMVars hc.type) #[])[0]? | return none
    let some c := (base.appArg!.getArg! 3).nat? <|> (base.appArg!.getArg! 3).rawNatLit?
      | return none
    for e in tailAddrs ty #[] do
      let a := e.appArg!
      let some k := (a.getArg! 3).nat? <|> (a.getArg! 3).rawNatLit? | continue
      unless c < k do continue
      let ex ← whnfR (a.getArg! 2)
      let_expr Kraken.Layout.apply _ _ p _ := ex | continue
      let tail ← mkAppM ``Profile.tail #[p]
      let some len ← natLit? (← mkAppM ``List.length #[tail]) | continue
      unless k - c ≤ len do continue
      let sum ← mkAppM ``List.sum #[← mkAppM ``List.map #[mkConst ``unitSize,
        ← mkAppM ``List.take #[mkNatLit (k - c), tail]]]
      let some n ← natLit? sum | continue
      let hc ← mkExpectedTypeHint (← mkEqRefl (mkNatLit c))
        (← mkEq (← mkAppM ``List.length #[← mkAppM ``Profile.code #[p]]) (mkNatLit c))
      let hk ← mkDecideProof (← mkAppM ``And #[← mkAppM ``LE.le #[mkNatLit c, mkNatLit k],
        ← mkAppM ``LE.le #[← mkAppM ``HSub.hSub #[mkNatLit k, mkNatLit c],
          ← mkAppM ``List.length #[tail]]])
      let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) (← mkEq sum (mkNatLit n))
      let pf ← mkAppOptM ``AsmExtern.FloatStep.toBitVec_addrOf_tail
        #[p, none, mkNatLit c, mkNatLit k, mkNatLit n, hc, hk, hn]
      return some pf
    return none
  let some pf := found | return false
  let r ← g.withContext do g.rewrite ty pf
  replaceMainGoal ((← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)
  discard resolveTailAddrs
  return true

/-- Normalize the address arithmetic of a load in the main goal: the form `asm_exec_norm` gives,
`L(%rip)` as `L`, and the offset from the start of the constants. -/
meta def normAddr : TacticM Unit := do
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, Width.bits,
     BitVec.ofInt_add, Int.add_zero]))
  resolveLabels
  setGoals [← normWidths (← getMainGoal)]
  evalTactic (← `(tactic| asm_exec_norm))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AsmExtern.FloatStep.ofInt_int64, Int64.toBitVec_ofNat, AsmExtern.FloatStep.ofInt_toInt_mul,
     Int64.toBitVec_zero, BitVec.add_zero]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AsmExtern.FloatStep.rip_base, AsmExtern.FloatStep.add_sub_base',
     AsmExtern.FloatStep.add_sub_base, BitVec.sub_self]))
  if ← resolveTailAddrs then
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [AsmExtern.FloatStep.add_sub_base', AsmExtern.FloatStep.add_sub_base, BitVec.add_zero,
       BitVec.sub_self, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]))

/-- The heartbeat budget (in thousands, as for `maxHeartbeats`) of each closing attempt. A goal
that `simp` cannot close quickly is left to the user. -/
meta def closeBudget : Nat := 5000

/-- Run `tac` on `g` within `budget` thousand heartbeats. Returns whether it closed `g`; if not,
the state is unchanged. -/
meta def closesWithin (g : MVarId) (tac : TSyntax `tactic) (budget : Nat := closeBudget) :
    TacticM Bool := do
  let s ← saveState
  setGoals [g]
  let ok ← try
      withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
          tryCatchRuntimeEx
            (do Term.withoutErrToSorry (evalTactic tac); return (← getGoals).isEmpty)
            (fun _ => return false)
    catch _ => pure false
  unless ok do s.restore
  return ok

/-- The heartbeat budget (in thousands) of each attempt at a bounds goal. -/
meta def boundBudget : Nat := 2000

/-- The bounds goal of a load, normalized: the offset of the address from the start of the
constants, plus the access width, at most the number of data bytes. Tries `lia` and
`asm_lia`; returns the goal if they do not close it. -/
meta def boundGoal (g : MVarId) (objs : Bool := false) : TacticM (List MVarId) := do
  setGoals [g]
  if objs then
    normBranchHyps
    if (← getGoals).isEmpty then return []
    -- The branch conditions as facts that `lia` reads: a displacement `Int64.toInt 16` as a
    -- literal, and a condition `(a && b) = false` as its cases.
    factBranchHyps
    if (← getGoals).isEmpty then return []
  normAddr
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [Width.bytes, List.length_cons, List.length_nil, Nat.zero_add, Int.toBytes_length,
     LeanObjectModel.wordBytes_length, Array.length_toList, ByteArray.size_data, List.length_map,
     String.size_toByteArray, FloatArray.At.length_words, Array.At.length_words,
     List.length_append, List.length_take, List.length_drop]))
  evalTactic (← `(tactic| asm_exec_norm))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Nat.reduceAdd]))
  let gs ← getGoals
  let mut out := []
  for g in gs do
    -- A masked index: `(x &&& m).toNat ≤ m.toNat`, for `lia`.
    let g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let mut g := g
      let mut seen : Array Expr := #[]
      for e in andTerms ty do
        if seen.contains e then continue
        seen := seen.push e
        let pf ← mkAppM ``AsmExtern.FloatStep.toNat_and_le_right #[e.getArg! 4, e.getArg! 5]
        let (_, g') ← (← g.assert `h_and (← inferType pf) pf).intro1P
        g := g'
      return g
    unless (← closesWithin g (← `(tactic| lia)) boundBudget) do
      unless (← closesWithin g (← `(tactic| asm_lia)) boundBudget) do
        g.setTag `bound
        out := out ++ [g]
  return out

/-- The memory of the goal `sep P Q m`. -/
meta def sepMem (ty : Expr) : Expr := ty.appArg!

/-- The first conjunct `P` of `sep P Q m`. -/
meta def sepLeft (ty : Expr) : Expr := ty.getArg! (ty.getAppNumArgs - 3)

/-- The conjuncts of a separating conjunction. -/
meta partial def sepAtoms (e : Expr) : Array Expr :=
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    sepAtoms (e.getArg! (e.getAppNumArgs - 2)) ++ sepAtoms (e.getArg! (e.getAppNumArgs - 1))
  else #[e]

/-- The bytes of a conjunct `Eq (bs.At a)` (or `RetCell ra a`). -/
meta def atomBytes? (atom : Expr) : MetaM (Option Expr) := do
  let atom ← if atom.isAppOf ``Kraken.X64.Stack.RetCell then whnfR atom else pure atom
  if atom.isAppOfArity ``Eq 2 then
    let l := atom.appArg!
    if l.isAppOfArity ``List.At 3 then return some (l.getArg! 1)
  return none

/-- From `h : (P ⋆ Q) m` (a hypothesis, or a proof), a proof of `(atom ⋆ rest) m`, with `atom` the
first conjunct of `P ⋆ Q` for which `pick` holds and `rest` the others, in order: by
associativity and commutativity of `⋆`, with no unification. -/
meta def pickAtom (h : Expr) (pick : Expr → MetaM Bool) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType h)
  let n := ty.getAppNumArgs
  unless ty.getAppFn.isConstOf ``Std.ExtHashMap.sep && n ≥ 3 do return none
  let fn := mkAppN ty.getAppFn (ty.getAppArgs.extract 0 (n - 3))
  let m := ty.appArg!
  let pred := ty.appFn!
  let atoms := sepAtoms pred
  let some i ← atoms.findIdxM? pick | return none
  let rest := atoms.eraseIdx! i
  let some last := rest.back? | return none
  let restPred := rest.pop.foldr (fun a acc => mkApp2 fn a acc) last
  let newPred := mkApp2 fn atoms[i]! restPred
  if newPred == pred then return some h
  let heq ← mkFreshExprMVar (← mkEq pred newPred)
  Lean.Meta.AC.rewriteUnnormalizedRefl heq.mvarId!
  return some (← mkEqMP (← mkCongrFun (← instantiateMVars heq) m) h)

/-- The address `a` of a conjunct `Eq (bs.At a)`. -/
meta def eqAtAddr? (atom : Expr) : Option Expr :=
  if atom.isAppOfArity ``Eq 2 && atom.appArg!.isAppOfArity ``List.At 3 then
    some atom.appArg!.appArg!
  else none

/-- A sum in `BitVec 64` as its summands other than literals, and the sum of its literals. -/
meta partial def linTerms (e : Expr) : MetaM (Array Expr × Nat) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (a, c) ← linTerms (e.getArg! 4)
    let (b, d) ← linTerms (e.getArg! 5)
    return (a ++ b, c + d)
  if let some ⟨_, v⟩ ← getBitVecValue? e then return (#[], v.toNat)
  return (#[e], 0)

/-- `xs` with one occurrence of each of `ys` removed, if each occurs. -/
meta def removeEach (xs ys : Array Expr) : Option (Array Expr) :=
  ys.foldlM (init := xs) fun xs y => do
    let i ← xs.findIdx? (· == y)
    return xs.eraseIdxIfInBounds i

/-- How the value of a load from an object reads back, in terms of the object: a byte of the bytes
of `b` (`b.data.toList`) as `b[i]`, a word of the words `ws` as `ws[j]`, or as it is. -/
meta inductive ReadBack where
  | nat (n : Expr)
  | byte (b : Expr)
  | word (ws : Expr)
  | none

/-- A fact that a load from an object reads: a proof of `(Eq (bs.At base) ⋆ R) m` about the memory
`m` of the load, the offset `addr - base` of the load's address as a sum, and how the value reads
back. -/
meta structure ObjFact where
  proof : Expr
  base : Expr
  off : Expr
  read : ReadBack := .none
  /-- For a conjunct of a separating fact: the name of the hypothesis, its predicate, and the
  conjunct, which `proof` has first (`pickAtom`). A store replaces the conjunct (`heapStore`). -/
  src : Option (Name × Expr × Expr) := none

/-- The offset of a load at the sum `as + c` from `base`, if the summands of `base` are among `as`
and its literal part is at most `c`: the summands left, and the literal part of the offset. -/
meta def offsetFrom? (as : Array Expr) (c : Nat) (base : Expr) :
    MetaM (Option (Array Expr × Nat × Nat)) := do
  let (bs, cb) ← linTerms base
  let some rest := removeEach as bs | return none
  unless cb ≤ c do return none
  return some (rest, bs.size, cb)

/-- The sum of the summands `rest` and the literal `c` in `BitVec 64`. -/
meta def mkOffset (rest : Array Expr) (c : Nat) : MetaM Expr := do
  let lit ← mkNumeral (mkApp (mkConst ``BitVec) (mkNatLit 64)) (c % 2 ^ 64)
  if h : 0 < rest.size then
    let sum ← rest[1:].foldlM (init := rest[0]) fun acc x => mkAdd acc x
    if c == 0 then pure sum else mkAdd sum lit
  else pure lit

/-- A proof of `∀ m, pred m → Part m₀ m`, from `hR : ∀ m, R m → Part m₀ m` for a conjunct `R` of
`pred`: down the separating conjunctions to `R` (`part_sep_left`, `part_sep_right`), with no
unification. -/
meta partial def partIn? (pred R hR m₀ : Expr) : Option Expr :=
  if pred == R then some hR
  else if pred.getAppFn.isConstOf ``Std.ExtHashMap.sep && pred.getAppNumArgs ≥ 2 then
    let n := pred.getAppNumArgs
    let (P, Q) := (pred.getArg! (n - 2), pred.getArg! (n - 1))
    match partIn? P R hR m₀ with
    | some h => some (mkAppN (mkConst ``AsmExtern.Exec.part_sep_left) #[P, Q, m₀, h])
    | none => (partIn? Q R hR m₀).map fun h =>
        mkAppN (mkConst ``AsmExtern.Exec.part_sep_right) #[P, Q, m₀, h]
  else none

/-- With a stack budget or stack arguments, the object facts are about the memory `m_pre`, a part
of every memory that the frame `R` holds in (`h_part : ∀ m, R m → Part m_pre m`), and `h_consts`
(or the hypothesis `mem`) holds `R` in the memory `m` of the load: `m_pre` and a proof of
`Part m_pre m`. -/
meta def partOf? (m : Expr) (mem : Name := `h_consts) : MetaM (Option (Expr × Expr)) := do
  let lctx ← getLCtx
  let (some hp, some hc) := (lctx.findFromUserName? `h_part, lctx.findFromUserName? mem)
    | return none
  let hcTy ← instantiateMVars hc.type
  unless hcTy.getAppFn.isConstOf ``Std.ExtHashMap.sep do return none
  unless ← withReducible (isDefEq hcTy.appArg! m) do return none
  let some (m₀, R) ← forallTelescope (← instantiateMVars hp.type) fun xs body => do
      let #[_, hR] := xs | return none
      unless body.isAppOfArity ``AsmExtern.Part 2 do return none
      return some (body.getArg! 0, (← inferType hR).appFn!)
    | return none
  let some pf := partIn? (hcTy.appFn!) R hp.toExpr m₀ | return none
  let pf := mkApp2 pf m hc.toExpr
  check pf
  return some (m₀, pf)

/-- The fact `h : (P ⋆ R) m₀`, about the memory `m` of a load: `h` itself, or, for a fact about
`m_pre` (`partOf?`), the fact `sep_part_ex` gives about `m`. -/
meta def factAt? (h m : Expr) : MetaM (Option Expr) := do
  let ty := (← instantiateMVars (← inferType h)).headBeta
  if ← withReducible (isDefEq ty.appArg! m) then return some h
  let some (m₀, part) ← partOf? m | return none
  unless ← withReducible (isDefEq ty.appArg! m₀) do return none
  return some (← mkAppM ``Classical.choose_spec #[← mkAppM ``AsmExtern.Exec.sep_part_ex #[h, part]])

/-- The index `j` of the element word at offset `N` (`8 * j`, or a multiple of 8), with a proof
of `8 * j = N`. -/
meta def wordIndex? (N : Expr) : MetaM (Option (Expr × Expr)) := do
  let N ← instantiateMVars N
  let j? : Option Expr ← do
    if N.isAppOfArity ``HMul.hMul 6 && (N.getArg! 4).nat? == some 8 then pure (some (N.getArg! 5))
    else
      let v ← whnfD N
      match v.nat? <|> v.rawNatLit? with
      | some v => pure (if v % 8 == 0 then some (mkNatLit (v / 8)) else none)
      | none => pure none
  let some j := j? | return none
  let lhs ← mkMul (mkNatLit 8) j
  unless ← isDefEq lhs N do return none
  return some (j, ← mkExpectedTypeHint (← mkEqRefl N) (← mkEq lhs N))

/-- The object fact that `ty` is, `X.At p x m` (a `SysVObj.At` unfolded to it): the name of
`X.At`, `p`, `x` and `m`. -/
meta def objAt? (ty : Expr) : MetaM (Option (Name × Expr × Expr × Expr)) := do
  let ty ← instantiateMVars ty
  let ty ← if ty.isAppOf ``SysVObj.At then withTransparency .instances (whnf ty) else pure ty
  let some c := ty.getAppFn.constName? | return none
  unless [``ByteArray.At, ``String.At, ``FloatArray.At, ``Array.At].contains c do return none
  let args := ty.getAppArgs
  if args.size < 3 then return none
  return some (c, args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)

/-- The register that a pointer is read from, `rdi` in `t.regs.rdi.toBitVec`. -/
meta def regOf? (p : Expr) : Option String := do
  let e ← p.find? fun e => e.isApp && e.getAppNumArgs == 1 &&
    (e.getAppFn.constName?.any fun c => c.getPrefix == ``Reg64s && c != ``Reg64s.mk)
  let .str _ r := e.getAppFn.constName! | none
  return r

/-- The fields of an object of the fact `X.At` that `asm_exec` reads, from `h : X.At p x m`: the
offset of each, a proof of `∃ R, m =⋆ Eq (bs.At (p + off)) ⋆ R` for its bytes, and how a load
from it reads back. -/
meta def objFields (c : Name) (h x : Expr) : MetaM (Array (Nat × Expr × ReadBack)) := do
  let lem (n : Name) : MetaM Expr := mkAppM (c ++ n) #[h]
  if c == ``String.At then
    return #[(8, ← lem `size_sep, .nat (← mkAppM ``HAdd.hAdd
        #[← mkAppM ``String.utf8ByteSize #[x], mkNatLit 1])),
      (24, ← lem `length_sep, .nat (← mkAppM ``String.length #[x])),
      (32, ← lem `data_sep, .byte (← mkAppM ``String.toByteArray #[x]))]
  let data ← if c == ``ByteArray.At then pure (ReadBack.byte x)
    else pure (.word (← lem `words))
  let size ← if c == ``ByteArray.At then mkAppM ``ByteArray.size #[x]
    else if c == ``FloatArray.At then mkAppM ``Array.size #[← mkAppM ``FloatArray.data #[x]]
    else mkAppM ``Array.size #[x]
  return #[(8, ← lem `size_sep, .nat size), (24, ← lem `data_sep, data)]

/-- A load of `n` bytes at the literal offset `rel` of the object `x` of the fact `X.At`, plus an
index if `indexed`, that is not in the object's footprint: the error, naming the argument and
what it reads. The footprint is `m_size` at offset 8 (and `m_length` at 24 for a `String`) and the
data from offset 24 (32 for a `String`); it leaves out the header, at offsets 0 to 7, and
`m_capacity`, at 16 to 23. -/
meta def outsideFoot (c : Name) (p x : Expr) (rel : Nat) (n : Option Nat) (indexed : Bool) :
    MetaM (Option MessageData) := do
  let isStr := c == ``String.At
  let dataOff := if isStr then 32 else 24
  let n' := n.getD 1
  let what? : Option String :=
    if indexed then
      if rel < dataOff then some s!"at an index plus offset {rel}, before its data (at \
        offset {dataOff}); asm_exec reads a load at an index only from the data"
      else none
    else if rel < 8 then some "its header (offsets 0 to 7: the reference count and the tag)"
    else if rel < 16 then
      if rel + n' > 16 then some "across `m_size` (offsets 8 to 15) and `m_capacity`" else none
    else if rel < 24 then some "its `m_capacity` (offsets 16 to 23)"
    else if isStr && rel < 32 then
      if rel + n' > 32 then some "across `m_length` (offsets 24 to 31) and the data" else none
    else none
  let some what := what? | return none
  let reg := match regOf? p with
    | some r => m!" ({r})"
    | none => m!" (at{indentExpr p})"
  let nb := match n with
    | some n => m!"{n} bytes"
    | none => m!"bytes"
  let foot := if isStr then "`m_size` at offset 8, `m_length` at 24 and the bytes from 32"
    else "`m_size` at offset 8 and the data from 24"
  return some m!"asm_exec: a load of {nb} at offset {rel} of the `{← inferType x}` argument \
    `{x}`{reg} reads {what}, which is not in the object's footprint ({foot}); the memory there \
    may hold anything."

/-- The field of the object of `h : X.At p x m₀` that a load of `n` bytes at the sum `as + c`
reads, as an object fact about the memory `m` of the load: the field whose offset is the largest
not above the load's, when `p` is part of the sum. Fails with `outsideFoot` for a load outside the
object's footprint. -/
meta def atField? (h : Expr) (as : Array Expr) (c : Nat) (m : Expr) (n : Option Nat) :
    MetaM (Option (Nat × Nat × ObjFact)) := do
  let some (cn, p, x, _) ← objAt? (← inferType h) | return none
  let some (rest, k, cb) ← offsetFrom? as c p | return none
  let rel := c - cb
  if let some msg ← outsideFoot cn p x rel n !rest.isEmpty then throwError msg
  let fields ← objFields cn h x
  let some (off, ex, read) := fields.reverse.find? (·.1 ≤ rel)
    | return none
  let pf ← mkAppM ``Classical.choose_spec #[ex]
  let some pf ← factAt? pf m | return none
  let pty := (← instantiateMVars (← inferType pf)).headBeta
  let some base := eqAtAddr? (sepLeft pty) | return none
  return some (k, cb + off, ⟨pf, base, ← mkOffset rest (rel - off), read, none⟩)

/-- A load from the box of an element of an `Array UInt64` or `Array Float`: at an address
`w + c` whose summand `w` is an element word `(Array.At.words h)[j].toBitVec` (as a load of the
word reads it back), the eight bytes at offset 8 of the box (`Array.At.box_sep`,
`Array.At.box_sep_float`). A `UInt64` element reads back as `xs[j]`, a `Float` element as its
encoding `h.boxBits j` (`Array.At.ofBits_boxBits`). -/
meta def boxFact? (as : Array Expr) (c : Nat) (m : Expr) : MetaM (Option ObjFact) := do
  for w in as do
    unless w.isAppOfArity ``UInt64.toBitVec 1 do continue
    let e := w.appArg!
    unless e.isAppOfArity ``GetElem.getElem 8 do continue
    let ws := e.getArg! 5
    unless ws.isAppOf ``Array.At.words do continue
    let h := ws.appArg!
    let some (_, _, x, _) ← objAt? (← inferType h) | continue
    let xty ← whnfR (← inferType x)
    let lem := if xty.isAppOfArity ``Array 1 && xty.appArg!.isConstOf ``Float then
        ``Array.At.box_sep_float else ``Array.At.box_sep
    let pf ← mkAppM ``Classical.choose_spec #[← mkAppM lem #[h, e.getArg! 7]]
    let some pf ← factAt? pf m | continue
    let pty := (← instantiateMVars (← inferType pf)).headBeta
    let some base := eqAtAddr? (sepLeft pty) | continue
    let some (rest, _, cb) ← offsetFrom? as c base | continue
    return some ⟨pf, base, ← mkOffset rest (c - cb), .none, none⟩
  return none

/-- Among the facts `objs`, the one to read a load of `n` bytes at `addr` from. A fact
`(Eq (bs.At base) ⋆ R) m` (a block's precondition) whose base is part of the sum `addr`, with the
most summands and then the largest literal part not above that of `addr`; failing that, the field
of an object (`atField?`, `X.At p x m`) whose pointer is part of the sum, chosen the same way;
failing that, the box of an element that the address points into (`boxFact?`). -/
meta def pickObj (objs : Array Name) (addr m : Expr) (n : Option Nat := none) :
    MetaM (Option ObjFact) := do
  let (as, c) ← linTerms addr
  let mut best : Option (Name × Expr × Expr × Expr × Nat × Nat × Array Expr) := none
  for nm in objs do
    let some d := (← getLCtx).findFromUserName? nm | continue
    let ty ← instantiateMVars d.type
    unless ty.getAppFn.isConstOf ``Std.ExtHashMap.sep do continue
    -- Each conjunct `Eq (bs.At base)` of the fact.
    for atom in sepAtoms ty.appFn! do
      let some base := eqAtAddr? atom | continue
      let some (rest, k, cb) ← offsetFrom? as c base | continue
      let better := match best with
        | none => true
        | some (_, _, _, _, k', cb', _) => k > k' || (k == k' && cb > cb')
      unless better do continue
      let some h ← factAt? d.toExpr m | continue
      best := some (nm, ty.appFn!, atom, h, k, cb, rest)
  if let some (nm, pred, atom, h, _, cb, rest) := best then
    let some h ← pickAtom h (fun a => pure (a == atom)) | return none
    let base := (eqAtAddr? atom).get!
    return some ⟨h, base, ← mkOffset rest (c - cb), .none, some (nm, pred, atom)⟩
  let mut bestAt : Option (Nat × Nat × ObjFact) := none
  for nm in objs do
    let some d := (← getLCtx).findFromUserName? nm | continue
    let some (k, cb, f) ← atField? d.toExpr as c m n | continue
    let better := match bestAt with
      | none => true
      | some (k', cb', _) => k > k' || (k == k' && cb > cb')
    if better then bestAt := some (k, cb, f)
  if let some (_, _, f) := bestAt then return some f
  boxFact? as c m

/-- A proof of `addr - base = o`, for sums `addr`, `base` and `o` of the same summands and
literals, by `bv_omega`. -/
meta def offsetEq (addr base o : Expr) : TacticM Expr := do
  let ty ← mkEq (← mkSub addr base) o
  -- The widths of a load's address (`Width.type .W64`, …) as literals, for `bv_omega`.
  let tyN ← Meta.transform ty (pre := fun e => do
    if e.isAppOfArity ``Width.type 1 && e.appArg!.isConstOf ``Width.W64 then
      return .done (mkApp (mkConst ``BitVec) (mkNatLit 64))
    if e.isAppOfArity ``Width.bits 1 && e.appArg!.isConstOf ``Width.W64 then
      return .done (mkNatLit 64)
    if e.isAppOfArity ``Width.bytes 1 then
      if let some n := (← whnfD e).rawNatLit? <|> (← whnfD e).nat? then return .done (mkNatLit n)
    return .continue)
  let g ← mkFreshExprMVar tyN
  -- Without the machine state of the path, which `bv_omega` need not see.
  let m ← g.mvarId!.tryClearMany ((← getLCtx).getFVarIds)
  let gs ← getGoals
  setGoals [m]
  withMsg m!"could not compute the offset of a load from an object:{indentExpr ty}" do
    evalTactic (← `(tactic| bv_omega))
  setGoals gs
  mkExpectedTypeHint (← instantiateMVars g) ty

/-- The main goal `bs.length ≤ 2 ^ 64`, for the bytes `bs` of an object, from the bounds of its
address. -/
meta def objLen : TacticM Unit :=
  withMsg m!"could not show that the bytes of an object fit in memory" do
    evalTactic (← `(tactic| (
      try simp only [Int.toBytes_length, LeanObjectModel.wordBytes_length, Array.length_toList,
        ByteArray.size_data, List.length_map, String.size_toByteArray, FloatArray.At.length_words,
        Array.At.length_words, List.length_append, List.length_take, List.length_drop] at *
      lia)))

/-- An offset `x * c` or `x * c + k` with literals `c ≥ 2` and `k` (a scaled index): `x`, `c` and
`k`. -/
meta def scaledOffset? (o : Expr) : MetaM (Option (Expr × Nat × Nat)) := do
  let (p, k) ← if o.isAppOfArity ``HAdd.hAdd 6 then
      match ← getBitVecValue? (o.getArg! 5) with
      | some ⟨_, v⟩ => pure (o.getArg! 4, v.toNat)
      | none => return none
    else pure (o, 0)
  unless p.isAppOfArity ``HMul.hMul 6 do return none
  -- The scale: a literal, or `BitVec.ofNat 64 sc.bytes` for the width `sc` of an SSE load.
  let c := p.getArg! 5
  let some c ← (do
      if let some ⟨_, v⟩ ← getBitVecValue? c then return some v.toNat
      if c.isAppOfArity ``BitVec.ofNat 2 then
        let n ← whnfD (c.getArg! 1)
        return n.rawNatLit? <|> n.nat?
      return none)
    | return none
  unless c ≥ 2 do return none
  return some (p.getArg! 4, c, k)

/-- How a load from an object presents its offset `o` into the bytes: as `o.toNat`, or, for a
scaled index `x * c + k` (`scaledOffset?`), as `c * x.toNat + k`, which needs the bounds goal to
show that it does not wrap. Returns the offset as a sum for `offsetEq`, the number `N`, and a
function from proofs of `bs.length ≤ 2 ^ 64`, `0 < n` and the bounds goal `N + n ≤ bs.length` to
a proof of `o.toNat = N`. -/
meta def offsetForm (o : Expr) (scaled : Option (Expr × Nat × Nat)) :
    MetaM (Expr × Expr × (Expr → Expr → Expr → MetaM Expr)) := do
  match scaled with
  | none =>
    let N ← mkAppM ``BitVec.toNat #[o]
    return (o, N, fun _ _ _ => mkEqRefl N)
  | some (x, c, k) =>
    let bv (v : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit v)
    let lt (v : Nat) : MetaM Expr := do mkDecideProof (← mkLt (mkNatLit v) (mkNatLit (2 ^ 64)))
    let prod ← mkMul x (bv c)
    let cx ← mkMul (mkNatLit c) (← mkAppM ``BitVec.toNat #[x])
    if k == 0 then
      return (prod, cx, fun hlen hn hin => do
        mkAppM ``AsmExtern.Exec.toNat_mul_of_le #[← lt c, hlen, hn, hin])
    return (← mkAdd prod (bv k), ← mkAdd cx (mkNatLit k), fun hlen hn hin => do
      mkAppM ``AsmExtern.Exec.toNat_mul_add_of_le #[← lt c, ← lt k, hlen, hn, hin])

/-- After a load of `n` bytes at offset `N` of the bytes of the object fact `f`
(`hin : N + n ≤ bs.length`), the value in the goal `g` in terms of the object (`ObjFact.read`):
a header field as the number it holds (`ofInt_ofBytes_nat`), a byte of a `ByteArray` or a
`String` as `b[N]` (`ofInt_ofBytes_byte`), a word of the elements of
a `FloatArray` or an `Array` as `ws[j]` for `N = 8 * j` (`ofInt_ofBytes_word`). The index's bound
is `hin`, the load's bounds goal. -/
meta def readBack (g : MVarId) (f : ObjFact) (N n hin : Expr) : MetaM MVarId := g.withContext do
  let n ← whnfD (← instantiateMVars n)
  let N ← instantiateMVars N
  let hin ← instantiateMVars hin
  let eq? : Option Expr ← try
      match f.read, n.nat? <|> n.rawNatLit? with
      | .nat v, some 8 =>
        if ((← whnfD N).nat? <|> (← whnfD N).rawNatLit?) == some 0 then
          some <$> mkAppOptM ``AsmExtern.ofInt_ofBytes_nat #[v, N, ← mkEqRefl N]
        else pure none
      | .byte b, some 1 => some <$> mkAppOptM ``AsmExtern.ofInt_ofBytes_byte #[b, N, hin]
      | .word ws, some 8 =>
        match ← wordIndex? N with
        | some (j, hj) => some <$> mkAppOptM ``AsmExtern.ofInt_ofBytes_word #[ws, N, j, hj, hin]
        | none => pure none
      | _, _ => pure none
    catch _ => pure none
  let some eq := eq? | return g
  let r ← try some <$> g.rewrite (← g.getType) eq catch _ => pure none
  let some r := r | return g
  g.replaceTargetEq r.eNew r.eqProof

/-- After a load at the offset and of the width of a store before it (`hin`, the load's bounds
goal, about the bytes that the store left, `slice_store`): the value the store wrote. -/
meta def readStored (g : MVarId) (hin : Expr) : TacticM MVarId := do
  let r? ← g.withContext do
    let eq? ← try some <$> mkAppOptM ``AsmExtern.Exec.slice_store #[none, none, none, none, hin]
      catch _ => pure none
    let some eq := eq? | return none
    try some <$> g.rewrite (← g.getType) eq catch _ => pure none
  let some r := r? | return g
  let g ← g.replaceTargetEq r.eNew r.eqProof
  setGoals [g]
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
    [BitVec.ofInt_ofBytes_toBytes, BitVec.ofInt_toInt]))
  getMainGoal

/-- At an integer load from an object, discharge the premises of `kstep`'s load lemma (the goals
`sep` and `len`) from the object fact `f`, for the load's address `addr`: by `obj_slice`, with the
offset as `offsetForm` gives it. Returns the goal to continue from and the bounds goals left. -/
meta def objLoad (sep len main : MVarId) (f : ObjFact) (addr : Expr) :
    TacticM (MVarId × List MVarId × Array Expr) := do
  let scaled ← sep.withContext <| scaledOffset? f.off
  for sc in (if scaled.isSome then [scaled, none] else [none]) do
    let s ← saveState
    let (o, N, mkHN) ← sep.withContext <| offsetForm f.off sc
    let ho ← sep.withContext <| offsetEq addr f.base o
    let (lem, xs, ok) ← sep.withContext do
      let lem ← mkConstWithFreshMVarLevels ``AsmExtern.Exec.obj_slice
      let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
      let ok ← isDefEq xs[4]! f.proof <&&> isDefEq xs[8]! ho <&&> isDefEq xs[9]! N
      return (lem, xs, ok && (← isDefEq concl (← sep.getType)))
    unless ok do
      throwError "asm_exec: could not frame an integer load from an object. The goal:\
        {indentExpr (← instantiateMVars (← sep.getType))}"
    let hin := xs[12]!.mvarId!
    let ok ← len.withContext do
      let pf ← mkAppM ``AsmExtern.FloatStep.slice_length #[.mvar hin]
      if ← isDefEq (← inferType pf) (← len.getType) then len.assign pf; return true
      return false
    unless ok do throwError "asm_exec: internal error: the length of a load"
    -- The scaled form only where the bounds goal shows that the index does not wrap.
    if sc.isSome then
      unless (← boundGoal hin (objs := true)).isEmpty do s.restore; continue
    setGoals [xs[5]!.mvarId!]
    objLen
    let hN ← sep.withContext do
      mkHN (← instantiateMVars xs[5]!)
        (← mkDecideProof (← mkLt (mkNatLit 0) (← instantiateMVars xs[11]!)))
        (← instantiateMVars xs[12]!)
    unless ← sep.withContext (isDefEq xs[10]! hN) do
      throwError "asm_exec: internal error: the offset of a load from an object"
    sep.assign (mkAppN lem xs)
    let main ← readBack main f xs[9]! xs[11]! xs[12]!
    let main ← readStored main (← instantiateMVars xs[12]!)
    setGoals [main]
    normAddr
    let main ← getMainGoal
    let bounds ← if sc.isSome then pure [] else boundGoal hin (objs := true)
    return (main, bounds, ← xs.mapM instantiateMVars)
  throwError "asm_exec: internal error: a load from an object"

/-- At an SSE load from an object, at `addr` (`e` is the load in the goal `g`), rewrite it with
`load_obj` (or `movdqu_obj` for a 16-byte load, `avx`) against the object fact `f`, with the
offset as `offsetForm` gives it. Returns the goal to continue from and the bounds goals left. -/
meta def sseObjLoad (g : MVarId) (e addr : Expr) (f : ObjFact) (avx : Bool := false) :
    TacticM (MVarId × List MVarId) := do
  let scaled ← g.withContext <| scaledOffset? f.off
  for sc in (if scaled.isSome then [scaled, none] else [none]) do
    let s ← saveState
    let (o, N, mkHN) ← g.withContext <| offsetForm f.off sc
    let ho ← g.withContext <| offsetEq addr f.base o
    let (lem, xs) ← g.withContext do
      let lem ← mkConstWithFreshMVarLevels
        (if avx then ``AsmExtern.Exec.movdqu_obj else ``AsmExtern.Exec.load_obj)
      let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
      let some (_, lhs, _) := concl.eq? | throwError "asm_exec: internal error: `load_obj`"
      let ok ← isDefEq lhs e <&&> isDefEq xs[8]! f.proof <&&> isDefEq xs[12]! ho <&&>
        isDefEq xs[13]! N
      -- `hm : s.dmem = m`.
      let some (_, a, b) := (← instantiateMVars (← inferType xs[9]!)).eq?
        | throwError "asm_exec: internal error: `load_obj`"
      unless ok && (← isDefEq a b) do
        throwError "asm_exec: could not rewrite a load from an object. The goal:\
          {indentExpr (← g.getType)}"
      xs[9]!.mvarId!.assign (← mkEqRefl a)
      return (lem, xs)
    let hin := xs[15]!.mvarId!
    if sc.isSome then
      unless (← boundGoal hin (objs := true)).isEmpty do s.restore; continue
    setGoals [xs[10]!.mvarId!]
    objLen
    let hN ← g.withContext do
      mkHN (← instantiateMVars xs[10]!)
        (← mkDecideProof (← mkLt (mkNatLit 0) (← mkAppM
          (if avx then ``AvxWidth.bytes else ``Width.bytes) #[← instantiateMVars xs[3]!])))
        (← instantiateMVars xs[15]!)
    unless ← g.withContext (isDefEq xs[14]! hN) do
      throwError "asm_exec: internal error: the offset of a load from an object"
    let g' ← g.withContext do
      let r ← g.rewrite (← g.getType) (← instantiateMVars (mkAppN lem xs))
      g.replaceTargetEq r.eNew r.eqProof
    let g' ← readBack g' f xs[13]! (← g.withContext do
      mkAppM (if avx then ``AvxWidth.bytes else ``Width.bytes) #[← instantiateMVars xs[3]!])
      xs[15]!
    setGoals [g']
    normAddr
    let main ← getMainGoal
    let bounds ← if sc.isSome then pure [] else boundGoal hin (objs := true)
    return (main, bounds)
  throwError "asm_exec: internal error: a load from an object"

/-- At a load that `kstep` stops at, rewrite it with `load_consts` against `h_consts`, or against
the object fact that holds the address (`pickObj`). Returns the goal to continue from and the
bounds goals left, or `none` if `g` is not at a load. -/
meta def loadStep (g : MVarId) (objs : Array Name := #[]) :
    TacticM (Option (MVarId × List MVarId)) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Kraken.Effects.All 3 do return none
  let e := ty.getArg! 2
  let isAvx := e.isAppOf ``MachineData.loadAvx
  unless isAvx || e.isAppOf ``MachineData.load do return none
  -- `movaps`, `movapd`, `movdqa` and `pcmpeqb` check the alignment of the address; `movdqu`
  -- does not.
  let isAligned := isAvx && e.isAppOfArity ``MachineData.loadAvx 5 &&
    (e.getArg! 4).isConstOf ``Bool.true
  -- Without `h_consts` (in a block), integer loads are framed from `kstep`'s premises
  -- (`intLoad`), but a vector load stops `kstep`, so it is rewritten here against an object fact.
  unless (← g.withContext do return ((← getLCtx).findFromUserName? `h_consts).isSome) ||
      (isAvx && !objs.isEmpty) do
    return none
  if isAligned then
    unless (← g.withContext do return ((← getLCtx).findFromUserName? `h_align).isSome) do
      throwError "asm_exec: an aligned 16-byte load from memory (`movaps`, `movapd`, `movdqa`, \
        `pcmpeqb`) needs the alignment of the constants (`h_align`), which `asm_exec` introduces \
        only for an `Implements` goal. The goal:{indentExpr ty}"
  setGoals [g]
  withMsg m!"could not rewrite a load from memory with the routine's constants. asm_exec \
      handles loads from the constants, at `L(%rip)` or at `disp(%base,%index,scale)`, and from \
      object arguments. The goal:{indentExpr ty}" do
    evalTactic (← `(tactic| first
      | rw [AsmExtern.FloatStep.addr_base_index]
      | rw [AsmExtern.FloatStep.addr_base]
      | skip))
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Reg64s.get64, AsmExtern.FloatStep.lea_rip, Int64.toBitVec_zero, BitVec.add_zero]))
  -- A load from an object argument: the object fact whose bytes hold the address.
  unless objs.isEmpty do
    normAddr
    let g ← getMainGoal
    let e ← instantiateMVars ((← g.getType).getArg! 2)
    let at? : Option (Expr × Expr × Expr) :=
      if e.isAppOf ``MachineData.load && e.getAppNumArgs ≥ 4 then
        let args := e.getAppArgs
        some (args[args.size - 4]!, args[args.size - 3]!,
          mkApp (mkConst ``Width.bytes) args[args.size - 2]!)
      else if e.isAppOfArity ``MachineData.loadAvx 5 then
        some (e.getArg! 0, e.getArg! 1, mkApp (mkConst ``AvxWidth.bytes) (e.getArg! 2))
      else none
    if let some (st, addr, n) := at? then
      if let some f ← g.withContext do
          let n ← whnfD n
          pickObj objs addr (← mkAppM ``MachineData.dmem #[st]) (n.nat? <|> n.rawNatLit?) then
        return some (← sseObjLoad g e addr f isAvx)
  let hc := mkIdent `h_consts
  let main :: hm :: hlen :: bound :: rest ← (do
      withMsg m!"could not rewrite a load from memory with the routine's constants. asm_exec \
          handles loads from the constants, at `L(%rip)` or at `disp(%base,%index,scale)`, and \
          from object arguments. The goal:{indentExpr ty}" do
        if isAvx then
          if isAligned then
            evalTactic (← `(tactic| rw [AsmExtern.FloatStep.loadAvx_consts (h_mem := $hc:ident)
              (h_base := $(mkIdent `h_align):ident) (hm := ?_) (h_len := ?_) (h_in := ?_)
              (h_off := ?_)]))
          else
            evalTactic (← `(tactic| rw [AsmExtern.Exec.movdqu_consts (h_mem := $hc:ident)
              (hm := ?_) (h_len := ?_) (h_in := ?_)]))
        else
          evalTactic (← `(tactic| rw [AsmExtern.FloatStep.load_consts (h_mem := $hc:ident)
            (hm := ?_) (h_len := ?_) (h_in := ?_)]))
      getGoals)
    | throwError "asm_exec: internal error: unexpected goals after `load_consts`"
  setGoals [hm]
  evalTactic (← `(tactic| rfl))
  setGoals [hlen]
  evalTactic (← `(tactic| simp only [List.length_cons, List.length_nil]; lia))
  setGoals [main]
  normAddr
  let main' ← getMainGoal
  let bounds ← boundGoal bound
  -- The alignment obligation of `loadAvx_consts`: the offset of a constant `L(%rip)` normalizes
  -- to a numeral.
  let (offs, rest) ← if isAligned then
      match rest with
      | off :: rest =>
        setGoals [off]
        normAddr
        let gs ← getGoals
        let mut left := []
        for g in gs do
          unless ← closesWithin g (← `(tactic| decide)) boundBudget do
            unless ← closesWithin g (← `(tactic| simp)) boundBudget do
              g.setTag `bound
              left := left ++ [g]
        pure (left, rest)
      | [] => throwError "asm_exec: internal error: no alignment goal after `loadAvx_consts`"
    else pure ([], rest)
  return some (main', bounds ++ offs ++ rest)

/-- At an integer load from the constants, `kstep` applies its load lemma and stops at its
premises: the bytes at the address (a goal `(Eq (?bs.At addr) ⋆ ?R) m`) and their number. This
discharges them from `h_consts` with `consts_slice`. Returns the goal to continue from and the
bounds goals left, or `none` if `gs` is not of this form. -/
meta def intLoad (gs : List MVarId) (objs : Array Name := #[]) :
    TacticM (Option (MVarId × List MVarId)) := do
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let mut sep? := none
  let mut len? := none
  let mut main? := none
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if ty.getAppFn.isConstOf ``Std.ExtHashMap.sep && ty.hasExprMVar then sep? := some g
    else if let some (_, l, _) := ty.eq? then
      if l.isAppOf ``List.length && l.hasExprMVar then len? := some g
    else if ty.isAppOfArity ``Kraken.Effects.All 3 then main? := some g
  let (some sep, some len, some main) := (sep?, len?, main?) | return none
  let hc? ← main.withContext do return (← getLCtx).findFromUserName? `h_consts
  if hc?.isNone && objs.isEmpty then return none
  -- A load from an object argument.
  let mut sep := sep
  unless objs.isEmpty do
    setGoals [sep]
    normAddr
    sep ← getMainGoal
    let sty ← instantiateMVars (← sep.getType)
    if let some addr := eqAtAddr? (sty.getArg! (sty.getAppNumArgs - 3)) then
      let n ← len.withContext do
        let some (_, _, r) := (← instantiateMVars (← len.getType)).eq? | return none
        let r ← whnfD r
        return r.nat? <|> r.rawNatLit?
      if let some f ← sep.withContext (pickObj objs addr sty.appArg! n) then
        let (main, bounds, _) ← objLoad sep len main f addr
        return some (main, bounds)
  let some hc := hc? | return none
  let (lem, xs, ok) ← sep.withContext do
    let lem ← mkConstWithFreshMVarLevels ``AsmExtern.FloatStep.consts_slice
    let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
    let ok ← isDefEq xs[4]! hc.toExpr
    return (lem, xs, ok && (← isDefEq concl (← sep.getType)))
  unless ok do
    throwError "asm_exec: could not frame an integer load from memory with the routine's \
      constants. The goal:{indentExpr (← instantiateMVars (← sep.getType))}"
  sep.assign (mkAppN lem xs)
  let hlen := xs[5]!.mvarId!
  setGoals [hlen]
  evalTactic (← `(tactic| (simp only [List.length_cons, List.length_nil]; lia)))
  let hin := xs[8]!.mvarId!
  let ok ← len.withContext do
    let pf ← mkAppM ``AsmExtern.FloatStep.slice_length #[.mvar hin]
    if ← isDefEq (← inferType pf) (← len.getType) then len.assign pf; return true
    return false
  unless ok do throwError "asm_exec: internal error: the length of a load"
  setGoals [main]
  normAddr
  let main ← getMainGoal
  let bounds ← boundGoal hin
  return some (main, bounds)

/-! ### Stack accesses

With a stack budget or stack arguments, memory is one hypothesis `h_consts`, whose first conjunct
is the constants. The reservation starts as one owned piece at `slotAddr rsp (-d)`; at the first
access to a slot `[o, o + n)` the piece containing it is split in three (`owned_split3`) and the
slot opened (`Owned.elim`), with its bytes `bsᵢ` and their number `hlᵢ`. A store replaces the
slot's bytes (`store_slot`) and the memory after it becomes a fresh variable, so that later
rewriting of the goal does not reach it. The stack arguments are one `Eq` conjunct per word. -/

/-- A piece of the reservation: its offset from `rsp`, its length, and, for a slot that has been
opened, the name of its length hypothesis (`none` for a piece that is still owned). -/
meta structure Piece where
  off : Int
  len : Nat
  slot : Option Name
  deriving Inhabited

/-- The stack layout of one path. -/
meta structure StackState where
  /-- The stack budget and the number of stack argument words. -/
  d : Nat
  k : Nat
  pieces : Array Piece
  /-- The splits made, in order, as the arguments `(o, a, n, b, m)` of `owned_split3`: replayed
  on the postcondition. -/
  splits : Array (Int × Nat × Nat × Nat × Nat)
  /-- The constants' conjunct, kept first in `h_consts`. -/
  consts : Expr
  /-- The number of the next slot and the next memory variable. -/
  fresh : Nat
  deriving Inhabited

/-- An integer literal as a term. -/
meta def intStx (o : Int) : MetaM Term :=
  if o < 0 then `(term| (-$(Syntax.mkNumLit (toString o.natAbs)) : Int))
  else `(term| ($(Syntax.mkNumLit (toString o.toNat)) : Int))

/-- `t.regs.rsp.toBitVec`. -/
meta def rspStx : MetaM Term := pure (mkIdent `t.regs.rsp.toBitVec)

/-- The address of a conjunct `Eq (bs.At a)` (or `RetCell ra a`, or `Owned n a`). -/
meta def atomAddr? (atom : Expr) : MetaM (Option Expr) := do
  let atom ← if atom.isAppOf ``Kraken.X64.Stack.RetCell then whnfR atom else pure atom
  if atom.isAppOfArity ``Eq 2 then
    let l := atom.appArg!
    if l.isAppOfArity ``List.At 3 then return some l.appArg!
  if atom.isAppOfArity ``Kraken.X64.Stack.Owned 2 then return some atom.appArg!
  return none

/-- `pickAtom`, for the conjunct at address `a` of the hypothesis `h_consts`. -/
meta def pickAt (a : Expr) (owned : Bool := false) : MetaM Expr := do
  let some hc := (← getLCtx).findFromUserName? `h_consts
    | throwError "asm_exec: internal error: no `h_consts`"
  let some pf ← pickAtom hc.toExpr fun atom => do
      unless atom.isAppOf ``Kraken.X64.Stack.Owned == owned do return false
      return (← atomAddr? atom) == some a
    | throwError "asm_exec: internal error: no conjunct at{indentExpr a}"
  return pf

/-- `slotAddr t.regs.rsp.toBitVec o` (`rsp` itself for `o = 0`), in the current context. -/
meta def slotExpr (o : Int) : TacticM Expr := do
  let rspE ← Term.TermElabM.run' (Term.elabTerm (← rspStx) none)
  if o == 0 then return rspE
  mkAppM ``AsmExtern.StackStep.slotAddr #[rspE, toExpr o]

/-- The constants' conjunct: the first of `h_consts`. -/
meta def constsAtom : MetaM Expr := do
  let some hc := (← getLCtx).findFromUserName? `h_consts
    | throwError "asm_exec: internal error: no `h_consts`"
  return sepLeft (← instantiateMVars hc.type)

/-- Re-establish `h_consts`, with the constants first, from the hypothesis `h` (an fvar), in goal
`g`. -/
meta def reconsts (g : MVarId) (h : Expr) (consts : Expr) : TacticM MVarId := g.withContext do
  let some pf ← pickAtom h fun atom => pure (atom == consts)
    | throwError "asm_exec: internal error: the constants are not a conjunct"
  let (_, g) ← (← g.assert `h_consts (← inferType pf) pf).intro1P
  return g

/-- The offset from the entry `rsp` of an address, if it is `rsp` with closed terms added and
subtracted (`rsp + c`, and after `rsp` has moved, `rsp - c + d` or `d + (rsp - c)`). -/
meta partial def stackOffset? (addr : Expr) : MetaM (Option Int) := do
  let isRsp (e : Expr) : Bool :=
    e.isAppOfArity ``UInt64.toBitVec 1 && (e.getArg! 0).isAppOfArity ``Reg64s.rsp 1
  let closed (c : Expr) : MetaM (Option Int) := do
    if c.hasFVar || c.hasMVar then return none
    let v ← reduce (← mkAppM ``BitVec.toInt #[c])
    match v with
    | .app (.const ``Int.ofNat _) n => return (n.rawNatLit? <|> n.nat?).map Int.ofNat
    | .app (.const ``Int.negSucc _) n =>
      return (n.rawNatLit? <|> n.nat?).map fun n => -((n : Int) + 1)
    | _ => return none
  if isRsp addr then return some 0
  if addr.isAppOfArity ``HAdd.hAdd 6 then
    if let some o ← stackOffset? (addr.getArg! 4) then
      let some c ← closed (addr.getArg! 5) | return none
      return some (o + c)
    let some o ← stackOffset? (addr.getArg! 5) | return none
    let some c ← closed (addr.getArg! 4) | return none
    return some (c + o)
  if addr.isAppOfArity ``HSub.hSub 6 then
    let some o ← stackOffset? (addr.getArg! 4) | return none
    let some c ← closed (addr.getArg! 5) | return none
    return some (o - c)
  return none

/-- Unfold, in the target of `g`, the values of `rsp` that `kstep` binds with `let` at a `push`
or a `pop` (`let rsp := …`), so that the addresses of stack accesses are `rsp` plus closed terms
(`stackOffset?`). -/
meta def zetaRsp (g : MVarId) : MetaM MVarId := g.withContext do
  if ← g.isAssigned then return g
  let fvs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isLet && ((d.value.find? (·.isAppOf ``Reg64s.rsp)).isSome ||
        acc.any d.value.containsFVar) then acc.push d.fvarId else acc
  if fvs.isEmpty then return g
  let ty ← instantiateMVars (← g.getType)
  unless fvs.any ty.containsFVar do return g
  let mut ty' := ty
  for _ in [0:fvs.size] do
    ty' ← zetaDeltaFVars ty' fvs
  g.replaceTargetDefEq ty'

/-- Open the slot `[o, o + n)` of the reservation in goal `g` (`h_consts` about memory `m`),
splitting the owned piece that contains it. Returns the goal, the state, and the name of the
slot's length hypothesis. -/
meta def openSlot (g : MVarId) (st : StackState) (o : Int) (n : Nat) :
    TacticM (MVarId × StackState × Name) := do
  let some i := st.pieces.findIdx? fun p => p.off ≤ o && o + n ≤ p.off + p.len
    | throwError "asm_exec: the {n}-byte stack access at {o}(%rsp) overlaps two slots. asm_exec \
        handles stack accesses that reuse a slot only at the same offset and width"
  let p := st.pieces[i]!
  if let some hl := p.slot then
    unless p.off == o && p.len == n do
      throwError "asm_exec: the {n}-byte stack access at {o}(%rsp) reuses part of the slot \
        [{p.off}, {p.off + p.len}). asm_exec handles stack accesses that reuse a slot only at \
        the same offset and width"
    return (g, st, hl)
  let a := (o - p.off).toNat
  let b := (p.off + p.len - (o + n)).toNat
  let hl := Name.mkSimple s!"hl{st.fresh.toSubscriptString}"
  let bs := Name.mkSimple s!"bs{st.fresh.toSubscriptString}"
  setGoals [g]
  let rsp ← rspStx
  let num (k : Nat) : Term := Syntax.mkNumLit (toString k)
  if a > 0 || b > 0 then
    evalTactic (← `(tactic|
      rw [AsmExtern.StackStep.owned_split3 $rsp $(← intStx p.off) $(num a) $(num n) $(num b)
        $(num p.len) rfl (by decide) $(← intStx o) $(← intStx (o + n)) (by decide) (by decide)]
        at $(mkIdent `h_consts):ident))
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Kraken.X64.Stack.Owned.zero, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep]
      at $(mkIdent `h_consts):ident))
  let g ← getMainGoal
  let (pf, consts) ← g.withContext do
    let slot ← mkAppM ``AsmExtern.StackStep.slotAddr
      #[← Term.TermElabM.run' (Term.elabTerm (← rspStx) none), toExpr o]
    return (← pickAt slot (owned := true), ← constsAtom)
  let (g, hslot) ← g.withContext do
    let elim ← mkAppM ``Kraken.X64.Stack.Owned.elim #[pf]
    let ty ← instantiateMVars (← inferType elim)
    let some (α, p) := ty.app2? ``Exists | throwError "asm_exec: internal error (Owned.elim)"
    let goalTy ← g.getType
    withLocalDeclD bs α fun x => do
      let body := p.beta #[x]
      let some (A, B) := body.app2? ``And | throwError "asm_exec: internal error (Owned.elim)"
      withLocalDeclD hl A fun hx => withLocalDeclD `h_slot B fun hs => do
        let ng ← mkFreshExprSyntheticOpaqueMVar goalTy (← g.getTag)
        let inner ← mkLambdaFVars #[hx, hs] ng
        let outer ← withLocalDeclD `h_and body fun hb => do
          mkLambdaFVars #[x, hb] (mkApp4 (mkConst ``And.elim [Level.zero]) A B goalTy inner |>.app hb)
        g.assign (mkApp5 (mkConst ``Exists.elim [← getLevel α]) α p goalTy elim outer)
        return (ng.mvarId!, hs)
  let g ← reconsts g hslot consts
  let parts := (if a > 0 then #[{ off := p.off, len := a, slot := none : Piece }] else #[]) ++
    #[{ off := o, len := n, slot := some hl : Piece }] ++
    (if b > 0 then #[{ off := o + n, len := b, slot := none : Piece }] else #[])
  let pieces := st.pieces.extract 0 i ++ parts ++ st.pieces.extract (i + 1) st.pieces.size
  let splits := if a > 0 || b > 0 then st.splits.push (p.off, a, n, b, p.len) else st.splits
  let st' : StackState := { st with pieces := pieces, splits := splits, fresh := st.fresh + 1 }
  return (g, st', hl)

/-- The outcome of `stackAccess`. -/
meta inductive StackStep where
  /-- Not an access to the stack. -/
  | none
  /-- The slot `[o, o + n)` must be opened first, in the goal before the step. -/
  | openFirst (o : Int) (n : Nat)
  /-- The access is framed: continue from the goal, in the state. -/
  | done (g : MVarId) (st : StackState)

/-- At a load from or a store to the stack, where `kstep` stops at the premises of its load or
store lemma (`gs`: a goal `(Eq (?bs.At addr) ⋆ ?R) m`, the number of bytes, and the main goal):
frame the access with its slot. -/
meta def stackAccess (gs : List MVarId) (st : StackState) : TacticM StackStep := do
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let mut sep? := none
  let mut len? := none
  let mut main? := none
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if ty.getAppFn.isConstOf ``Std.ExtHashMap.sep && ty.hasExprMVar then sep? := some g
    else if let some (_, l, _) := ty.eq? then
      if l.isAppOf ``List.length && l.hasExprMVar then len? := some g
    else if ty.isAppOfArity ``Kraken.Effects.All 3 then main? := some g
  let (some sep, some len, some main) := (sep?, len?, main?) | return .none
  -- The address, normalized.
  let s ← saveState
  setGoals [sep]
  normAddr
  let sep ← getMainGoal
  let sepTy ← instantiateMVars (← sep.getType)
  let atom := sepLeft sepTy
  let addr := atom.appArg!.appArg!
  let some o ← stackOffset? addr | s.restore; return .none
  let lenTy ← instantiateMVars (← len.getType)
  let some (_, _, nE) := lenTy.eq?
    | throwError "asm_exec: internal error: the length of a stack access"
  let nE ← whnfD nE
  let some n := nE.rawNatLit? <|> nE.nat? |
    throwError "asm_exec: internal error: the width of a stack access{indentExpr nE}"
  let mainTy ← instantiateMVars (← main.getType)
  let store? := mainTy.find? fun e => e.isAppOfArity ``Mem.storeInt 5
  let isStore := store?.isSome
  -- The slot.
  let hl? ← if o == 0 then
      -- The return cell (the `ret`).
      pure none
    else if o ≥ 8 then do
      unless (o - 8) % 8 == 0 && (o - 8) / 8 < st.k && n == 8 && !isStore do
        throwError "asm_exec: the {n}-byte stack {if isStore then "store" else "load"} at \
          {o}(%rsp) is not a load of a whole stack argument word. asm_exec handles loads of \
          whole stack argument words only"
      pure none
    else
      match st.pieces.find? fun p => p.off ≤ o && o + n ≤ p.off + p.len with
      | some { slot := some hl, off, len } =>
        unless off == o && len == n do
          throwError "asm_exec: the {n}-byte stack access at {o}(%rsp) reuses part of the slot \
            [{off}, {off + len}). asm_exec handles stack accesses that reuse a slot only at \
            the same offset and width"
        pure (some hl)
      | _ => s.restore; return .openFirst o n
  -- The premise, from `h_consts`, at the slot's address.
  let pickG ← sep.withContext do
    let rspE ← Term.TermElabM.run' (Term.elabTerm (← rspStx) none)
    -- The return cell is at `rsp` itself, and other slots at `slotAddr rsp o`.
    if o == 0 && addr == rspE then return sep
    let slot ← if o == 0 then pure rspE else mkAppM ``AsmExtern.StackStep.slotAddr #[rspE, toExpr o]
    let hm ← mkFreshExprMVar (← mkEq addr slot)
    setGoals [hm.mvarId!]
    withMsg m!"could not normalize the address of a stack access{indentExpr addr}" do
      evalTactic (← `(tactic|
        first
          | (simp only [AsmExtern.StackStep.slotAddr]; done)
          | ((try simp only [AsmExtern.StackStep.slotAddr]); bv_omega)
          | rfl))
    let pickTy := sepTy.replace fun e => if e == addr then some slot else none
    let pick ← mkFreshExprMVar pickTy
    let pf ← mkAppM ``AsmExtern.StackStep.sep_addr_congr #[← instantiateMVars hm, pick]
    unless ← isDefEq (← sep.getType) (← inferType pf) do
      throwError "asm_exec: internal error: the address of a stack access"
    sep.assign pf
    return pick.mvarId!
  -- The slot's conjunct, first, from `h_consts`.
  let slotAddrE := (sepLeft (← instantiateMVars (← pickG.getType))).appArg!.appArg!
  let pf ← pickG.withContext (pickAt slotAddrE)
  unless ← pickG.withContext (do isDefEq (← pickG.getType) (← inferType pf)) do
    throwError "asm_exec: internal error: the premise of a stack access"
  pickG.assign pf
  -- The number of bytes.
  setGoals [len]
  let hlTac ← match hl? with
    | some hl => `(tactic| exact $(mkIdent hl):ident)
    | none => `(tactic| exact Int.toBytes_length _ _)
  unless ← len.isAssigned do
    withMsg m!"the {n}-byte stack access at {o}(%rsp) does not have the width of its slot" do
      evalTactic (← `(tactic| first
        | $hlTac:tactic
        | (simp only [Int.toBytes_length]; done)
        | (simp only [Int.toBytes_length]; rfl)
        | assumption))
  let mut main := main
  let mut st := st
  if isStore then
    let some e := store? | unreachable!
    unless o < 0 do
      throwError "asm_exec: internal error: a stack store outside the reservation"
    -- The new memory: `store_slot`, then a fresh variable.
    let (addr', v) := (e.getArg! 2, e.getArg! 4)
    let ha ← main.withContext do
      let rspE ← Term.TermElabM.run' (Term.elabTerm (← rspStx) none)
      let goalTy ← mkEq addr' (← mkAppM ``AsmExtern.StackStep.slotAddr #[rspE, toExpr o])
      let hm ← mkFreshExprMVar goalTy
      setGoals [hm.mvarId!]
      withMsg m!"could not normalize the address of a stack store{indentExpr addr'}" do
        normAddr
        evalTactic (← `(tactic|
          first
            | (simp only [AsmExtern.StackStep.slotAddr]; done)
            | ((try simp only [AsmExtern.StackStep.slotAddr]); bv_omega)
            | rfl))
      instantiateMVars hm
    -- The slot, framed, and its length, in the main goal's context.
    let hnew ← main.withContext do
      let pickPf ← pickAt (← slotExpr o)
      let some bs ← atomBytes? (sepLeft (← instantiateMVars (← inferType pickPf)))
        | throwError "asm_exec: internal error: the bytes of a stack slot"
      let hlPf ← if bs.isAppOf ``Int.toBytes then
          mkAppM ``Int.toBytes_length #[bs.getArg! 0, bs.getArg! 1]
        else match hl? with
          | some hl => do
            let some d := (← getLCtx).findFromUserName? hl
              | throwError "asm_exec: internal error: no length hypothesis `{hl}`"
            pure d.toExpr
          | none => throwError "asm_exec: internal error: a store outside the reservation"
      let hlPf ← mkExpectedTypeHint hlPf (← mkEq (← mkAppM ``List.length #[bs]) (e.getArg! 3))
      mkAppM ``AsmExtern.StackStep.store_slot #[pickPf, hlPf, ha, v]
    let hnewTy ← main.withContext do instantiateMVars (← inferType hnew)
    let name := Name.mkSimple s!"m{st.fresh.toSubscriptString}"
    let g ← main.assert `h_store hnewTy hnew
    let (_, g) ← g.generalize #[{ expr := e, xName? := name }]
    let (_, g) ← g.intro1P
    main := g
    let (hstore, consts) ← main.withContext do
      let some d := (← getLCtx).findFromUserName? `h_store | throwError "asm_exec: internal error"
      return (d.toExpr, ← constsAtom)
    main ← reconsts main hstore consts
    st := { st with fresh := st.fresh + 1 }
  else
    -- A load: `Int.ofBytes` of the bytes of a store, back to the stored value.
    setGoals [← normWidths main]
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
      [BitVec.ofInt_ofBytes_toBytes, BitVec.ofInt_toInt]))
    main ← getMainGoal
  return .done main st

/-- A stack load of an SSE row (`movss`/`movsd` from `disp(%rsp)`, or a scalar operation with a
stack source), where `kstep` stops: frame it. Returns `none` if `g` is not at one. -/
meta partial def sseStack (g : MVarId) (st : StackState) :
    TacticM (Option (List MVarId × StackState)) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Kraken.Effects.All 3 do return none
  let e := ty.getArg! 2
  unless e.isAppOf ``MachineData.load do return none
  unless (e.find? (·.isConstOf ``Reg64.rsp)).isSome do return none
  let s ← saveState
  setGoals [g]
  let gs ← runKStep (← getMainGoal)
  match ← stackAccess gs st with
  | .openFirst o n =>
    s.restore
    let (g, st, _) ← openSlot g st o n
    sseStack g st
  | .done g st => return some ([g], st)
  | .none =>
    s.restore
    return none

/-- The memory part of the postcondition of one path with stack accesses: the reservation split
as on the path, the stack arguments one word per conjunct, the constants as in `h_consts`
(`constsRw`), and each opened slot and the return cell owned again. -/
meta def frameMem (g : MVarId) (st : StackState) (constsRw : TSyntax `tactic) : TacticM Unit := do
  setGoals [g]
  let rsp ← rspStx
  let num (k : Nat) : Term := Syntax.mkNumLit (toString k)
  if st.d > 0 then
    evalTactic (← `(tactic| first
      | rw [AsmExtern.StackStep.reserve_eq $(num st.d) $rsp $(← intStx (-(st.d : Int))) (by decide)]
      | rw [AsmExtern.StackStep.reserve_eq' $(num st.d) $rsp $(← intStx (-(st.d : Int))) (by decide)]))
    for (o, a, n, b, m) in st.splits do
      evalTactic (← `(tactic|
        rw [AsmExtern.StackStep.owned_split3 $rsp $(← intStx o) $(num a) $(num n) $(num b)
          $(num m) rfl (by decide) $(← intStx (o + a)) $(← intStx (o + a + n)) (by decide)
          (by decide)]))
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [Kraken.X64.Stack.Owned.zero, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep]))
  if st.k > 0 then
    evalTactic (← `(tactic| rw [AsmExtern.StackStep.stackArgs_words _ _ (by simp [AsmExtern.maxStackArgs])]))
    evalTactic (← `(tactic| simp only [AsmExtern.StackStep.Words, Std.ExtHashMap.sep_emp,
      Int.reduceAdd]))
  evalTactic constsRw
  let mut g ← getMainGoal
  let m := sepMem (← instantiateMVars (← g.getType))
  let rspE ← g.withContext do Term.TermElabM.run' (Term.elabTerm rsp none)
  let mut cells : Array (Expr × Nat × Option Name) := #[(rspE, 8, none)]
  for p in st.pieces do
    if let some hl := p.slot then
      cells := cells.push (← mkAppM ``AsmExtern.StackStep.slotAddr #[rspE, toExpr p.off],
        p.len, some hl)
  for (a, n, hl?) in cells do
    let g' ← g.withContext do
      let pf ← pickAt a
      let some bs := (← atomBytes? (sepLeft (← instantiateMVars (← inferType pf))))
        | throwError "asm_exec: internal error: no bytes at{indentExpr a}"
      let hlPf ← if bs.isAppOf ``Int.toBytes then
          mkAppM ``Int.toBytes_length #[bs.getArg! 0, bs.getArg! 1]
        else match hl? with
          | some hl => do
            let some d := (← getLCtx).findFromUserName? hl
              | throwError "asm_exec: internal error: no length hypothesis `{hl}`"
            pure d.toExpr
          | none => throwError "asm_exec: internal error: the return cell"
      let owned ← mkAppOptM ``Kraken.X64.Stack.Owned.intro
        #[mkNatLit n, a, bs, none, m, pf, hlPf]
      let (_, g') ← (← g.assert `h_consts (← inferType owned) owned).intro1P
      return g'
    g := g'
  setGoals [g]
  evalTactic (← `(tactic| ecancel))

/-! ### Paths, joins and named values

`asm_exec` runs the routine one instruction at a time. At a branch (a conditional jump, or an
instruction whose effect branches) it runs both sides as far as the branch's immediate
post-dominator in the control-flow graph, the first instruction that every path from the branch
reaches, and joins them there: the state after the join holds a new variable for each value that
the two sides leave different, with its definition `x = if c then a else b` as a hypothesis. A
routine with `n` branches in sequence is then run along `O(n)` instructions, not `2 ^ n` paths.
Paths that do not meet again (two `ret`s) stay separate goals, with their branch conditions
`hb₁`, `hb₂`, … as hypotheses.

The values computed along a path are named: Kraken's `kstep` introduces each intermediate value
as a `let`, and `asm_exec` names the value written to a register after that register (`rax₁`,
`rax₂`, …). At the end of a path, each named value becomes a variable with its definition as a
hypothesis (`hrax₁ : rax₁ = …`); a value used at most once is substituted into its use, so a small
routine's goal is one term, and a large routine's goal is a chain of short definitions. -/

/-- What a directive does to control flow. -/
meta inductive Ctl where
  | label (l : String)
  | next
  | jcc (l : String)
  | jmp (l : String)
  | ret
  | other
  deriving Inhabited, BEq

/-- The control-flow graph of a program, by directive index. -/
meta structure ProgInfo where
  ctl : Array Ctl
  labels : Std.HashMap String Nat
  /-- The immediate post-dominator of each directive; `ctl.size` stands for the exit. -/
  ipdom : Array Nat
  deriving Inhabited

meta def strLit? (e : Expr) : MetaM (Option String) := do
  match ← whnfD e with
  | .lit (.strVal s) => return some s
  | _ => return none

meta def ctlOf (d : Expr) : MetaM Ctl := do
  let d ← whnfD d
  if d.isAppOfArity ``Kraken.Directive.label 3 then
    return match ← strLit? (d.getArg! 2) with
      | some l => .label l
      | none => .other
  unless d.isAppOfArity ``Kraken.Directive.instr 3 do return .other
  let i ← whnfD (d.getArg! 2)
  unless i.isAppOfArity ``Instr.regular 3 do return .next
  let op ← whnfD (i.getArg! 2)
  let target (t : Expr) (k : String → Ctl) : MetaM Ctl := do
    match ← strLit? t with
    | some l => return k l
    | none => return .other
  if op.isAppOfArity ``Operation.jcc 3 then target (op.getArg! 2) .jcc
  else if op.isAppOfArity ``Operation.jrcxz 2 then target (op.getArg! 1) .jcc
  else if op.isAppOfArity ``Operation.jmp 2 then
    match (op.getArg! 1).find? (·.isAppOfArity ``ConstExpr.label 1) with
    | some e => target e.appArg! .jmp
    | none => return .other
  else if op.isAppOfArity ``Operation.ret 1 then return .ret
  else if op.isAppOfArity ``Operation.call 2 then return .other
  else return .next

/-- The elements of a list literal, up to `whnfD`. -/
meta partial def listElems (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then listElems (e.getArg! 2) (acc.push (e.getArg! 1))
  else if e.isAppOfArity ``List.nil 1 then return acc
  else throwError "asm_exec: could not read the program as a list of directives{indentExpr e}"

/-- Whether the program `prog` has no data directive, no vector instruction and no memory
operand, read from its directives up to `whnfD`: such a routine reads only its return slot. -/
meta def memoryFree (prog : Expr) : MetaM Bool := do
  for d in ← listElems prog do
    let d ← whnfD d
    if d.isAppOf ``Kraken.Directive.byteArray || d.isAppOf ``Kraken.Directive.word then
      return false
    unless d.isAppOfArity ``Kraken.Directive.instr 3 do continue
    let i ← whnfD (d.getArg! 2)
    unless i.isAppOfArity ``Instr.regular 3 do return false
    let op ← instantiateMVars (← whnfD (i.getArg! 2))
    if (op.find? (·.isAppOf ``RegOrMem.mem)).isSome then return false
  return true

/-- Whether the program `prog` has an instruction whose memory operand must be aligned (the
memory forms of `movaps`, `movapd`, `movdqa` and `pcmpeqb`, `instrAlign`), read from its
directives up to `whnfD`. Its proof then uses the alignment of the constants (`ConstsAligned`). -/
meta def alignedLoads (prog : Expr) : MetaM Bool := do
  for d in ← listElems prog do
    let d ← whnfD d
    unless d.isAppOfArity ``Kraken.Directive.instr 3 do continue
    let i ← whnfD (d.getArg! 2)
    unless i.isAppOfArity ``Instr.avx 3 do continue
    let op ← whnfD (i.getArg! 2)
    unless op.isAppOfArity ``AvxOperation.movaps 3 || op.isAppOfArity ``AvxOperation.movapd 3 ||
        op.isAppOfArity ``AvxOperation.movdqa 3 || op.isAppOfArity ``AvxOperation.pcmpeqb 3 do
      continue
    if (← whnfD (op.getArg! 2)).isAppOf ``AvxRegOrMem.mem then return true
  return false

/-- The successors of directive `i`; `n` is the exit. -/
meta def Ctl.succs (c : Ctl) (labels : Std.HashMap String Nat) (i n : Nat) : List Nat :=
  let lbl (l : String) := labels.getD l n
  match c with
  | .label _ | .next => [min (i + 1) n]
  | .jcc l => [min (i + 1) n, lbl l]
  | .jmp l => [lbl l]
  | .ret | .other => [n]

/-- The control-flow graph of `prog`, with immediate post-dominators (by the iterative
data-flow computation of the post-dominator sets). -/
meta def progInfo (prog : Expr) : MetaM ProgInfo := do
  let ds ← listElems prog
  let ctl ← ds.mapM ctlOf
  let n := ctl.size
  let mut labels : Std.HashMap String Nat := {}
  for c in ctl, i in [0:n] do
    if let .label l := c then
      unless labels.contains l do labels := labels.insert l i
  -- `pdom[i]` as a bit array over `0..n`.
  let full := Array.replicate (n + 1) true
  let mut pdom : Array (Array Bool) := Array.replicate n full
  pdom := pdom.push ((Array.replicate (n + 1) false).set! n true)
  let mut changed := true
  while changed do
    changed := false
    for i' in [0:n] do
      let i := n - 1 - i'
      let ss := ctl[i]!.succs labels i n
      let mut s := full
      for j in ss do
        s := (s.zip pdom[j]!).map fun (a, b) => a && b
      s := s.set! i true
      if s != pdom[i]! then
        pdom := pdom.set! i s
        changed := true
  let size (i : Nat) : Nat := pdom[i]!.foldl (fun k b => if b then k + 1 else k) 0
  let ipdom := (List.range n).toArray.map fun i => Id.run do
    let mut best := n
    let mut bestSize := 0
    for d in [0:n+1] do
      if d != i && pdom[i]![d]! then
        let sz := size d
        if sz > bestSize then
          best := d
          bestSize := sz
    return best
  return { ctl, labels, ipdom }

/-- The directive index of the program counter of a goal `Eventually _ _ ⟨s, addrOf k⟩`. -/
meta def pcIdx? (ty : Expr) : MetaM (Option Nat) := do
  unless ty.isAppOfArity ``Eventually 4 do return none
  let st := ty.getArg! 3
  unless st.isAppOfArity ``Kraken.MachineState.mk 3 do return none
  let pc := st.getArg! 2
  unless pc.isAppOfArity ``Kraken.Executable.addrOf 4 do return none
  let k := pc.getArg! 3
  if let some n := k.nat? <|> k.rawNatLit? then return some n
  Meta.evalNat k

/-- Whether the directives in `[k, j)` are all labels. -/
meta def ProgInfo.labelRun (info : ProgInfo) (k j : Nat) : Bool :=
  k ≤ j && (List.range (j - k)).all fun d => match info.ctl[k + d]? with
    | some (.label _) => true
    | _ => false

/-- The first instruction at or after `k` (past labels). -/
meta def ProgInfo.instrAt (info : ProgInfo) (k : Nat) : Nat := Id.run do
  let mut k := k
  while (match info.ctl[k]? with | some (.label _) => true | _ => false) do k := k + 1
  return k

/-- A label directive takes no time: the state at it is the state after it. -/
theorem step_label {σ : MachineState → (MachineState → Prop) → Prop} {p : Program}
    [Kraken.WellFormedLayout p] {k : Nat} {l : Kraken.Label}
    (hd : p[k]? = some (.label l)) {post : MachineState → Prop} {s : MachineData}
    (h : Eventually σ post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually σ post ⟨s, p.toExecutable.addrOf k⟩ := by
  rwa [Profile.addrOf_eq_of_labels (k := k) (j := k + 1) (by lia)
    (fun m h1 h2 => ⟨l, by rw [show m = k by lia]; exact hd⟩)]

/-- Move the goal at directive `k` to directive `j`, past the labels in `[k, j)`. -/
meta def advanceLabels (g : MVarId) (k j : Nat) : TacticM MVarId := do
  let mut g := g
  for i in [k:j] do
    setGoals [g]
    evalTactic (← `(tactic| refine AsmExtern.Exec.step_label (k := $(Syntax.mkNumLit (toString i)))
      rfl ?_))
    g ← getMainGoal
  return g

/-- The general-purpose registers, in the order of `Reg64s.mk`. -/
meta def regNames : Array String :=
  #["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp", "r8", "r9", "r10", "r11", "r12",
    "r13", "r14", "r15"]

/-- The flags, in the order of `StatusFlags.mk`. -/
meta def flagNames : Array String := #["cf", "pf", "af", "zf", "sf", "of"]

/-- `e` with the `let`s and `have`s at its head instantiated. -/
meta partial def zetaHead (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => zetaHead (b.instantiate1 v)
  | .mdata _ e => zetaHead e
  | e => e

/-- The arguments of `e` if it is (up to its head `let`s) an application of the constructor `c`
with `n` arguments. -/
meta def ctorArgs? (e : Expr) (c : Name) (n : Nat) : MetaM (Option (Array Expr)) := do
  let e := zetaHead (← instantiateMVars e)
  if e.isAppOfArity c n then return some e.getAppArgs
  let e ← whnfR e
  if e.isAppOfArity c n then return some e.getAppArgs
  return none

/-- The fields of a machine state: the 16 registers, the vector registers, the 6 flags, the
direction flag and memory. -/
meta def stateFields? (d : Expr) : MetaM (Option (Array Expr)) := do
  let some md ← ctorArgs? d ``MachineData.mk 5 | return none
  let some rs ← ctorArgs? md[0]! ``Reg64s.mk 16 | return none
  let some fl ← ctorArgs? md[2]! ``StatusFlags.mk 6 | return none
  return some (rs ++ #[md[1]!] ++ fl ++ #[md[3]!, md[4]!])

/-- The machine state with the fields `fs` (as `stateFields?` returns them). -/
meta def mkState (fs : Array Expr) : Expr :=
  mkAppN (mkConst ``MachineData.mk) #[mkAppN (mkConst ``Reg64s.mk) (fs.extract 0 16), fs[16]!,
    mkAppN (mkConst ``StatusFlags.mk) (fs.extract 17 23), fs[23]!, fs[24]!]

/-- The name of each field of `stateFields?`. -/
meta def fieldName (i : Nat) : String :=
  if i < 16 then regNames[i]! else if i == 16 then "zmms" else if i < 23 then flagNames[i - 17]!
  else if i == 23 then "df" else "mem"

/-- The next name in the sequence `base₁`, `base₂`, …. -/
meta def freshName (counters : IO.Ref (Std.HashMap String Nat)) (base : String) :
    TacticM Name := do
  let n := ((← counters.get).getD base 0) + 1
  counters.modify (·.insert base n)
  return Name.mkSimple s!"{base}{n.toSubscriptString}"

/-- The state of a goal `Eventually _ _ ⟨s, pc⟩`. -/
meta def evState? (ty : Expr) : Option Expr := do
  guard (ty.isAppOfArity ``Eventually 4)
  let st := ty.getArg! 3
  guard (st.isAppOfArity ``Kraken.MachineState.mk 3)
  return st.getArg! 1

/-- `commuteLitAdds` for the registers of the state of the target (`Eventually r P ⟨s, pc⟩`) other
than `rsp`, whose sums the stack accesses read as they are: each register whose value hides a sum
`a + c` with `c` a large literal under `have`s gets them unfolded (`zetaLitAdds`), and the sum is
rewritten as `c + a`. `run` calls this after `commuteLitAdds`. -/
meta def commuteStateLitAdds (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some st := evState? ty | return g
  let some md ← ctorArgs? st ``MachineData.mk 5 | return g
  let some rs ← ctorArgs? md[0]! ``Reg64s.mk 16 | return g
  let rs' := rs.mapIdx fun i v => if i == 6 then v else zetaLitAdds v
  if rs'.all (litRightAdds · |>.isEmpty) then return g
  let regs := mkAppN (mkConst ``Reg64s.mk) rs'
  let ms := ty.getArg! 3
  let st' := mkAppN (mkConst ``MachineData.mk) (md.set! 0 regs)
  let args := ty.getAppArgs.set! 3 (mkApp3 ms.getAppFn (ms.getArg! 0) st' (ms.getArg! 2))
  let mut g ← g.replaceTargetDefEq (mkAppN ty.getAppFn args)
  for v in rs' do
    for e in litRightAdds v do
      let pf ← mkAppM ``BitVec.add_comm #[e.getArg! 4, e.getArg! 5]
      let r ← g.rewrite (← instantiateMVars (← g.getType)) pf
      g ← g.replaceTargetEq r.eNew r.eqProof
  return g

/-- The side of `v`, an `if` on a closed condition, that the condition selects, if it reduces
to `true` or `false`. -/
meta def decideIte? (v : Expr) : MetaM (Option Expr) := do
  unless v.isAppOfArity ``ite 5 do return none
  let c := v.getArg! 1
  if c.hasFVar || c.hasMVar then return none
  let b ← whnfD (mkApp2 (mkConst ``Decidable.decide) c (v.getArg! 2))
  if b.isConstOf ``Bool.true then return some (v.getArg! 3)
  if b.isConstOf ``Bool.false then return some (v.getArg! 4)
  return none

/-- The `let`s of `g` whose value is an `if` on a closed condition (`w == .W8` for the width of
`mul`) get the side that the condition selects as their value. -/
meta partial def decideLets (g : MVarId) : MetaM MVarId := g.withContext do
  let mut found : Option (LocalDecl × Expr) := none
  for d? in (← getLCtx).decls do
    let some d := d? | continue
    let some v := d.value? | continue
    if let some v' ← decideIte? v then
      found := some (d, v')
      break
  let some (d, v') := found | return g
  let (fvs, g) ← g.revert #[d.fvarId] (preserveOrder := true)
  let g ← g.withContext do
    let .letE n t _ b nd := (← g.getType) | throwError "asm_exec: internal error: a `let`"
    g.replaceTargetDefEq (.letE n t v' b nd)
  let (_, g) ← g.introNP fvs.size
  decideLets g

/-- Name the values that the last step wrote to registers: a `let` that `kstep` introduced,
held by a register, becomes `rax₁`, `rax₂`, …. -/
meta def nameRegs (g : MVarId) (counters : IO.Ref (Std.HashMap String Nat)) : TacticM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  let some d := evState? ty | return g
  let some fs ← g.withContext (stateFields? d) | return g
  let mut g := g
  for i in [0:16] do
    let e := zetaHead fs[i]!
    let e := if e.isAppOfArity ``UInt64.ofBitVec 1 then e.appArg! else e
    if let .fvar v := e then
      let some decl := (← g.getDecl).lctx.find? v | continue
      if decl.isLet && decl.userName.hasMacroScopes then
        g ← g.rename v (← freshName counters regNames[i]!)
  return g

/-- The free variables of `e` not in `lctx`. -/
meta def hasLocalFVar (lctx : LocalContext) (e : Expr) : Bool :=
  (e.find? fun x => x.isFVar && !lctx.contains x.fvarId!).isSome

/-- `e` with the `let` variables that are not in `lctx` replaced by their values. -/
meta def expandLocal (lctx : LocalContext) (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun x => do
    if let .fvar fv := x then
      unless lctx.contains fv do
        if let some v := (← fv.getDecl).value? then return .visit v
    return .continue)

/-- How a joined field is defined. -/
meta inductive JoinDef where
  /-- `x = if c then a else b`. -/
  | both (a b : Expr)
  /-- `c → x = a`. -/
  | left (a : Expr)
  /-- `¬c → x = b`. -/
  | right (b : Expr)
  /-- `x = if h : c then a h else b h`, for sides whose values depend on their branch
  hypothesis, such as a byte `bs[i]'h` whose index is inside the bytes on that side. -/
  | dite (a b : Expr)
  /-- No definition (both sides depend on values left undefined inside them). -/
  | none

/-- Join the two sides `gA` (with `hbA : c`) and `gB` (with `hbB : ¬c`) of a branch taken in the
local context `lctx`, both at the same address: a goal in `lctx`, at the joined state, proves
both. Returns `none` if the states cannot be joined. -/
meta def join (gA gB : MVarId) (hbA hbB : Name) (c inst : Expr) (lctx : LocalContext)
    (insts : LocalInstances) (counters : IO.Ref (Std.HashMap String Nat)) :
    TacticM (Option MVarId) := do
  let tyA ← instantiateMVars (← gA.getType)
  let tyB ← instantiateMVars (← gB.getType)
  let (some dA, some dB) := (evState? tyA, evState? tyB) | return none
  unless tyA.getArg! 1 == tyB.getArg! 1 && tyA.getArg! 2 == tyB.getArg! 2 &&
    (tyA.getArg! 3).getArg! 2 == (tyB.getArg! 3).getArg! 2 do return none
  if hasLocalFVar lctx (tyA.getArg! 2) || hasLocalFVar lctx ((tyA.getArg! 3).getArg! 2) then
    return none
  let some fA ← gA.withContext (stateFields? dA) | return none
  let some fB ← gB.withContext (stateFields? dB) | return none
  -- A side's value as a function of its branch hypothesis, if that is all it depends on.
  let hbFvA ← gA.withContext do return (← getLCtx).findFromUserName? hbA |>.map (·.fvarId)
  let hbFvB ← gB.withContext do return (← getLCtx).findFromUserName? hbB |>.map (·.fvarId)
  let branchFun (e : Expr) (hb : Option FVarId) (hty : Expr) : Option Expr := do
    let body := match hb with
      | some fv => e.abstract #[.fvar fv]
      | none => e
    if hasLocalFVar lctx body then none
    some (.lam `h hty body .default)
  -- For each field: the value to keep, or a new variable (its type, whether it is a register's
  -- bits, its definition, and the two sides' values).
  let mut fields : Array (Option (Expr × Bool × JoinDef × Expr × Expr)) := #[]
  for i in [0:25] do
    let a := zetaHead (← instantiateMVars fA[i]!)
    let b := zetaHead (← instantiateMVars fB[i]!)
    if a == b && !hasLocalFVar lctx a then
      fields := fields.push none
      continue
    -- A register's bits, unwrapped.
    let (a, b, bits) := if i < 16 && a.isAppOfArity ``UInt64.ofBitVec 1 &&
        b.isAppOfArity ``UInt64.ofBitVec 1 then (a.appArg!, b.appArg!, true) else (a, b, false)
    let ty ← gA.withContext (inferType a)
    let a' ← gA.withContext (expandLocal lctx a)
    let b' ← gB.withContext (expandLocal lctx b)
    -- A value with a goal left open in it (a load's bounds goal) is not joined.
    if a'.hasExprMVar || b'.hasExprMVar then return none
    let def_ := match hasLocalFVar lctx a', hasLocalFVar lctx b' with
      | false, false => JoinDef.both a' b'
      | lA, lB =>
        match branchFun a' hbFvA c, branchFun b' hbFvB (mkNot c) with
        | some fa, some fb => .dite fa fb
        | _, _ => match lA, lB with
          | false, _ => .left a'
          | _, false => .right b'
          | _, _ => .none
    fields := fields.push (some (ty, bits, def_, a, b))
  -- The joined goal: `∀ x₁ h₁ x₂ h₂ …, Eventually T post ⟨joined, pc⟩`.
  let names ← (List.range 25).toArray.mapM fun i => do
    if fields[i]!.isSome then some <$> freshName counters (fieldName i) else pure none
  let mkHypTy (x : Expr) (def_ : JoinDef) : MetaM (Option Expr) := do
    match def_ with
    | .both a b => some <$> mkEq x (mkApp5 (mkConst ``ite [← getLevel (← inferType a)])
        (← inferType a) c inst a b)
    | .left a => some <$> mkArrow c (← mkEq x a)
    | .right b => some <$> mkArrow (mkNot c) (← mkEq x b)
    | .dite a b => some <$> mkEq x (mkApp5 (mkConst ``dite [← getLevel (← inferType x)])
        (← inferType x) c inst a b)
    | .none => pure none
  let tyM ← withLCtx lctx insts do
    let rec go (i : Nat) (vals : Array Expr) (bs : Array Expr) : MetaM Expr := do
      if _h : i < 25 then
        match fields[i]! with
        | none => go (i + 1) (vals.push fA[i]!) bs
        | some (ty, bits, def_, _, _) =>
          withLocalDeclD names[i]!.get! ty fun x => do
            let v := if bits then mkApp (mkConst ``UInt64.ofBitVec) x else x
            match ← mkHypTy x def_ with
            | some hty =>
              withLocalDeclD (names[i]!.get!.appendBefore "h") hty fun h =>
                go (i + 1) (vals.push v) (bs.push x |>.push h)
            | none => go (i + 1) (vals.push v) (bs.push x)
      else
        let st := tyA.getArg! 3
        let st' := mkAppN st.getAppFn #[st.getArg! 0, mkState vals, st.getArg! 2]
        mkForallFVars bs (mkAppN tyA.getAppFn #[tyA.getArg! 0, tyA.getArg! 1, tyA.getArg! 2, st'])
    go 0 #[] #[]
  -- The values from the unchanged fields must be those of `lctx`.
  if hasLocalFVar lctx tyM then return none
  let m ← mkFreshExprMVarAt lctx insts tyM .syntheticOpaque
  -- Each side proves its goal from the joined one.
  let close (g : MVarId) (hb : Name) (left : Bool) : MetaM Bool := g.withContext do
    let some hbD := (← getLCtx).findFromUserName? hb | return false
    let hbE := hbD.toExpr
    let mut args := #[]
    for f in fields do
      let some (ty, _, def_, a, b) := f | continue
      let v := if left then a else b
      args := args.push v
      match def_ with
      | .both a' b' =>
        let pf ← if left then mkAppOptM ``ite_eq_left #[c, inst, hbE, ty, a', b']
          else mkAppOptM ``ite_eq_right #[c, inst, hbE, ty, a', b']
        args := args.push (← mkEqSymm pf)
      | .dite a' b' =>
        let pf ← if left then mkAppOptM ``dite_eq_left #[c, inst, hbE, ty, a', b']
          else mkAppOptM ``dite_eq_right #[c, inst, hbE, ty, a', b']
        args := args.push (← mkEqSymm pf)
      | .left a' =>
        let eq ← mkEq v a'
        args := args.push (← withLocalDeclD `h c fun h => do
          mkLambdaFVars #[h] (← if left then mkExpectedTypeHint (← mkEqRefl v) eq
            else mkAppOptM ``absurd #[c, eq, h, hbE]))
      | .right b' =>
        let eq ← mkEq v b'
        args := args.push (← withLocalDeclD `h (mkNot c) fun h => do
          mkLambdaFVars #[h] (← if left then mkAppOptM ``absurd #[c, eq, hbE, h]
            else mkExpectedTypeHint (← mkEqRefl v) eq))
      | .none => pure ()
    let val := mkAppN m args
    unless ← isDefEq (← inferType val) (← g.getType) do return false
    g.assign val
    return true
  let s ← saveState
  unless (← close gA hbA true) && (← close gB hbB false) do
    s.restore
    return none
  -- Introduce the new values under their names.
  let ns := (List.range 25).foldl (init := #[]) fun acc i =>
    match fields[i]!, names[i]! with
    | some (_, _, def_, _, _), some n =>
      match def_ with
      | .none => acc.push n
      | _ => acc.push n |>.push (n.appendBefore "h")
    | _, _ => acc
  let (_, g) ← m.mvarId!.introN ns.size ns.toList
  return some g

/-! ### Block goals (`AsmExtern.Block`)

`asm_exec` proves a goal `Block p start exits P Q` by running the region from `start` until each
path reaches an exit, where it leaves `Q e s s'` for the state `s'` there. Given block specs
(`asm_exec using h₁, h₂`), it applies each where a path reaches its start (`Block.apply_at`),
with its precondition a goal, and continues from each of its exits in a state that its
postcondition describes. -/

/-- A block spec given to `asm_exec using`: its proof, its start index, and its exits with their
indices (`none` for `Exit.ret`). -/
meta structure BlockSpec where
  proof : Expr
  start : Nat
  exits : Array (Expr × Option Nat)
  /-- A spec of a checked block (`BlockC rd wr`). -/
  checked : Bool := false

/-- The index of a `Loc` or `Exit` literal: a label's index in `info`, or the index given.
`none` for `Exit.ret`. -/
meta def locIndex? (info : ProgInfo) (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfD e
  if e.isAppOfArity ``AsmExtern.Loc.label 1 || e.isAppOfArity ``AsmExtern.Exit.label 1 then
    let some l ← strLit? (e.getArg! 0)
      | throwError "asm_exec: the label of a block must be a string literal:{indentExpr e}"
    let some k := info.labels[l]?
      | throwError "asm_exec: the program has no label `{l}`"
    return some k
  if e.isAppOfArity ``AsmExtern.Loc.idx 1 || e.isAppOfArity ``AsmExtern.Exit.idx 1 then
    let some k ← evalNat (← instantiateMVars (e.getArg! 0)) |>.run
      | throwError "asm_exec: the index of a block must be a numeral:{indentExpr e}"
    return some k
  if e.isConstOf ``AsmExtern.Exit.ret then return none
  throwError "asm_exec: expected a label, an index or `Exit.ret`:{indentExpr e}"

/-- The exits of a block, from the list literal `exits`. -/
meta def exitIndices (info : ProgInfo) (exits : Expr) : MetaM (Array (Expr × Option Nat)) := do
  let es ← listElems exits
  es.mapM fun e => return (e, ← locIndex? info e)

/-- The indices of the `ret`s of the program. -/
meta def ProgInfo.rets (info : ProgInfo) : List Nat :=
  (List.range info.ctl.size).filter fun i => match info.ctl[i]? with
    | some .ret => true
    | _ => false

/-- The stopping points of a block with `exits`: their indices, and the `ret`s if `Exit.ret` is
one of them. -/
meta def exitStops (info : ProgInfo) (exits : Array (Expr × Option Nat)) : List Nat :=
  let idx := exits.toList.filterMap (·.2)
  if exits.any (·.2.isNone) then idx ++ info.rets else idx


/-- A checked run (`BlockC rd wr`): the write span, and the proofs of the span conditions of the
stores of the instruction being run, for the frame outside the write span (`h_out`). -/
meta structure CheckedCtx where
  wr : Expr
  writes : IO.Ref (Array Expr)

/-- What `run` needs along the way. -/
meta structure RunCtx where
  info : ProgInfo
  branches : IO.Ref Nat
  bounds : IO.Ref (Array MVarId)
  objs : Array Name
  counters : IO.Ref (Std.HashMap String Nat)
  /-- Whether to join the sides of a branch (not with stack accesses, whose layout differs). -/
  joins : Bool
  /-- The block specs to apply where a path reaches their start (`asm_exec using`). -/
  specs : Array BlockSpec := #[]
  /-- Whether a spec applies at the start of the run itself (not when proving a block). -/
  specsAtFirst : Bool := true
  /-- A checked run, of a `BlockC` goal. -/
  checked : Option CheckedCtx := none

/-- Zeta-reduce the `let`s in the state of the goal `Eventually _ _ ⟨d, pc⟩`. -/
meta def zetaState (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Eventually 4 do return g
  let st := ty.getArg! 3
  unless st.isAppOfArity ``Kraken.MachineState.mk 3 do return g
  let field (c : Expr) (i : Nat) : MetaM (Option Expr) := do
    let some ctor ← isConstructorApp? c | return none
    unless c.getAppNumArgs == ctor.numParams + ctor.numFields do return none
    return c.getArg! (ctor.numParams + i)
  let d ← Meta.transform (st.getArg! 1)
    (pre := fun e => match e with
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | _ => return .continue)
    (post := fun e => do
      if let .proj _ i c := e then
        if let some f ← field c i then return .visit f
      if let .const n _ := e.getAppFn then
        if let some info ← getProjectionFnInfo? n then
          if e.getAppNumArgs == info.numParams + 1 then
            if let some f ← field e.appArg! info.i then return .visit f
      return .done e)
  let st' := mkAppN st.getAppFn #[st.getArg! 0, d, st.getArg! 2]
  g.replaceTargetDefEq (mkAppN ty.getAppFn #[ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, st'])

/-- `e`, with definitions unfolded at its head (up to a few) until it is `Writes _ _ _ _` or a
conjunction whose first conjunct is (with `conj`, any conjunction); `e` if it never is. -/
meta def unfoldToWrites (e : Expr) (conj : Bool := false) : MetaM Expr := do
  let isW (e : Expr) := e.isAppOf ``AsmExtern.Writes || (conj && e.isAppOfArity ``And 2) ||
    (e.isAppOfArity ``And 2 && (e.getArg! 0).isAppOf ``AsmExtern.Writes)
  let mut e' := e.headBeta
  for _ in [0:8] do
    if isW e' then return e'
    if e'.isAppOfArity ``And 2 then
      let some a ← unfoldDefinition? (e'.getArg! 0).headBeta | return e
      e' := mkApp2 (mkConst ``And) a.headBeta (e'.getArg! 1)
    else
      let some a ← unfoldDefinition? e' | return e
      e' := a.headBeta
  return if isW e' then e' else e

/-- Split the hypothesis `h` at its conjunctions, and substitute each conjunct `x = e` (or
`e = x`) for a variable `x` named in `vars`. The other conjuncts stay, as `h_blk₁`, `h_blk₂`, …. -/
meta partial def splitSubst (g : MVarId) (h : Name) (vars : Array Name)
    (counters : IO.Ref (Std.HashMap String Nat)) : TacticM MVarId := g.withContext do
  let some d := (← getLCtx).findFromUserName? h | return g
  let ty ← whnfR (← instantiateMVars d.type)
  if ty.isAppOfArity ``And 2 then
    let (n₁, n₂) := (← freshName counters "_c", ← freshName counters "_c")
    let #[sg] ← g.cases d.fvarId #[{ varNames := [n₁, n₂] }] | return g
    let g ← splitSubst sg.mvarId n₁ vars counters
    return ← splitSubst g n₂ vars counters
  if ty.isConstOf ``True then return ← g.clear d.fvarId
  if let some (_, a, b) := ty.eq? then
    let isVar (e : Expr) : MetaM Bool := do
      let .fvar x := e | return false
      return vars.contains (← x.getUserName)
    if ((← isVar a) && !b.containsFVar a.fvarId!) || ((← isVar b) && !a.containsFVar b.fvarId!) then
      try return ← subst g d.fvarId catch _ => pure ()
  g.rename d.fvarId (← freshName counters "h_blk")

/-- Close the goal `g`, `(Eq (bs.At a) ⋆ h.choose) m`, by `h.choose_spec`: the rest of a fact
`h : ∃ R, m =⋆ Eq (bs.At a) ⋆ R` about an object (`ByteArray.At.data_sep`) that a block spec's
precondition was given. -/
meta def closeChoose (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some e := ty.find? fun e =>
      e.isAppOfArity ``Exists.choose 3 || e.isAppOfArity ``Classical.choose 3
    | return false
  let lem := if e.isAppOf ``Exists.choose then ``Exists.choose_spec else ``Classical.choose_spec
  let s ← saveState
  try
    let pf ← mkAppM lem #[e.appArg!]
    if ← isDefEq (← inferType pf) ty then g.assign pf; return true
    s.restore; return false
  catch _ => s.restore; return false

/-- At the start of the block spec `sp`: apply it (`Block.apply_at`), with its precondition a goal
(left in `c.bounds`, tagged `pre`, unless it closes quickly), and return a goal at each of its
exits, in a state that its postcondition describes (with `Writes`, the state it gives). -/
meta def applySpec (c : RunCtx) (g : MVarId) (sp : BlockSpec) : TacticM (List MVarId) := do
  setGoals [g]
  let h ← g.withContext <| Term.exprToSyntax sp.proof
  let kS := Syntax.mkNumLit (toString sp.start)
  -- The index facts (`start.index p = k`, `labelIdx p l = k`, `Block.rets p = rs`) are by
  -- `decide +kernel` here and below: `decide` evaluates them in the elaborator, past the default
  -- `maxRecDepth` on a program of a few hundred directives.
  withMsg m!"could not apply the block spec{indentExpr sp.proof}\nat directive {sp.start}" do
    if sp.checked then
      evalTactic (← `(tactic| refine AsmExtern.BlockC.apply_at (k := $kS) $h (by decide +kernel) ?_ ?_))
    else
      evalTactic (← `(tactic| refine AsmExtern.Block.apply_at (k := $kS) $h (by decide +kernel) ?_ ?_))
  let [pre, cont] ← getGoals | throwError "asm_exec: internal error: applying a block spec"
  let pre ← pre.withContext do pre.replaceTargetDefEq (← instantiateMVars (← pre.getType)).headBeta
  -- The precondition conjunct by conjunct, over the fields of the state; those left are goals
  -- tagged `pre`.
  setGoals [pre]
  evalTactic (← `(tactic| dsimp (config := { failIfUnchanged := false }) only))
  evalTactic (← `(tactic| and_intros))
  for pg in ← getGoals do
    -- A hypothesis of the same type up to instances (the facts about an object): with reducible
    -- transparency first, where a failed match against the other hypotheses is quick.
    if ← closesWithin pg (← `(tactic| first | with_reducible assumption | assumption | trivial))
    then continue
    -- The rest `h.choose` of a fact `h : ∃ R, m =⋆ Eq (bs.At a) ⋆ R` about an object
    -- (`ByteArray.At.data_sep`): `h.choose_spec`.
    if ← closeChoose pg then continue
    -- As at the end of a path: the bytes read from objects, and the branch conditions as facts.
    setGoals [pg]
    objNorm
    if (← getGoals).isEmpty then continue
    normBranchHyps
    if (← getGoals).isEmpty then continue
    factBranchHyps
    if (← getGoals).isEmpty then continue
    let pg ← getMainGoal
    if ← closesWithin pg (← `(tactic|
        first | assumption | lia | asm_lia | (asm_close; done) | (simp_all; done))) then
      continue
    -- A number that the path computed from values read from objects (`m_size - 1`): with the
    -- named values inlined, and the reads in terms of the objects.
    let st ← saveState
    setGoals [pg]
    evalTactic (← `(tactic| asm_exec_norm))
    if (← getGoals).isEmpty then continue
    objNorm
    if (← getGoals).isEmpty then continue
    if ← closesWithin (← getMainGoal) (← `(tactic| first | lia | asm_lia)) then continue
    st.restore
    pg.setTag `pre
    c.bounds.modify (·.push pg)
  -- One goal for each exit.
  let mut rest := cont
  let mut heads : Array MVarId := #[]
  for _ in sp.exits do
    setGoals [rest]
    evalTactic (← `(tactic| refine AsmExtern.Block.cont_cons ?_ ?_))
    let [hd, tl] ← getGoals | throwError "asm_exec: internal error: the exits of a block spec"
    heads := heads.push hd
    rest := tl
  setGoals [rest]
  evalTactic (← `(tactic| exact AsmExtern.Block.cont_nil))
  let gs := heads.toList
  let mut out := #[]
  for (gi, (ex, idx?)) in gs.zip sp.exits.toList do
    setGoals [gi]
    let sN ← freshName c.counters "s"
    let hqN ← freshName c.counters "h_blk"
    let (sI, hqI) := (mkIdent sN, mkIdent hqN)
    evalTactic (← `(tactic| intro _pc $sI:ident _hpc $hqI:ident))
    match idx? with
    | some k =>
      let kS := Syntax.mkNumLit (toString k)
      -- By the kind of exit: elaborating the lemma of the other kind would unify the two
      -- addresses, which unfolds the layout.
      if ex.isAppOf ``AsmExtern.Exit.label then
        evalTactic (← `(tactic|
          (have _e := AsmExtern.Exit.at_label (k := $kS) _hpc (by decide +kernel); subst _e)))
      else
        evalTactic (← `(tactic| (have _e := AsmExtern.Exit.at_idx _hpc; subst _e)))
    | none =>
      let rs ← mkListLit (mkConst ``Nat) (c.info.rets.map mkNatLit)
      let rsS ← Term.exprToSyntax rs
      evalTactic (← `(tactic|
        (obtain ⟨_k, _hk, _e⟩ := _hpc
         subst _e
         have _hm := AsmExtern.Block.mem_rets (rs := $rsS) (by decide +kernel) _hk
         simp only [List.mem_cons, List.not_mem_nil, or_false] at _hm
         clear _hk)))
      let mut done := #[]
      for _ in [1:c.info.rets.length] do
        evalTactic (← `(tactic| rcases _hm with _e | _hm))
        let gs ← getGoals
        for g in gs.dropLast do
          setGoals [g]
          evalTactic (← `(tactic| subst _e))
          done := done ++ (← getGoals)
        setGoals [gs.getLast!]
      evalTactic (← `(tactic| subst _hm))
      setGoals (done.toList ++ (← getGoals))
    for g' in ← getGoals do
      setGoals [g']
      -- The postcondition, and the state that `Writes` gives.
      let g' ← g'.withContext do
        let some d := (← getLCtx).findFromUserName? hqN | return g'
        g'.replaceLocalDeclDefEq d.fvarId (← unfoldToWrites (← instantiateMVars d.type))
      setGoals [g']
      let ty ← g'.withContext do
        return (← instantiateMVars ((← getLCtx).findFromUserName? hqN).get!.type)
      if ty.isAppOf ``AsmExtern.Writes then
        evalTactic (← `(tactic| rw [AsmExtern.Writes.eq $hqI:ident]; clear $hqI:ident))
      else if ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOf ``AsmExtern.Writes then
        evalTactic (← `(tactic|
          (obtain ⟨_hw, $hqI:ident⟩ := $hqI:ident
           rw [AsmExtern.Writes.eq _hw]; clear _hw)))
      else
        -- Any other postcondition: the state as its fields, with the equations that the
        -- postcondition gives for them substituted.
        let names ← (regNames ++ #["zmms", "status", "df", "dmem"]).mapM (freshName c.counters ·)
        let g ← getMainGoal
        let g ← g.withContext do
          let some d := (← getLCtx).findFromUserName? sN | return g
          let rN ← freshName c.counters "_regs"
          let #[sg] ← g.cases d.fvarId #[{ varNames := [rN] ++ (names.extract 16 20).toList }]
            | return g
          sg.mvarId.withContext do
            let some r := (← getLCtx).findFromUserName? rN | return sg.mvarId
            let #[sg'] ← sg.mvarId.cases r.fvarId #[{ varNames := (names.extract 0 16).toList }]
              | return sg.mvarId
            return sg'.mvarId
        setGoals [g]
        evalTactic (← `(tactic|
          simp (config := { failIfUnchanged := false, decide := true }) only [AsmExtern.Keeps,
            Kraken.X64.SysV.SavedRegs, AsmExtern.Exit.label.injEq, AsmExtern.Exit.idx.injEq,
            reduceCtorEq, true_implies, false_implies, and_true, true_and, forall_const,
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, true_or,
            or_true] at $hqI:ident))
        let g ← getMainGoal
        replaceMainGoal [← splitSubst g hqN names c.counters]
      out := out.push (← zetaState (← getMainGoal))
  return out.toList


/-! ### Checked runs

In a checked run (a goal `BlockC rd wr p start exits P Q`), each instruction is run in two parts
(`stepC_at`): its data requests (`Accesses`), which `simp` reduces to one span condition
`SpanAt A addr n` per request, and the step itself, which `kstep` runs as in an unchecked run.

A span condition is stated as arithmetic. For a conjunct `Region b len` of the span whose base `b`,
or an expression equal to `b` by a hypothesis (`s.regs.rdi.toBitVec = r`), is a summand of the
address, it becomes `(addr - b).toNat + n ≤ len` (`region_span`), with the offset as for a load from
an object, and `lia` and `asm_lia` are tried on it (`boundGoal`). A condition they do not close is
left, tagged `span`.

A store to the bytes `bs` of a separating fact of the precondition, `(… ⋆ Eq (bs.At base) ⋆ …) m`
with `base` a summand of the address, replaces those bytes in the fact (`obj_store`), which keeps
its name, and the memory after the store becomes a fresh variable `mₖ`. `h_out : Outside wr s.dmem
mₖ` says that memory outside the write span is that of the block's start (`outside_storeInt`). A
later load at the offset and width of a store reads the stored value (`slice_store`). -/

/-- The conjuncts `Region b len x` of the disjunctions of `body`, each with the path to it (`false`
for the left side of an `Or`). -/
meta partial def regionAtoms (x body : Expr) (path : List Bool := []) :
    Array (List Bool × Expr × Expr) :=
  if body.isAppOfArity ``Or 2 then
    regionAtoms x (body.getArg! 0) (path ++ [false]) ++
      regionAtoms x (body.getArg! 1) (path ++ [true])
  else if body.isAppOfArity ``AsmExtern.Region 3 && body.appArg! == x &&
      !(body.getArg! 0).containsFVar x.fvarId! && !(body.getArg! 1).containsFVar x.fvarId! then
    #[(path, body.getArg! 0, body.getArg! 1)]
  else #[]

/-- `body` with its disjunctions and their sides in weak head normal form at reducible
transparency (a span given by an `abbrev`). -/
meta partial def spanBody (body : Expr) : MetaM Expr := do
  let body ← whnfR body
  if body.isAppOfArity ``Or 2 then
    return mkApp2 (mkConst ``Or) (← spanBody (body.getArg! 0)) (← spanBody (body.getArg! 1))
  return body

/-- From `h` a proof of the conjunct at `path` of the disjunctions of `body`, a proof of `body`. -/
meta partial def orInject (body : Expr) (path : List Bool) (h : Expr) : Expr :=
  match path with
  | [] => h
  | false :: rest => mkApp3 (mkConst ``Or.inl) (body.getArg! 0) (body.getArg! 1)
      (orInject (body.getArg! 0) rest h)
  | true :: rest => mkApp3 (mkConst ``Or.inr) (body.getArg! 0) (body.getArg! 1)
      (orInject (body.getArg! 1) rest h)

/-- The expressions equal to `b` by a hypothesis, with a proof of `e = b` (`none` for `b`). -/
meta def baseAliases (b : Expr) : MetaM (Array (Expr × Option Expr)) := do
  let mut out := #[(b, none)]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    if r == b && l != b then out := out.push (l, some d.toExpr)
    else if l == b && r != b then out := out.push (r, some (← mkEqSymm d.toExpr))
  return out

/-- The span condition `g : SpanAt A addr n` of a request, as arithmetic (see above). Returns
the goal with the address normalized, and the goals left. -/
meta def spanGoal (g : MVarId) : TacticM (MVarId × List MVarId) := do
  setGoals [g]
  -- The registers of the address, as `kstep` gives them in the goal of the step.
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, Width.bits,
     BitVec.ofInt_add, Int.add_zero, Reg64s.get64, BitVec.take, BitVec.extractLsb'_eq_self]))
  normAddr
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``AsmExtern.SpanAt 3 do
    throwError "asm_exec: internal error: a span condition{indentExpr ty}"
  let (A, addr, n) := (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2)
  -- The conjuncts `Region b len` of the span, and for each the expressions equal to its base
  -- that are summands of the address.
  let cands ← g.withContext do
    let A ← etaExpand A
    lambdaTelescope A fun xs body => do
      let #[x] := xs | return #[]
      let body ← spanBody body
      let (as, c) ← linTerms addr
      let mut out := #[]
      for (path, b, len) in regionAtoms x body do
        for (e, he) in ← baseAliases b do
          if let some (rest, _, cb) ← offsetFrom? as c e then
            out := out.push (path, b, len, e, he, rest, c - cb)
      return out
  let mut first? : Option (Tactic.SavedState × List MVarId) := none
  for (path, b, len, e, he, rest, c) in cands do
    let s ← saveState
    let r ← try
        let arith ← g.withContext do
          let o ← mkOffset rest c
          let ho ← offsetEq addr e o
          -- `addr - b = o`, through `he : e = b`.
          let hb ← match he with
            | none => pure ho
            | some he => do
              let motive ← withLocalDeclD `z (← inferType b) fun z => do
                mkLambdaFVars #[z] (← mkEq (← mkSub addr z) o)
              mkEqNDRec motive ho he
          let arith ← mkFreshExprSyntheticOpaqueMVar
            (← mkLe (← mkAdd (← mkAppM ``BitVec.toNat #[o]) n) len) `span
          let h' ← do
            let motive ← withLocalDeclD `z (← inferType o) fun z => do
              mkLambdaFVars #[z] (← mkLe (← mkAdd (← mkAppM ``BitVec.toNat #[z]) n) len)
            mkEqNDRec motive arith (← mkEqSymm hb)
          let A' ← etaExpand A
          let hAB ← lambdaTelescope A' fun xs body => do
            let #[x] := xs | throwError "asm_exec: internal error: a span"
            let body ← spanBody body
            withLocalDeclD `h (mkApp3 (mkConst ``AsmExtern.Region) b len x) fun h => do
              mkLambdaFVars #[x, h] (orInject body path h)
          let pf ← mkAppM ``AsmExtern.span_of #[hAB, ← mkAppM ``AsmExtern.region_span #[h']]
          unless ← isDefEq (← inferType pf) ty do
            throwError "asm_exec: internal error: a span proof"
          g.assign pf
          pure arith.mvarId!
        let left ← boundGoal arith (objs := true)
        for l in left do l.setTag `span
        pure (some left)
      catch _ => pure none
    match r with
    | some [] => return (g, [])
    | some left =>
      if first?.isNone then first? := some (← saveState, left)
      s.restore
    | none => s.restore
  if let some (st, left) := first? then
    st.restore
    return (g, left)
  g.setTag `span
  return (g, [g])

/-- The data requests of the instruction of goal `g` (`Accesses rd wr (Profile.tree i s q)`): its
span conditions (`spanGoal`). Returns the goals left and, for each write, the proof of its span
condition. -/
meta def accessGoals (cc : CheckedCtx) (g : MVarId) :
    TacticM (List MVarId × Array Expr) := do
  setGoals [g]
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AsmExtern.Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
     RelRegOrMem.interp, Reg.interp, ShiftCountExpr.interp, ShiftCountExpr.interpMasked,
     MachineData.set, AsmExtern.accesses_exec, AsmExtern.accesses_done,
     AsmExtern.accesses_undefined, AsmExtern.accesses_load, AsmExtern.accesses_store,
     AsmExtern.accesses_ite, Width.bytes, Reg64s.get64, BitVec.take, BitVec.extractLsb'_eq_self,
     implies_true, forall_const, and_true, true_and, and_self]))
  if (← getGoals).isEmpty then return ([], #[])
  evalTactic (← `(tactic| and_intros))
  let mut left := []
  let mut writes := #[]
  for sg in ← getGoals do
    let ty ← sg.withContext do instantiateMVars (← sg.getType)
    unless ty.isAppOfArity ``AsmExtern.SpanAt 3 do
      sg.withContext <| throwError "asm_exec: could not reduce the data requests of an instruction to span \
        conditions. In a checked block asm_exec checks the integer loads and stores, and the \
        instructions without a memory operand. The goal:{indentExpr ty}"
    let isW ← sg.withContext do withReducible (isDefEq (ty.getArg! 0) cc.wr)
    let (sg', l) ← spanGoal sg
    left := left ++ l
    if isW then writes := writes.push (.mvar sg')
  return (left, writes)

/-- In a checked run, the step at instruction `k` (the goal `g`): its requests (`accessGoals`,
whose goals left go to `c.bounds`), and the goal of the step itself, for `kstep`. -/
meta def checkedStep (c : RunCtx) (cc : CheckedCtx) (g : MVarId) (k : Nat) : TacticM MVarId := do
  setGoals [g]
  evalTactic (← `(tactic| refine AsmExtern.stepC_at (k := $(Syntax.mkNumLit (toString k))) rfl ?_ ?_))
  let [acc, all] ← getGoals | throwError "asm_exec: internal error: a checked step"
  let (left, ws) ← accessGoals cc acc
  c.bounds.modify (· ++ left.toArray)
  cc.writes.set ws
  return all

/-- At a store in a checked run, where `kstep` stops at the premises of its store lemma (`gs`):
frame it with the separating fact that holds its address (`pickObj`, `objLoad`), replace the
bytes in that fact (`obj_store`, keeping its name and the order of its conjuncts), extend `h_out`
(`outside_storeInt`), and make the memory after the store a fresh variable. Returns the goal to
continue from and the bounds goals left, or `none` if `gs` is not at a store. -/
meta def heapStore (c : RunCtx) (cc : CheckedCtx) (gs : List MVarId) :
    TacticM (Option (MVarId × List MVarId)) := do
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let mut sep? := none
  let mut len? := none
  let mut main? := none
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if ty.getAppFn.isConstOf ``Std.ExtHashMap.sep && ty.hasExprMVar then sep? := some g
    else if let some (_, l, _) := ty.eq? then
      if l.isAppOf ``List.length && l.hasExprMVar then len? := some g
    else if ty.isAppOfArity ``Kraken.Effects.All 3 then main? := some g
  let (some sep, some len, some main) := (sep?, len?, main?) | return none
  let mainTy ← instantiateMVars (← main.getType)
  unless (mainTy.find? (·.isAppOfArity ``Mem.storeInt 5)).isSome do return none
  setGoals [sep]
  normAddr
  let sep ← getMainGoal
  let sty ← instantiateMVars (← sep.getType)
  let some addr := eqAtAddr? (sepLeft sty)
    | throwError "asm_exec: internal error: the address of a store"
  let n ← len.withContext do
    let some (_, _, r) := (← instantiateMVars (← len.getType)).eq? | return none
    let r ← whnfD r
    return r.nat? <|> r.rawNatLit?
  let some f ← sep.withContext (pickObj c.objs addr sty.appArg! n)
    | throwError "asm_exec: a store of {n.getD 0} bytes at{indentExpr addr}\nto memory that no \
        separating fact of the precondition holds. In a checked block asm_exec runs a store to \
        the bytes `bs` of a fact `(… ⋆ Eq (bs.At base) ⋆ …) s.dmem` of the precondition whose \
        `base` is part of the address"
  let some (nm, pred, atom) := f.src
    | throwError "asm_exec: a store at{indentExpr addr}\nto an object of the precondition \
        (`X.At p x m`), which says what memory holds but not that the routine may write it. In a \
        checked block asm_exec runs a store to the bytes of a separating fact \
        `(… ⋆ Eq (bs.At base) ⋆ …) s.dmem`"
  let (main, bounds, xs) ← objLoad sep len main f addr
  let mainTy ← instantiateMVars (← main.getType)
  let some e := mainTy.find? (·.isAppOfArity ``Mem.storeInt 5)
    | throwError "asm_exec: internal error: a store"
  let mName ← freshName c.counters "m"
  let g ← main.withContext do
    let hnew := mkAppN (mkConst ``AsmExtern.Exec.obj_store) (xs ++ #[e.getArg! 4])
    let hty ← instantiateMVars (← inferType hnew)
    unless ← isDefEq (sepMem hty) e do
      throwError "asm_exec: internal error: the memory after a store{indentExpr (sepMem hty)}"
    -- The conjuncts of the fact in their order, with the new bytes in place of the old.
    let newPred := hty.appFn!
    let target := pred.replace fun x => if x == atom then some (sepLeft hty) else none
    let hnew ← if newPred == target then pure hnew else do
      let heq ← mkFreshExprMVar (← mkEq newPred target)
      Lean.Meta.AC.rewriteUnnormalizedRefl heq.mvarId!
      mkEqMP (← mkCongrFun (← instantiateMVars heq) (sepMem hty)) hnew
    let hnew ← mkExpectedTypeHint hnew (mkApp target e)
    let mut g ← main.assert nm (mkApp target e) hnew
    -- The frame outside the write span.
    let hout? := (← getLCtx).findFromUserName? `h_out
    if let some hout := hout? then
      let ws ← cc.writes.get
      let want ← mkAppM ``AsmExtern.SpanAt #[cc.wr, e.getArg! 2, e.getArg! 3]
      let mut pf? := none
      for pf in ws do
        if ← isDefEq (← inferType pf) want then pf? := some pf; break
      let some pf := pf?
        | throwError "asm_exec: internal error: no span condition for the store at\
            {indentExpr (e.getArg! 2)}"
      let (m, a, n, v) := (e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4)
      let step := mkAppN (mkConst ``AsmExtern.outside_storeInt) #[cc.wr, m, a, n, pf, v]
      let houtTy ← instantiateMVars hout.type
      unless houtTy.isAppOfArity ``AsmExtern.Outside 3 do
        throwError "asm_exec: internal error: `h_out`{indentExpr houtTy}"
      let hout' := mkAppN (mkConst ``AsmExtern.Outside.trans)
        #[cc.wr, houtTy.getArg! 1, m, e, hout.toExpr, step]
      let ty' ← mkAppM ``AsmExtern.Outside #[cc.wr, houtTy.getArg! 1, e]
      g ← g.assert `h_out ty' hout'
    let (_, g₁) ← g.generalize #[{ expr := e, xName? := mName }]
    let (_, g₂) ← g₁.intro1P
    if hout?.isSome then
      let (_, g₃) ← g₂.intro1P
      pure g₃
    else pure g₂
  -- The offset and width of the store in the new fact as numbers.
  setGoals [g]
  let h := mkIdent nm
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Width.bytes,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd] at $h:ident))
  return some (← getMainGoal, bounds)

/-- The end of a path: it left the routine (or stopped, for `frame` to report), or reached one
of the stopping points, at directive `k`. -/
meta inductive PathEnd where
  | done (g : MVarId) (stk : Option StackState)
  | stop (k : Nat) (g : MVarId) (stk : Option StackState)
  deriving Inhabited

/-- Run the path from `g` until it leaves the routine or reaches a directive in `stops`
(`first`: `g` itself is the start, and is not a stopping point). `cur` is the instruction being
run, `visited` the instructions on the path, to detect loops. -/
meta partial def run (c : RunCtx) (g : MVarId) (stk : Option StackState) (stops : List Nat)
    (first : Bool) (cur : Nat) (visited : Std.HashSet Nat) : TacticM (List PathEnd) := do
  let g0 := g
  let ty ← instantiateMVars (← g.getType)
  let ty ← if ty.isAppOfArity ``Eventually 4 || ty.isAppOfArity ``Kraken.Effects.All 3 then pure ty
    else g.withContext (whnfR ty)
  let (g, count, cur, visited') ← match ← pcIdx? ty with
    | some k =>
      if !first then
        if let some j := stops.find? (c.info.labelRun k ·) then
          return [.stop j (← advanceLabels g k j) stk]
      if !first || c.specsAtFirst then
        if let some sp := c.specs.find? (c.info.labelRun k ·.start) then
          let g ← advanceLabels g k sp.start
          let mut out := #[]
          for g' in ← applySpec c g sp do
            out := out ++ (← run c g' stk stops false sp.start visited)
          return out.toList
      let i := c.info.instrAt k
      if visited.contains i then
        throwError "asm_exec: the routine has a loop (a path reaches instruction {i} twice). \
          asm_exec runs a loop given as a block spec with an invariant (`Block.loop`)"
      if let some cc := c.checked then
        -- The requests of the instruction, then the step itself.
        let g ← advanceLabels g k i
        pure (← checkedStep c cc g i, 0, i, visited.insert i)
      else pure (g, 1, i, visited.insert i)
    | none =>
      -- After the `ret`, or a side condition that `kstep` left: for `frame` to check.
      unless ty.isAppOfArity ``Kraken.Effects.All 3 do return [.done g stk]
      pure (g, 0, cur, visited)
  let ty ← if g == g0 then pure ty else instantiateMVars (← g.getType)
  let s ← saveState
  let gs ← runKStep g (some count)
  -- A kernel workaround, see `commuteLitAdds`.
  let gs ← gs.mapM fun g => do
    if ← g.isAssigned then return g
    commuteStateLitAdds (← commuteLitAdds g)
  let gs ← if stk.isSome then gs.mapM (fun g => (zetaRsp g : MetaM _)) else pure gs
  if let some st := stk then
    match ← stackAccess gs st with
    | .openFirst o n =>
      s.restore
      let (g', st', _) ← openSlot g st o n
      return ← run c g' (some st') stops first cur visited
    | .done g' st' => return ← run c g' (some st') stops false cur visited'
    | .none => pure ()
  if let some cc := c.checked then
    if let some (g', bs) ← heapStore c cc gs then
      c.bounds.modify (· ++ bs.toArray)
      return ← run c g' stk stops false cur visited'
  if let some (g', bs) ← intLoad gs c.objs then
    c.bounds.modify (· ++ bs.toArray)
    return ← run c g' stk stops false cur visited'
  let mut out := #[]
  for g in gs do
    let ty' ← instantiateMVars (← g.getType)
    if let some st := stk then
      if let some (gs', st') ← sseStack g st then
        for g' in gs' do
          out := out ++ (← run c g' (some st') stops false cur visited')
        continue
    if let some (g', bs) ← loadStep g c.objs then
      c.bounds.modify (· ++ bs.toArray)
      out := out ++ (← run c g' stk stops false cur visited')
      continue
    if ty'.isAppOfArity ``Kraken.Effects.All 3 && (ty'.getArg! 2).isAppOfArity ``ite 5 then
      let ite := ty'.getArg! 2
      let cond := ite.getArg! 1
      setGoals [g]
      -- A condition that `kstep` has already decided leaves one side only.
      if cond.isConstOf ``False then
        evalTactic (← `(tactic| refine AsmExtern.Exec.all_ite_false ?_))
        out := out ++ (← run c (← getMainGoal) stk stops false cur visited')
        continue
      if cond.isConstOf ``True then
        evalTactic (← `(tactic| refine AsmExtern.Exec.all_ite_true ?_))
        out := out ++ (← run c (← getMainGoal) stk stops false cur visited')
        continue
      -- A closed condition (`w == .W8` for the width of an instruction) is decided.
      if !cond.hasFVar && !cond.hasMVar then
        let s ← saveState
        let side ← try
            evalTactic (← `(tactic| refine AsmExtern.Exec.all_ite_pos (by decide) ?_))
            pure true
          catch _ =>
            s.restore
            try
              evalTactic (← `(tactic| refine AsmExtern.Exec.all_ite_neg (by decide) ?_))
              pure true
            catch _ => s.restore; pure false
        if side then
          out := out ++ (← run c (← getMainGoal) stk stops false cur visited')
          continue
      let n := (← c.branches.get) + 1
      if n > maxBranches then
        throwError "asm_exec: more than {maxBranches} branches"
      c.branches.set n
      let hbN := branchHypName n
      let h := mkIdent hbN
      let lctx := (← g.getDecl).lctx
      let insts := (← g.getDecl).localInstances
      evalTactic (← `(tactic| refine AsmExtern.Exec.all_ite (fun $h:ident => ?_)
        (fun $h:ident => ?_)))
      let [gA, gB] ← getGoals | throwError "asm_exec: internal error: a branch"
      -- The join point: the immediate post-dominator of the branch.
      let j := c.info.ipdom[cur]?.getD c.info.ctl.size
      -- No join at the start of a block spec: the spec's postcondition says nothing of the path
      -- to it, so a joined goal would lose the facts of each side that the goal needs after it.
      let joinHere := c.joins && stk.isNone && j < c.info.ctl.size && !stops.contains j &&
        !c.specs.any (c.info.labelRun j ·.start)
      let stops' := if joinHere then j :: stops else stops
      let rA ← run c gA stk stops' false cur visited'
      let rB ← run c gB stk stops' false cur visited'
      unless joinHere do
        out := out ++ rA ++ rB
        continue
      let atJ (r : PathEnd) : Bool := match r with
        | .stop k _ _ => k == j
        | _ => false
      let (jA, oA) := rA.partition atJ
      let (jB, oB) := rB.partition atJ
      out := out ++ oA ++ oB
      let mut joined : List MVarId := []
      match jA, jB with
      | [.stop _ a _], [.stop _ b _] =>
        match ← join a b hbN hbN cond (ite.getArg! 2) lctx insts c.counters with
        | some m => joined := [m]
        | none => joined := [a, b]
      | _, _ => joined := (jA ++ jB).filterMap fun
          | .stop _ g _ => some g
          | _ => none
      for g' in joined do
        out := out ++ (← run c g' stk stops false j visited')
    else
      if count == 0 && ty' == ty then
        out := out.push (.done g stk)
        continue
      let g ← decideLets g
      let g ← nameRegs g c.counters
      out := out ++ (← run c g stk stops false cur visited')
  return out.toList

/-- The number of uses of `x` in `e`, up to 2, with the counts of the subterms seen so far in
`cache`. Instance arguments are not counted (a condition repeated inside its own `Decidable`
instance counts once). -/
meta partial def occurrencesIn (x : FVarId) (cache : IO.Ref (Std.HashMap Expr Nat)) (e : Expr) :
    MetaM Nat := do
  if !e.containsFVar x then return 0
  if let some n := (← cache.get)[e]? then return n
  let n ← match e with
    | .fvar y => pure (if y == x then 1 else 0)
    | .app .. => do
      let f := e.getAppFn
      let args := e.getAppArgs
      let mut n ← occurrencesIn x cache f
      let info ← try some <$> getFunInfoNArgs f args.size catch _ => pure none
      for a in args, i in [0:args.size] do
        if n ≥ 2 then break
        let isInst : Bool := match info with
          | some info => (info.paramInfo[i]?.map (·.binderInfo.isInstImplicit)).getD false
          | none => false
        unless isInst do n := n + (← occurrencesIn x cache a)
      pure n
    | .lam _ t b _ | .forallE _ t b _ =>
      return min 2 ((← occurrencesIn x cache t) + (← occurrencesIn x cache b))
    | .letE _ t v b _ =>
      return min 2 ((← occurrencesIn x cache t) + (← occurrencesIn x cache v) +
        (← occurrencesIn x cache b))
    | .mdata _ b | .proj _ _ b => occurrencesIn x cache b
    | _ => pure 0
  let n := min n 2
  cache.modify (·.insert e n)
  return n

/-- The number of uses of `x` in `es`, up to 2 (see `occurrencesIn`). -/
meta def occurrences (x : FVarId) (es : Array Expr) : MetaM Nat := do
  let cache ← IO.mkRef {}
  let mut n := 0
  for e in es do
    n := n + (← occurrencesIn x cache e)
    if n ≥ 2 then return 2
  return n

/-- Whether `x` occurs in one of `es` other than in the condition of an `if`. A value used only
in conditions, such as the difference that a `cmp` computes for its flags, is substituted into
them, where `asm_exec_norm` puts the comparison in terms of its operands. -/
meta def outsideConds (x : FVarId) (es : Array Expr) : Bool := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := es.filter (·.containsFVar x)
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e || !e.containsFVar x then continue
    seen := seen.insert e
    if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
      let a := e.getAppArgs
      todo := todo.push a[0]! |>.push a[3]! |>.push a[4]!
      continue
    match e with
    | .fvar y => if y == x then return true
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return false

/-- The `let` values of the context of `g` as variables with their definitions: each used `let`
`x := v` becomes `x` with `hx : x = v` (an unnamed one is named `t₁`, `t₂`, …); unused ones are
cleared. Returns the goal and the pairs `(x, hx)`, in order. -/
meta def letsToNamed (g : MVarId) (counters : IO.Ref (Std.HashMap String Nat)) :
    TacticM (MVarId × Array (Name × Name)) := do
  let lctx := (← g.getDecl).lctx
  let lets := lctx.decls.toArray.filterMap fun d? => d?.bind fun d =>
    if d.isLet && !d.isImplementationDetail then some d else none
  if lets.isEmpty then return (g, #[])
  -- The `let`s that the goal or a hypothesis uses, and those their values use.
  let mut used : Std.HashSet FVarId := {}
  let ty ← instantiateMVars (← g.getType)
  let mut todo : Array Expr := #[ty]
  for d? in lctx.decls do
    if let some d := d? then
      unless d.isLet || d.isImplementationDetail do todo := todo.push (← instantiateMVars d.type)
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    for fv in (Lean.collectFVars {} e).fvarIds do
      if used.contains fv then continue
      used := used.insert fv
      if let some d := lctx.find? fv then
        if let some v := d.value? then todo := todo.push (← instantiateMVars v)
  let mut g := g
  for d in lets.reverse do
    unless used.contains d.fvarId do g ← g.tryClear d.fvarId
  -- Name each used `let`, then state its definition, then forget its value (by name: clearing
  -- a value may give the later variables new identities).
  let mut out := #[]
  for d in lets do
    unless used.contains d.fvarId do continue
    let some v := d.value? | continue
    let name ← if d.userName.hasMacroScopes then freshName counters "t" else pure d.userName
    if d.userName.hasMacroScopes then g ← g.rename d.fvarId name
    let hname := name.appendBefore "h"
    g ← g.withContext do
      let x := mkFVar d.fvarId
      let (_, g') ← (← g.assert hname (← mkEq x v) (← mkEqRefl x)).intro1P
      return g'
    out := out.push (name, hname)
  let mut kept := #[]
  for (name, hname) in out do
    let r ← g.withContext do
      let some d := (← getLCtx).findFromUserName? name | return none
      try return some (← g.clearValue d.fvarId) catch _ => return none
    match r with
    | some g' => g := g'; kept := kept.push (name, hname)
    | none =>
      -- Something needs the value definitionally (an instance that `simp` did not rewrite):
      -- substitute it everywhere instead.
      g ← g.withContext do
        let lctx ← getLCtx
        let some d := lctx.findFromUserName? name | return g
        let mut g := g
        if let some h := lctx.findFromUserName? hname then g ← g.clear h.fvarId
        g.withContext do
          let mut g := g
          g ← g.replaceTargetDefEq (← zetaDeltaFVars (← instantiateMVars (← g.getType)) #[d.fvarId])
          for d'? in (← g.getDecl).lctx.decls do
            let some d' := d'? | continue
            if d'.index > d.index && !d'.isLet && d'.type.containsFVar d.fvarId then
              g ← g.replaceLocalDeclDefEq d'.fvarId (← zetaDeltaFVars d'.type #[d.fvarId])
          g.tryClear d.fvarId
  return (g, kept)

/-- Substitute each named value `x` (with `hx : x = v`) that is used at most once, or whose
definition is a variable or a literal, into its use. Returns the goal and the named values left. -/
meta def inlineNamed (g : MVarId) (named : Array (Name × Name)) :
    MetaM (MVarId × Array (Name × Name)) := do
  let mut g := g
  let mut left := #[]
  for (x, hx) in named.reverse do
    let r ← g.withContext do
      let lctx ← getLCtx
      let (some xd, some hd) := (lctx.findFromUserName? x, lctx.findFromUserName? hx)
        | return none
      let ty ← instantiateMVars (← g.getType)
      let some (_, _, v) := (← instantiateMVars hd.type).eq? | return none
      let mut es := #[ty]
      let mut data := #[ty]
      for d? in lctx.decls do
        if let some d := d? then
          if d.fvarId != hd.fvarId && d.fvarId != xd.fvarId then
            let t ← instantiateMVars d.type
            es := es.push t
            unless isBranchHypName d.userName do data := data.push t
      let n ← occurrences xd.fvarId es
      let atom := v.isFVar || v.isLit || v.nat?.isSome || v.int?.isSome ||
        !outsideConds xd.fvarId data
      if n == 0 then
        -- Used only in its own definition: dropped.
        try return some (← (← g.clear hd.fvarId).clear xd.fvarId) catch _ => return none
      if n ≤ 1 || atom then
        try return some (← Lean.Meta.subst g hd.fvarId)
        catch _ => return none
      return none
    match r with
    | some g' => g := g'
    | none => left := left.push (x, hx)
  return (g, left.reverse)

/-- The named values `(x, hx)` still in the context of `g`. -/
meta def presentNamed (g : MVarId) (named : Array (Name × Name)) : MetaM (Array (Name × Name)) :=
  g.withContext do
    let lctx ← getLCtx
    return named.filter fun (x, hx) =>
      (lctx.findFromUserName? x).isSome && (lctx.findFromUserName? hx).isSome

/-- The register that the argument hypothesis `h` is about. -/
meta def argReg? (h : FVarId) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← h.getType)
  let some (_, lhs, _) := ty.eq? | return none
  return lhs.find? fun e => e.isAppOfArity ``Reg64s.rdi 1 ||
    e.isAppOfArity ``Reg64s.rsi 1 || e.isAppOfArity ``Reg64s.rdx 1 ||
    e.isAppOfArity ``Reg64s.rcx 1 || e.isAppOfArity ``Reg64s.r8 1 ||
    e.isAppOfArity ``Reg64s.r9 1

/-- The frame of one path: `Eventually.done`, then the return address, `rsp`, the direction flag,
the callee-saved registers and memory. Leaves the functional goal. -/
meta def frame (g : MVarId) (stk : Option StackState := none)
    (constsRw : Option (TSyntax `tactic) := none) : TacticM MVarId := do
  setGoals [g]
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOf ``Eventually do
    throwError "asm_exec: symbolic execution left a side condition it could not prove, most \
      likely from a memory access. asm_exec handles routines whose only memory accesses are the \
      `ret`, loads from the routine's constants, its object arguments and its stack arguments, \
      and stores to its stack reservation. The side condition:{indentExpr ty}"
  let (hdf, hmem) := (mkIdent `h_df, mkIdent `h_mem)
  withMsg m!"symbolic execution stopped before the `ret`. asm_exec handles leaf routines that \
      Kraken's `kstep` runs to completion: no loops, calls, or memory accesses. The goal where \
      it stopped:{indentExpr (← g.getType)}" do
    evalTactic (← `(tactic| refine Eventually.done _ ?_))
    evalTactic (← `(tactic| refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩))
  let [ret, rsp, df, saved, mem, fn] ← getGoals
    | throwError "asm_exec: internal error: unexpected shape of `SysV.Ret`"
  let run (g : MVarId) (msg : MessageData) (tac : TSyntax `tactic) : TacticM Unit := do
    setGoals [g]
    withMsg msg do
      evalTactic tac
      unless (← getGoals).isEmpty do throwError "goals remain"
  run ret m!"could not show that the routine returns to its return address"
    (← `(tactic| first | rfl | rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]))
  run rsp m!"could not show that `rsp` is restored"
    (← `(tactic|
      first
        | (simp (config := { zetaDelta := true }); done)
        | (simp (config := { zetaDelta := true, failIfUnchanged := false }) only
            [BitVec.sub_add_cancel]; try bv_omega)))
  run df m!"could not show that the direction flag is clear"
    (← `(tactic| first | exact $hdf:ident | simp (config := { zetaDelta := true }) [$hdf:ident]))
  run saved m!"could not show that the callee-saved registers (rbx, rbp, r12-r15) are preserved"
    (← `(tactic| first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | simp (config := { zetaDelta := true })))
  match stk, constsRw with
  | some st, some rw =>
    setGoals [mem]
    withMsg m!"could not show that the caller's memory is unchanged outside the reservation" do
      frameMem mem st rw
  | _, _ =>
    run mem m!"could not show that the caller's memory is unchanged. asm_exec handles routines \
        that do not write memory"
      (← `(tactic| exact Owned.intro $hmem:ident (Int.toBytes_length _ _)))
  return fn


/-- The variables introduced at joins with their definitions: `x` with a hypothesis `hx` about
it. -/
meta def joinNamed (g : MVarId) : MetaM (Array (Name × Name)) := g.withContext do
  let lctx ← getLCtx
  let mut out := #[]
  for d? in lctx.decls do
    let some d := d? | continue
    if d.isLet || d.isImplementationDetail then continue
    let some h := lctx.findFromUserName? (d.userName.appendBefore "h") | continue
    if h.index > d.index && h.type.containsFVar d.fvarId then out := out.push (d.userName, h.userName)
  return out

/-- The named values of the path ending at `g`: the `let`s of the context as variables with
their definitions, and the values introduced at joins, with those used at most once substituted
into their use. -/
meta def prepNamed (g : MVarId) (counters : IO.Ref (Std.HashMap String Nat)) :
    TacticM (MVarId × Array (Name × Name)) := do
  let (g, lets) ← letsToNamed g counters
  let joined ← joinNamed g
  let named := joined ++ lets.filter fun n => !joined.contains n
  inlineNamed g named

/-- Run `tac` at the definition `hx` of each named value, while the goal is open. -/
meta def atNamed (named : Array (Name × Name)) (tac : Ident → TacticM Unit) : TacticM Unit := do
  for (_, hx) in named do
    if (← getGoals).isEmpty then return
    let present ← (← getMainGoal).withContext do
      return ((← getLCtx).findFromUserName? hx).isSome
    if present then tac (mkIdent hx)

/-- The prototype `f` in the goal `g` as a variable `_proto`, with `_hproto : f = _proto`, by
`gen_at`: its motive is an argument of a constant, which instantiating metavariables does not
beta-reduce, so the kernel checks the steps that follow with `_proto` a variable. -/
meta def generalizeProto (g : MVarId) (f : Expr) : MetaM (MVarId × Bool) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless (ty.find? (· == f)).isSome do return (g, false)
  try
    let α ← inferType f
    let body ← kabstract ty f
    let motive := Lean.mkLambda `_proto .default α body
    let newTy := Lean.mkForall `_proto .default α
      (Lean.mkForall `_hproto .default (← mkEq f (.bvar 0)) (body.liftLooseBVars 0 1))
    let n ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
    let u ← getLevel α
    g.assign (mkApp4 (mkConst ``AsmExtern.Exec.gen_at [u]) α f motive n)
    let (_, n') ← n.mvarId!.introNP 2
    return (n', true)
  catch _ => return (g, false)

/-- Put the prototype back (`generalizeProto`). -/
meta def substProto (g : MVarId) (generalized : Bool) : MetaM MVarId := do
  unless generalized do return g
  g.withContext do
    let some h := (← getLCtx).findFromUserName? `_hproto | return g
    try Lean.Meta.subst g h.fvarId catch _ => return g

/-- An integer argument's hypothesis `hx : Holds r x`, as an equation: a structure is held as its
field; a 64-bit type gives an equation for the register, and a narrower one an equation for its
low bits. -/
meta def intHolds (hx : Ident) : TacticM Unit := do
    evalTactic (← `(tactic| try simp only [holds_subtype, holds_ofField] at $hx:ident))
    evalTactic (← `(tactic| first
      | rw [holds_uint64] at $hx:ident
      | rw [holds_usize] at $hx:ident
      | rw [holds_int64_eq] at $hx:ident
      | rw [holds_isize] at $hx:ident
      | simp only [holds_iff_setWidth, SysVScalar.width, SysVScalar.encode] at $hx:ident))

/-- Whether `α` is passed in an xmm register (`Float32`, `Float`). -/
meta def isSSE (α : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  if α.hasAnyFVar fun v => !(lctx.contains v) then return false
  unless ← isDefEq (← inferType α) (mkSort Level.one) do return false
  return (← synthInstance? (mkApp (mkConst ``SysVSSE) α)).isSome

/-- The rest of `functional`, for a routine without xmm registers, objects, stack arguments or
constants. -/
meta def functionalInt (g : MVarId) (args : Array (Name × Expr × Bool × Bool))
    (named : Array (Name × Name)) (branchHyps : Array Name) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic (← `(tactic| asm_exec_norm))
  -- A narrow read of a narrow write: `(r.setWidth 32).setWidth 16` is `r.setWidth 16`.
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) (disch := decide) only
      [BitVec.setWidth_setWidth_of_le]))
  -- The definitions of the named values, normalized as the goal is.
  atNamed named fun h => do
    evalTactic (← `(tactic| asm_exec_norm at $h:ident))
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
      [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, AsmExtern.Exec.setWidth_replaceLow_8,
       AsmExtern.Exec.setWidth_replaceLow_16, AsmExtern.Exec.setWidth_replaceLow_32] at $h:ident))
  if (← getGoals).isEmpty then return []
  -- The premise of a `USize` spec, if any, is kept.
  let mut keep : Array Name := #[`h_bits, `_proto, `_hproto]
  for (n, _, erased, _) in args do
    let x := mkIdent n
    if erased then
      -- A `Prop` argument: no register, only the hypothesis.
      evalTactic (← `(tactic| intro $x:ident))
      keep := keep.push n
      continue
    let hn := n.appendBefore "h"
    let hx := mkIdent hn
    evalTactic (← `(tactic| intro $x:ident $hx:ident))
    -- A structure is held as its field; a 64-bit type gives an equation for the register, and a
    -- narrower one an equation for its low bits.
    intHolds hx
    evalTactic (← `(tactic| try simp only [$hx:ident]))
    atNamed named fun h => do evalTactic (← `(tactic| try simp only [$hx:ident] at $h:ident))
    keep := keep.push n
    let g ← getMainGoal
    let used ← g.withContext do
      let some reg ← argReg? (← getLocalDeclFromUserName hn).fvarId | return true
      let mut tys := #[← instantiateMVars (← g.getType)]
      for (_, h) in named do
        if let some d := (← getLCtx).findFromUserName? h then tys := tys.push (← instantiateMVars d.type)
      return tys.any fun t => (t.find? (· == reg)).isSome
    if used then keep := keep.push hn
  if (← getGoals).isEmpty then return []
  for (x, hx) in named do keep := keep.push x |>.push hx
  -- The branch conditions, in terms of the arguments. `simp` closes the goal if a condition
  -- becomes `False` (an infeasible path).
  for h in branchHyps do
    let hid := mkIdent h
    evalTactic (← `(tactic| asm_exec_norm at $hid:ident))
    if (← getGoals).isEmpty then return []
    for (n, _, _, _) in args do
      let hx := mkIdent (n.appendBefore "h")
      evalTactic (← `(tactic| try simp only [$hx:ident] at $hid:ident))
      if (← getGoals).isEmpty then return []
    keep := keep.push h
  evalTactic (← `(tactic|
    simp only [spec_ret, holds_subtype, holds_ofField, holds_iff_setWidth, SysVScalar.width,
      SysVScalar.encode, BitVec.setWidth_eq, AsmExtern.Exec.toUInt8_toBitVec_inj,
      AsmExtern.Exec.setWidth_ite, AsmExtern.Exec.setWidth_replaceLow_8, AsmExtern.Exec.setWidth_replaceLow_16,
      AsmExtern.Exec.setWidth_replaceLow_32]))
  -- Clear the machine state where the goal no longer needs it.
  let g ← getMainGoal
  g.setTag .anonymous
  g.withContext do
    let mut g := g
    for d in (← getLCtx).decls.toArray.reverse do
      if let some d := d then
        unless d.isImplementationDetail || keep.contains d.userName do
          g ← g.tryClear d.fvarId
    return [g]


/-- The rest of `functional`, for a routine with xmm registers, objects, stack arguments or
constants. -/
meta def functionalGeneral (g : MVarId) (args : Array (Name × Expr × Bool × Bool))
    (named : Array (Name × Name)) (objs : Array Name) : TacticM (List MVarId) := do
  setGoals [g]
  let mut hyps : Array Ident := #[]
  for (n, α, erased, _) in args do
    let x := mkIdent n
    if objs.contains n then
      -- An object: the value that the entry memory holds, the one introduced at the entry.
      let g ← getMainGoal
      let g ← g.withContext do
        let some hold := (← getLCtx).findFromUserName? (Name.mkSimple s!"h_{n}")
          | throwError "asm_exec: internal error: no fact for `{n}`"
        let (_, g) ← g.intro n
        let (hx, g) ← g.intro1
        g.withContext do
          let e ← mkAppM ``SysVObj.Lawful.unique #[.fvar hx, hold.toExpr]
          let (he, g) ← (← g.assert `h_eq (← inferType e) e).intro1P
          subst (← g.clear hx) he
      replaceMainGoal [g]
      continue
    if erased then
      evalTactic (← `(tactic| intro $x:ident))
      continue
    let hx := mkIdent (n.appendBefore "h")
    evalTactic (← `(tactic| intro $x:ident $hx:ident))
    if (← (← getMainGoal).withContext do isSSE α) then
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [HoldsIn,
        HoldsInW, SysVSSE.width, SysVSSE.decode] at $hx:ident))
    else intHolds hx
    hyps := hyps.push hx
  -- An integer result: its low bits, as equations of bits.
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [holds_subtype, holds_ofField, holds_iff_setWidth, SysVScalar.width, SysVScalar.encode]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [← UInt64.toBitVec_inj, apply_ite UInt64.toBitVec, UInt64.toBitVec_add, UInt64.toBitVec_sub,
     UInt64.toBitVec_mul, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor,
     UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.lt_iff_toBitVec_lt,
     UInt64.le_iff_toBitVec_le, UInt64.toBitVec_ofNat]))
  if (← getGoals).isEmpty then return []
  evalTactic (← `(tactic| simp (config := { zetaDelta := true, failIfUnchanged := false })
    (disch := decide) only
    [AvxReg.base, AsmExtern.FloatStep.get512_set512_self, AsmExtern.FloatStep.get512_set512_ne,
     AsmExtern.FloatStep.low_replaceLow, AsmExtern.FloatStep.setWidth_replaceLow_le,
     AsmExtern.FloatStep.low_replaceLow64]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
    [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le,
     BitVec.setWidth_eq, AsmExtern.FloatStep.setWidth_replaceLow_le,
     AsmExtern.Exec.setWidth_ite]))
  for hx in hyps do
    evalTactic (← `(tactic| try simp only [$hx:ident]))
  evalTactic (← `(tactic| asm_exec_norm))
  -- The definitions of the named values, normalized as the goal is.
  atNamed named fun h => do
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
      [AvxReg.base, AsmExtern.FloatStep.get512_set512_self, AsmExtern.FloatStep.get512_set512_ne,
       AsmExtern.FloatStep.low_replaceLow, AsmExtern.FloatStep.setWidth_replaceLow_le,
       AsmExtern.FloatStep.low_replaceLow64, Nat.shiftRight_zero, BitVec.ofNat_toNat,
       BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq] at $h:ident))
    for hx in hyps do
      if (← getGoals).isEmpty then return
      evalTactic (← `(tactic| try simp only [$hx:ident] at $h:ident))
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| asm_exec_norm at $h:ident))
    unless objs.isEmpty do
      if (← getGoals).isEmpty then return
      objNorm (← `(Lean.Parser.Tactic.location| at $h:ident))
  if (← getGoals).isEmpty then return []
  -- The values read from objects, in the goal and in the branch conditions.
  unless objs.isEmpty do
    objNorm
    normBranchHyps
    if (← getGoals).isEmpty then return []
    for hb in (← branchHyps (← getMainGoal)).map mkIdent do
      for hx in hyps do
        evalTactic (← `(tactic| try simp only [$hx:ident] at $hb:ident))
        if (← getGoals).isEmpty then return []
  let g ← getMainGoal
  g.setTag .anonymous
  return [g]

/-- The functional goal of one path, with its argument names and types: the arguments introduced
under their names, register reads put in the form `asm_exec_norm` gives, and the result's bits
(of `rax`, or the low bits of `xmm0`) on the left. `general` is set for a routine with `Float32`
or `Float` in its signature, object arguments, stack arguments or constants; the steps that only
such a routine needs (reading xmm registers, objects) are taken only then. -/
meta def functional (g : MVarId) (args : Array (Name × Expr × Bool × Bool))
    (counters : IO.Ref (Std.HashMap String Nat)) (objs : Array Name := #[])
    (general : Bool := false) : TacticM (List MVarId) := do
  setGoals [g]
  let branchHyps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if isBranchHypName d.userName then acc.push d.userName else acc
  if general then
    evalTactic (← `(tactic|
      simp only [SysVFn.Spec, entryArgs, xmmOf, HoldsOut, SysVSSE.encode, SysVSSE.width,
        List.map, argRegs]))
  else
    evalTactic (← `(tactic|
      simp only [entryArgs, argRegs, spec_arg, spec_pi, spec_prop, spec_type, spec_ret]))
  -- Equations of registers as equations of their bits.
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [← UInt64.toBitVec_inj, apply_ite UInt64.toBitVec, UInt64.toBitVec_add, UInt64.toBitVec_sub,
     UInt64.toBitVec_mul, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor,
     UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.lt_iff_toBitVec_lt,
     UInt64.le_iff_toBitVec_le, UInt64.toBitVec_ofNat]))
  if (← getGoals).isEmpty then return []
  let (g, named) ← prepNamed (← getMainGoal) counters
  -- The `let`s that nothing uses (the flags of the last instructions).
  let g ← g.withContext do
    let mut g := g
    for d? in (← getLCtx).decls.toArray.reverse do
      if let some d := d? then
        if d.isLet then g ← g.tryClear d.fvarId
    return g
  if general then functionalGeneral g args named objs else functionalInt g args named branchHyps

/-- The bytes of the constants of `prog` and the index of its first data byte, as literals. -/
meta def constLiterals (prog : Expr) : MetaM (Expr × Expr) := do
  -- The length of the code, one `cons` at a time: `reduce` on `List.length` recurses once per
  -- instruction, past the default `maxRecDepth` on a program of a few hundred.
  let mut code ← mkAppM ``Profile.code #[prog]
  let mut lenN := 0
  for _ in [0:1000000] do
    let c ← whnfD code
    if c.isAppOfArity ``List.nil 1 then break
    unless c.isAppOfArity ``List.cons 3 do
      throwError "asm_exec: could not evaluate the length of the code of{indentExpr prog}"
    lenN := lenN + 1
    code := c.getArg! 2
  let eq ← inferType (mkApp (mkConst ``AsmExtern.FloatStep.dataBytes_eq_data) prog)
  let some (_, _, rhs) := eq.eq? | throwError "asm_exec: internal error: `dataBytes_eq_data`"
  let rec go (e : Expr) (fuel : Nat) : MetaM (List Expr) := do
    match fuel with
    | 0 => throwError "asm_exec: the constants of the program are too long"
    | fuel + 1 =>
      let e ← whnfD e
      if e.isAppOfArity ``List.nil 1 then return []
      unless e.isAppOfArity ``List.cons 3 do
        throwError "asm_exec: could not evaluate the constants of the program{indentExpr e}"
      let b ← reduce (← mkAppM ``UInt8.toNat #[e.getArg! 1])
      let some n := b.nat? <|> b.rawNatLit? |
        throwError "asm_exec: could not evaluate a byte of the constants{indentExpr b}"
      return (← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkRawNatLit n, none]) ::
        (← go (e.getArg! 2) fuel)
  let bytes ← go rhs 65536
  return (mkNatLit lenN, ← mkListLit (mkConst ``UInt8) bytes)

/-- The non-dependent `if`s of `e` whose conditions mention no bound variable. -/
meta partial def closedItes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
      !(e.getArg! 1).hasMVar && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => closedItes a (closedItes f acc)
  | .lam _ t b _ | .forallE _ t b _ => closedItes b (closedItes t acc)
  | .letE _ t v b _ => closedItes b (closedItes v (closedItes t acc))
  | .mdata _ b | .proj _ _ b => closedItes b acc
  | _ => acc

/-- Prove `c` in the context of `g` cheaply, or `none`. -/
meta def proveCheap (g : MVarId) (c : Expr) : TacticM (Option Expr) := g.withContext do
  let m ← mkFreshExprMVar c
  for tac in #[← `(tactic| assumption), ← `(tactic| lia), ← `(tactic| asm_lia)] do
    if ← closesWithin m.mvarId! tac then return some (← instantiateMVars m)
  return none

@[tactic asm_ite] meta def evalAsmIte : Tactic := fun _ => do
  let gs ← getGoals
  let mut out := #[]
  for g in gs do
    let mut g := g
    let mut tried : Array Expr := #[]
    let mut progress := true
    while progress do
      progress := false
      let ty ← instantiateMVars (← g.getType)
      for ite in closedItes ty do
        let c := ite.getArg! 1
        if tried.contains c then continue
        tried := tried.push c
        let some r ← (do
            if let some h ← proveCheap g c then
              return some (← g.withContext (mkAppOptM ``ite_eq_left
                #[c, ite.getArg! 2, h, ite.getArg! 0, ite.getArg! 3, ite.getArg! 4]))
            if let some h ← proveCheap g (mkNot c) then
              return some (← g.withContext (mkAppOptM ``ite_eq_right
                #[c, ite.getArg! 2, h, ite.getArg! 0, ite.getArg! 3, ite.getArg! 4]))
            return none : TacticM (Option Expr))
          | continue
        let res ← g.withContext do g.rewrite ty r
        g ← g.replaceTargetEq res.eNew res.eqProof
        progress := true
        break
    out := out.push g
  setGoals out.toList

/-- Try to close the functional goal `g` with `simp` (unfolding the prototype `f`, if it is a
constant, in `unfold`), with `simp_all` and the comparison lemmas of the fixed-width types, or with `decide`. -/
meta def tryClose (g : MVarId) (unfold : Array Ident) (enums : Array Name) :
    TacticM (List MVarId) := do
  let enumIds := enums.map mkIdent
  -- The unfolding of the prototype (none for a lambda), then the fixed lemmas, as one list, so
  -- that an empty `unfold` leaves no stray comma.
  let unfoldL ← unfold.mapM fun n => `(Parser.Tactic.simpLemma| $n:ident)
  let simpL := unfoldL ++ #[
    ← `(Parser.Tactic.simpLemma| BitVec.add_comm), ← `(Parser.Tactic.simpLemma| BitVec.mul_comm),
    ← `(Parser.Tactic.simpLemma| BitVec.and_comm), ← `(Parser.Tactic.simpLemma| BitVec.or_comm),
    ← `(Parser.Tactic.simpLemma| BitVec.xor_comm),
    ← `(Parser.Tactic.simpLemma| UInt64.toBitVec_ofNat'),
    ← `(Parser.Tactic.simpLemma| UInt32.toBitVec_ofNat'),
    ← `(Parser.Tactic.simpLemma| UInt16.toBitVec_ofNat'),
    ← `(Parser.Tactic.simpLemma| UInt8.toBitVec_ofNat'),
    ← `(Parser.Tactic.simpLemma| ByteArray.size_data)]
  let simpAllL := unfoldL ++ #[
    ← `(Parser.Tactic.simpLemma| ← UInt64.toBitVec_inj),
    ← `(Parser.Tactic.simpLemma| ← UInt32.toBitVec_inj),
    ← `(Parser.Tactic.simpLemma| ← UInt16.toBitVec_inj),
    ← `(Parser.Tactic.simpLemma| ← UInt8.toBitVec_inj),
    ← `(Parser.Tactic.simpLemma| apply_ite UInt64.toBitVec),
    ← `(Parser.Tactic.simpLemma| apply_ite UInt32.toBitVec),
    ← `(Parser.Tactic.simpLemma| apply_ite UInt16.toBitVec),
    ← `(Parser.Tactic.simpLemma| apply_ite UInt8.toBitVec),
    ← `(Parser.Tactic.simpLemma| UInt64.lt_iff_toBitVec_lt),
    ← `(Parser.Tactic.simpLemma| UInt64.le_iff_toBitVec_le),
    ← `(Parser.Tactic.simpLemma| UInt32.lt_iff_toBitVec_lt),
    ← `(Parser.Tactic.simpLemma| UInt32.le_iff_toBitVec_le),
    ← `(Parser.Tactic.simpLemma| UInt16.lt_iff_toBitVec_lt),
    ← `(Parser.Tactic.simpLemma| UInt16.le_iff_toBitVec_le),
    ← `(Parser.Tactic.simpLemma| UInt8.lt_iff_toBitVec_lt),
    ← `(Parser.Tactic.simpLemma| UInt8.le_iff_toBitVec_le),
    ← `(Parser.Tactic.simpLemma| AsmExtern.Exec.beq_uint8),
    ← `(Parser.Tactic.simpLemma| AsmExtern.Exec.beq_uint16),
    ← `(Parser.Tactic.simpLemma| AsmExtern.Exec.beq_uint32),
    ← `(Parser.Tactic.simpLemma| AsmExtern.Exec.beq_uint64)]
  let tacs := #[
    ← `(tactic| (simp [$[$simpL],*]; done)),
    ← `(tactic| (simp_all [$[$simpAllL],*]; done)),
    ← `(tactic| decide)]
  -- With enumeration arguments: one case per constructor.
  let mut tacs := tacs
  unless enums.isEmpty do
    tacs := tacs.push (← `(tactic|
      ($[all_goals cases $enumIds:ident];*
       all_goals first
         | decide
         | (simp [$[$unfold:ident],*]; done)
         | (simp [$[$unfold:ident],*]; decide))))
  for tac in tacs do
    if ← closesWithin g tac then return []
  -- The same, with the named values substituted into the goal.
  if ← g.withContext do
      let lctx ← getLCtx
      return lctx.any fun d => !d.isImplementationDetail &&
        (lctx.findFromUserName? (d.userName.appendBefore "h")).isSome then
    for tac in tacs do
      if ← closesWithin g (← `(tactic| (subst_vars; $tac))) then return []
  return [g]

/-! ### Object arguments

`Implements.introObj` gives a part of the entry memory that holds what the arguments require
(`SysVFn.Pre`): for each object argument, a value that the memory holds at its pointer. Each
value is introduced under the name of the prototype's binder `x`, with `h_x : X.At p x t.dmem`
(`ByteArray.At`, …), that the entry memory holds it, and `h_x_1`, `h_x_2`, `h_x_3`, the bounds of
its pointer. Loads read the object's fields from `h_x` (`pickObj`). In the functional goal, the
argument is the same value, by `SysVObj.Lawful.unique`. -/

/-- Split `h : SysVFn.Pre α (entryArgs t) m`, unfolded to conjunctions of `∃ x, SysVObj.At p x m`,
into the values, named in order by `names`, and their facts. -/
meta partial def destructPre (g : MVarId) (h : FVarId) (names : List Name)
    (out : Array (Name × FVarId)) : MetaM (MVarId × List Name × Array (Name × FVarId)) :=
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← h.getType))
    if ty.isConstOf ``True then return (← g.clear h, names, out)
    -- A type argument: what the rest requires holds for every type, and an object's fact does
    -- not mention the type, so take `Unit`.
    if let .forallE _ (.sort (.succ .zero)) _ _ := ty then
      let pf := mkApp (.fvar h) (mkConst ``Unit)
      let (fv, g') ← (← g.assert `h_pre (← inferType pf) pf).intro1P
      return ← destructPre (← g'.clear h) fv names out
    if ty.isAppOfArity ``And 2 then
      let #[sg] ← g.cases h | throwError "asm_exec: internal error: the arguments' requirement"
      let b := sg.fields[1]!.fvarId!
      let (g, names, out) ← destructPre sg.mvarId sg.fields[0]!.fvarId! names out
      -- The rest of a dependent signature: `∀ x, SysVObj.At p x m → …`, for the last value.
      let (g, b) ← g.withContext do
        let bty ← whnfR (← instantiateMVars (← b.getType))
        let typeArg := match bty with
          | .forallE _ (.sort (.succ .zero)) _ _ => true
          | _ => false
        if let (true, false, some (n, hw)) := (bty.isForall, typeArg, out.back?) then
          let some w := (← getLCtx).findFromUserName? n
            | throwError "asm_exec: internal error: no value `{n}`"
          let pf := mkApp2 (.fvar b) w.toExpr (.fvar hw)
          let (fv, g') ← (← g.assert `h_pre (← inferType pf) pf).intro1P
          return (← g'.clear b, fv)
        return (g, b)
      return ← destructPre g b names out
    if ty.isAppOfArity ``Exists 2 then
      let n :: names := names
        | throwError "asm_exec: internal error: more objects than object arguments"
      let #[sg] ← g.cases h #[{ varNames := [n, n.appendBefore "h_pre_"] }]
        | throwError "asm_exec: internal error: the arguments' requirement"
      return (sg.mvarId, names, out.push (n, sg.fields[1]!.fvarId!))
    return (g, names, out)

/-- The bounds of the pointer of an object fact `h : X.At p x m` (`X.At.bounds`), as hypotheses
`h_x_1 : p ≠ 0`, `h_x_2 : p.toNat % 8 = 0` and `h_x_3 : p.toNat + 24 + b.size ≤ 2 ^ 64` (for a
`ByteArray`; the end of the data, for the others), named after `x`. -/
meta def objBounds (g : MVarId) (h : Expr) (x : Name) : MetaM MVarId := g.withContext do
  let some (c, _, _, _) ← objAt? (← inferType h) | return g
  let pf ← mkAppM (c ++ `bounds) #[h]
  let bc ← mkAppM ``And.right #[pf]
  let mut g := g
  for (i, e) in [(1, ← mkAppM ``And.left #[pf]), (2, ← mkAppM ``And.left #[bc]),
      (3, ← mkAppM ``And.right #[bc])] do
    let (_, g') ← (← g.assert (Name.mkSimple s!"h_{x}_{i}") (← instantiateMVars (← inferType e))
      e).intro1P
    g := g'
  return g

/-- After `Implements.introObj`: from the requirement `hpre` on a part `m'` of the entry
memory (`hpart : Part m' t.dmem`), the values of the object arguments `objs`, each `x` with
`h_x : X.At p x t.dmem` and the bounds of `p` (`objBounds`). Returns the names of the facts that
loads read from (`pickObj`). With a stack budget or stack arguments (`stack`, after
`Implements.introObjArgs`), `m'` is a part of every memory that the frame `R` holds in
(`hpart : ∀ m, R m → Part m' m`), and loads read the facts `h_pre_x : X.At p x m'` about `m'`,
which the routine's stores leave alone; `hpart` and `m'` are kept for the loads (`partOf?`). -/
meta def introObjects (objs : Array Name) (hpre hpart : Name) (stack : Bool := false) :
    TacticM (Array Name) := do
  let hpreId := mkIdent hpre
  evalTactic (← `(tactic| simp only [SysVFn.Pre, entryArgs, argRegs] at $hpreId:ident))
  let g ← getMainGoal
  let (g, vals) ← g.withContext do
    let some h := (← getLCtx).findFromUserName? hpre
      | throwError "asm_exec: internal error: no requirement"
    let (g, _, vals) ← destructPre g h.fvarId objs.toList #[]
    return (g, vals)
  let mut g := g
  let mut facts := #[]
  for (x, hw) in vals do
    let hx := Name.mkSimple s!"h_{x}"
    g ← g.withContext do
      let part ← if stack then do
          let some t := (← getLCtx).findFromUserName? `t
            | throwError "asm_exec: internal error: no entry state"
          let some (_, part) ← partOf? (← mkAppM ``MachineData.dmem #[t.toExpr]) `h_mem
            | throwError "asm_exec: internal error: the frame of the objects"
          pure part
        else do
          let some hp := (← getLCtx).findFromUserName? hpart
            | throwError "asm_exec: internal error: no part"
          pure hp.toExpr
      let pf ← mkAppM ``SysVObj.Lawful.part #[.fvar hw, part]
      let unf (ty : Expr) : MetaM Expr := do
        let ty ← instantiateMVars ty
        if ty.isAppOf ``SysVObj.At then withTransparency .instances (whnf ty) else pure ty
      let (fx, g) ← (← g.assert hx (← unf (← inferType pf)) pf).intro1P
      if stack then
        let g ← g.replaceLocalDeclDefEq hw (← unf (← hw.getType))
        objBounds g (.fvar hw) x
      else
        objBounds (← g.clear hw) (.fvar fx) x
    facts := facts.push (if stack then x.appendBefore "h_pre_" else hx)
  if stack then
    replaceMainGoal [g]
    return facts
  g ← g.withContext do
    let some hp := (← getLCtx).findFromUserName? hpart
      | throwError "asm_exec: internal error: no part"
    let mp ← instantiateMVars (← inferType hp.toExpr)
    let g ← g.clear hp.fvarId
    -- The part itself, if nothing else mentions it.
    match mp.getArg! 0 with
    | .fvar m => return (← g.tryClear m)
    | _ => return g
  replaceMainGoal [g]
  return facts

/-- Close the path ending at directive `j` of a block with exits `exits`: the exit there
(`Block.exit_label`, `Block.exit_idx`, `Block.exit_ret`). Leaves the postcondition. -/
meta def closeExit (info : ProgInfo) (exits : Array (Expr × Option Nat)) (j : Nat) (g : MVarId)
    (checked : Bool := false) : TacticM MVarId := do
  setGoals [g]
  let jS := Syntax.mkNumLit (toString j)
  let some (e, _) := exits.find? (·.2 == some j) <|>
      (if info.rets.contains j then exits.find? (·.2.isNone) else none)
    | throwError "asm_exec: internal error: no exit at directive {j}"
  let e ← whnfD e
  if e.isAppOfArity ``AsmExtern.Exit.label 1 then
    let l ← g.withContext <| Term.exprToSyntax (e.getArg! 0)
    if checked then
      evalTactic (← `(tactic|
        refine AsmExtern.BlockC.exit_label (l := $l) (k := $jS) (by decide) (by decide +kernel) ?_))
    else
      evalTactic (← `(tactic|
        refine AsmExtern.Block.exit_label (l := $l) (k := $jS) (by decide) (by decide +kernel) ?_))
  else if e.isAppOfArity ``AsmExtern.Exit.idx 1 then
    if checked then
      evalTactic (← `(tactic| refine AsmExtern.BlockC.exit_idx (k := $jS) (by decide) ?_))
    else
      evalTactic (← `(tactic| refine AsmExtern.Block.exit_idx (k := $jS) (by decide) ?_))
  else if checked then
    evalTactic (← `(tactic|
      refine AsmExtern.BlockC.exit_ret (k := $jS) (by decide) (by decide +kernel) ?_))
  else
    evalTactic (← `(tactic| refine AsmExtern.Block.exit_ret (k := $jS) (by decide) (by decide +kernel) ?_))
  let g ← getMainGoal
  g.withContext do g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta

/-- The postcondition of a block at one exit: with the named values, `Writes` and `Keeps`
unfolded and split into one goal per register or fact, normalized as `asm_exec`'s functional goals
are, and closed where `rfl`, `asm_close`, `simp` or `decide` closes them quickly. -/
meta def blockPost (g : MVarId) (counters : IO.Ref (Std.HashMap String Nat)) :
    TacticM (List MVarId) := do
  setGoals [g]
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false, decide := true }) only [AsmExtern.Writes,
    AsmExtern.Keeps, AsmExtern.KeepsOut, Kraken.X64.SysV.SavedRegs, Reg64s.mk.injEq, RegZmms.mk.injEq,
    MachineData.mk.injEq, Prod.mk.injEq, eq_self_iff_true, and_true, true_and, true_implies,
    forall_const, AsmExtern.Exit.label.injEq, AsmExtern.Loc.toExit,
    AsmExtern.Exit.idx.injEq, reduceCtorEq, ne_eq, not_true_eq_false, not_false_eq_true,
    false_implies, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, false_or, and_false, false_and, true_or, or_true]))
  if (← getGoals).isEmpty then return []
  -- Equations of registers as equations of their bits.
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [← UInt64.toBitVec_inj, apply_ite UInt64.toBitVec, UInt64.toBitVec_add, UInt64.toBitVec_sub,
     UInt64.toBitVec_mul, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor,
     UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.lt_iff_toBitVec_lt,
     UInt64.le_iff_toBitVec_le, UInt64.toBitVec_ofNat]))
  if (← getGoals).isEmpty then return []
  let (g, named) ← prepNamed (← getMainGoal) counters
  -- The `let`s that nothing uses (the flags of the last instructions).
  let g ← g.withContext do
    let mut g := g
    for d? in (← getLCtx).decls.toArray.reverse do
      if let some d := d? then
        if d.isLet then g ← g.tryClear d.fvarId
        -- A `Bool` that nothing mentions (a flag that a later step overwrote).
        else if (← whnfR d.type).isConstOf ``Bool then g ← g.tryClear d.fvarId
    return g
  setGoals [g]
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_mul, UInt64.toBitVec_and,
     UInt64.toBitVec_or, UInt64.toBitVec_xor]))
  if (← getGoals).isEmpty then return []
  evalTactic (← `(tactic| and_intros))
  let mut out := #[]
  for g in ← getGoals do
    -- A fact of the precondition that the block keeps, such as an object fact.
    if ← closesWithin g (← `(tactic| assumption)) then continue
    setGoals [g]
    -- The bytes read from objects, as their elements.
    objNorm
    if (← getGoals).isEmpty then continue
    evalTactic (← `(tactic| asm_exec_norm))
    if (← getGoals).isEmpty then continue
    atNamed named fun h => do
      objNorm (← `(Lean.Parser.Tactic.location| at $h:ident))
      evalTactic (← `(tactic| asm_exec_norm at $h:ident))
    if (← getGoals).isEmpty then continue
    normBranchHyps
    if (← getGoals).isEmpty then continue
    factBranchHyps
    if (← getGoals).isEmpty then continue
    let g ← getMainGoal
    if ← closesWithin g (← `(tactic| first | rfl | (asm_close; done))) then continue
    out := out ++ (← tryClose g #[] #[])
  return out.toList

/-- `asm_exec` on a goal `Block p start exits P Q`, or a checked block `BlockC rd wr p start exits
P Q`, with the block specs `specs`. -/
meta def blockMode (specs : Array BlockSpec) : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  let checked := ty.isAppOfArity ``AsmExtern.BlockC 8
  let args := if checked then ty.getAppArgs.extract 2 8 else ty.getAppArgs
  let #[p, _, start, exits, _, _] := args
    | throwError "asm_exec: internal error: a block goal"
  if checked then
    if let some sp := specs.find? (!·.checked) then
      throwError "asm_exec: in a checked block, the block spec{indentExpr sp.proof}
is not         checked (`BlockC`)"
  else if let some sp := specs.find? (·.checked) then
    throwError "asm_exec: the block spec{indentExpr sp.proof}
is checked (`BlockC`), and the       block is not"
  let info ← g.withContext <| progInfo p
  let some k0 ← g.withContext <| locIndex? info start
    | throwError "asm_exec: a block starts at a label or an index"
  let ex ← g.withContext <| exitIndices info exits
  let k0S := Syntax.mkNumLit (toString k0)
  withMsg m!"the start of the block is not directive {k0} of the program" do
    if checked then
      evalTactic (← `(tactic|
        refine AsmExtern.BlockC.intro (k := $k0S) (by decide +kernel) (fun $(mkIdent `s):ident $(mkIdent `h_pre):ident => ?_)))
    else
      evalTactic (← `(tactic|
        refine AsmExtern.Block.intro (k := $k0S) (by decide +kernel) (fun $(mkIdent `s):ident $(mkIdent `h_pre):ident => ?_)))
  -- The precondition, split into its conjuncts; those about memory are read by loads.
  let g ← getMainGoal
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `h_pre | return g
    g.replaceLocalDeclDefEq d.fvarId (← unfoldToWrites (← instantiateMVars d.type) (conj := true))
  replaceMainGoal [g]
  let n ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `h_pre | return 1
    let rec count (e : Expr) (fuel : Nat) : Nat := match fuel with
      | 0 => 1
      | fuel + 1 => if e.isAppOfArity ``And 2 then 1 + count (e.getArg! 1) fuel else 1
    return count (← instantiateMVars d.type) 64
  let mut pres := #[`h_pre]
  if n > 1 then
    pres := (List.range n).toArray.map fun i => Name.mkSimple s!"h_pre{(i + 1).toSubscriptString}"
    let hp := mkIdent `h_pre
    for i in [0:n-1] do
      evalTactic (← `(tactic| obtain ⟨$(mkIdent pres[i]!):ident, $hp:ident⟩ := $hp:ident))
    let g ← getMainGoal
    let g ← g.withContext do
      g.rename ((← getLCtx).findFromUserName? `h_pre).get!.fvarId pres[n-1]!
    replaceMainGoal [g]
  -- A precondition `Writes t s regs`: the state it gives.
  for n in pres do
    let g ← getMainGoal
    let isW ← g.withContext do
      let some d := (← getLCtx).findFromUserName? n | return false
      return (← unfoldToWrites (← instantiateMVars d.type)).isAppOf ``AsmExtern.Writes
    if isW then
      let g ← g.withContext do
        let d := ((← getLCtx).findFromUserName? n).get!
        g.replaceLocalDeclDefEq d.fvarId (← unfoldToWrites (← instantiateMVars d.type))
      replaceMainGoal [g]
      let h := mkIdent n
      evalTactic (← `(tactic| rw [AsmExtern.Writes.eq $h:ident] at *; clear $h:ident))
      evalTactic (← `(tactic| dsimp only at *))
      replaceMainGoal [← zetaState (← getMainGoal)]
  -- The constants of the program (`(Consts p ⋆ R) m`), at their literal address and bytes, as
  -- `h_consts`, for loads from them.
  if let some (Ctl.label entry) := info.ctl[0]? then
    for n in pres do
      let g ← getMainGoal
      let isC ← g.withContext do
        let some d := (← getLCtx).findFromUserName? n | return false
        let ty ← instantiateMVars d.type
        return ty.getAppFn.isConstOf ``Std.ExtHashMap.sep &&
          (sepLeft ty).isAppOf ``AsmExtern.Consts
      unless isC do continue
      let (len, bytes) ← g.withContext <| constLiterals p
      let (prog, len, bytes) ← g.withContext do
        return (← Term.exprToSyntax p, ← Term.exprToSyntax len, ← Term.exprToSyntax bytes)
      let h := mkIdent n
      let entryS := Syntax.mkStrLit entry
      withMsg m!"could not read the constants of the program from `{n}`" do
        evalTactic (← `(tactic|
          (rw [AsmExtern.FloatStep.consts_at_code (p := $prog) (entry := $entryS)
              (C := [AsmExtern.Profile.Cap.bmi2, AsmExtern.Profile.Cap.adx]) (S := 0) (K := 0)
              (by decide),
            show (Profile.code $prog).length = $len from rfl,
            show dataBytes $prog = $bytes by rw [AsmExtern.FloatStep.dataBytes_eq_data]; rfl]
            at $h:ident)))
      let g ← getMainGoal
      let g ← g.withContext do
        g.rename ((← getLCtx).findFromUserName? n).get!.fvarId `h_consts
      replaceMainGoal [g]
      break
  -- The facts that loads read: separating facts about memory, and object facts `X.At p x m`,
  -- with the bounds of their pointers (`objBounds`, `h_preᵢ_1`, …).
  let mut g0 ← getMainGoal
  let mut mems := #[]
  for n in pres do
    let some d := (← g0.withContext getLCtx).findFromUserName? n | continue
    let ty ← instantiateMVars d.type
    if ty.getAppFn.isConstOf ``Std.ExtHashMap.sep then
      mems := mems.push n
    else if (← g0.withContext (objAt? ty)).isSome then
      mems := mems.push n
      g0 ← objBounds g0 d.toExpr (Name.mkSimple s!"{n.toString.drop 2}")
  -- In a checked block, the frame outside the write span: `h_out : Outside wr s.dmem s.dmem`,
  -- extended at each store.
  let mut checkedCtx := none
  if checked then
    let wr := ty.getArg! 1
    g0 ← g0.withContext do
      let some d := (← getLCtx).findFromUserName? `s
        | throwError "asm_exec: internal error: the state of a checked block"
      let dm ← mkAppM ``MachineData.dmem #[d.toExpr]
      let pf ← mkAppM ``AsmExtern.Outside.refl #[wr, dm]
      let (_, g) ← (← g0.assert `h_out (← inferType pf) pf).intro1P
      return g
    checkedCtx := some { wr, writes := ← IO.mkRef #[] }
  let g := g0
  let bounds ← IO.mkRef #[]
  let counters ← IO.mkRef {}
  let branches ← IO.mkRef 0
  let rc : RunCtx :=
    { info := info, branches := branches, bounds := bounds, objs := mems, counters := counters,
      joins := true, specs := specs, specsAtFirst := false, checked := checkedCtx }
  let stops := exitStops info ex
  let ends ← tryCatchRuntimeEx (run rc g none stops true k0 {}) fun e => do
    if e.isRuntime then
      throwError "asm_exec: symbolic execution ran out of resources ({e.toMessageData}). \
        Split the block into smaller blocks (`asm_exec using`), or raise `maxHeartbeats`."
    throw e
  let mut out := #[]
  for e in ends do
    match e with
    | .stop j g _ =>
      let g ← closeExit info ex j g checked
      out := out ++ (← blockPost g counters)
    | .done g _ =>
      let ty ← instantiateMVars (← g.getType)
      let at_ := if ty.isAppOf ``Eventually then m!" The goal where it stopped:{indentExpr ty}"
        else m!""
      throwError "asm_exec: a path of the block does not reach one of its exits: it runs a `ret` \
        that is not an exit, or leaves the program.{at_}"
  setGoals ((← bounds.get) ++ out).toList

/-- The block spec of a proof of `Block p start exits P Q`. -/
meta def blockSpec (h : Expr) : MetaM BlockSpec := do
  let ty ← whnfR (← instantiateMVars (← inferType h))
  let checked := ty.isAppOfArity ``AsmExtern.BlockC 8
  unless ty.isAppOfArity ``AsmExtern.Block 6 || checked do
    throwError "asm_exec: a block spec must be a proof of `Block p start exits P Q` or \
      `BlockC rd wr p start exits P Q`, but it is a proof of{indentExpr ty}"
  let args := if checked then ty.getAppArgs.extract 2 8 else ty.getAppArgs
  let info ← progInfo args[0]!
  let some start ← locIndex? info args[2]!
    | throwError "asm_exec: a block starts at a label or an index"
  return { proof := h, start, exits := ← exitIndices info args[3]!, checked }

end AsmExtern.Exec

/-- `asm_exec` proves a goal `Implements prog entry f` up to its functional content.

It applies `Implements.intro` (or, for a routine with constants, stack memory or object
arguments, `Implements.introConsts`, `introArgs` or `introObj`), runs Kraken's `kstep` from the entry to the `ret`, splitting at
each branch, and discharges the calling convention on every path: the return address, `rsp`, the
direction flag, the callee-saved registers (`rbx`, `rbp`, `r12`–`r15`) and the caller's memory.
It then introduces the prototype's arguments under the names of its binders, replaces each
argument register by its argument, and states what remains as an equation in `BitVec`: the
computed `rax` on the left, `f` applied to the arguments on the right. For a `UInt64` result the
goal is `e = (f x).toBitVec`. A branch condition is a hypothesis `hb₁`, `hb₂`, …. The paths of a
branch are joined where they meet again, with the registers that differ as `if`s. The values the
instructions compute are variables named after their register (`rax₁`, `r8₂`, …), each with its
definition (`hrax₁ : rax₁ = …`); those used once are substituted.

For a routine with constants or loads, the constants are a hypothesis `h_consts` (their
bytes at the address after the code), and each load from memory reads its bytes from there. Its
bounds goal (the offset of the address from the constants, plus the width, at most their length)
is closed by `lia` when it can be, and otherwise left first, tagged `bound`. For a `Float32`
result the functional goal is about the low 32 bits of `xmm0`.

With borrowed object arguments (`@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array T`),
each object is introduced under its binder's name `x`, with `h_x : X.At p x t.dmem`, that the
entry memory holds it at the address `p` in its register, and `h_x_1`, `h_x_2`, `h_x_3`: `p ≠ 0`,
`p % 8 = 0`, and that the object ends below `2 ^ 47` (`X.At.bounds`). The memory holds at most
one value at `p` (`SysVObj.Lawful.unique`), so the goal is about this `x`. Integer and SSE loads
from an object read its fields (`X.At.size_sep`, `X.At.data_sep`, …), and leave their bounds
goals as for the constants. A header field reads back as the number it holds (`x.size`, or for a
`String` `x.utf8ByteSize + 1` and `x.length`), a byte at index `i` of a `ByteArray` as `x[i]`
(of a `String`, `x.toByteArray[i]`), with the bounds goal `i < x.size`, and the element word `i`
of a `FloatArray` or an `Array` as `h_x.words[i]` (`FloatArray.At.ofBits_words`,
`Array.At.toNat_words_uint8`, …). An index scaled by `c`, at offset `x * c`, is the number
`c * x.toNat` when the bounds goal shows that the product does not wrap. A load through the word
of an element of an `Array UInt64` or `Array Float` reads the box it points to
(`Array.At.box_sep`): the element `x[i]`, or, for a `Float`, its encoding `h_x.boxBits i`
(`Array.At.ofBits_boxBits`). A load outside the footprint (the header, `m_capacity`, or across a
field) is an error that names the argument and what the load reads. With a stack budget or stack
arguments the facts are `h_pre_x`, about a part of the caller's frame, and loads after the
routine's stores still read them.

If `simp` (unfolding `f`), `simp_all` or `decide` closes an equation quickly, `asm_exec` closes
it. Otherwise the equation is left for `grind`, `bv_omega` or a short `simp` proof.

`asm_exec` handles leaf routines whose only memory accesses are the `ret`, loads from the
routine's constants, its object arguments and its stack arguments, and stores to its stack
reservation, with the stack budget and stack argument count of the goal. A goal
`System.Platform.numBits = 64 → Implements …` (a `USize` or `ISize` spec) has its premise
introduced as `h_bits`.

On a goal `Block p start exits P Q`, `asm_exec` runs the block from `start` to its exits and
leaves the postcondition at each, split and over the named values. `asm_exec using h₁, h₂, …`
applies the block specs `h₁, h₂, …` where a path reaches their start, instead of running them
again, with their preconditions as goals and the paths continuing from their exits (see the
module documentation). -/
syntax (name := asmExec) "asm_exec" (" using " term,+)? : tactic

open AsmExtern AsmExtern.Exec in
elab_rules : tactic
  | `(tactic| asm_exec $[using $hs,*]?) => do
    -- The block specs, elaborated in the context where the layout of the program is a local
    -- instance.
    let elabSpecs : TacticM (Array BlockSpec) := do
      (hs.map (·.getElems) |>.getD #[]).mapM fun h => do
        (← getMainGoal).withContext do
          let e ← Term.elabTerm h none
          Term.synthesizeSyntheticMVarsNoPostponing
          blockSpec (← instantiateMVars e)
    let ty0 ← (← getMainGoal).withContext do
      whnfR (← instantiateMVars (← (← getMainGoal).getType))
    if ty0.isAppOfArity ``AsmExtern.Block 6 || ty0.isAppOfArity ``AsmExtern.BlockC 8 then
      blockMode (← elabSpecs)
      return
    -- The premise `System.Platform.numBits = 64` of a `USize` or `ISize` spec, as `h_bits`.
    let g ← getMainGoal
    let premise := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``System.Platform.numBits)
      (mkNatLit 64)
    if let .forallE _ a b _ ← g.withContext do whnfR (← instantiateMVars (← g.getType)) then
      if !b.hasLooseBVars && (← g.withContext <| isDefEq a premise) then
        evalTactic (← `(tactic| intro $(mkIdent `h_bits):ident))
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    unless ty.isAppOfArity ``Implements 7 do
      throwError "asm_exec: the goal must be `Implements prog entry f`, but it is{indentExpr ty}"
    let f := ty.getArg! 4
    let args ← g.withContext <| argBinders f
    let (t, hdf, hmem) := (mkIdent `t, mkIdent `h_df, mkIdent `h_mem)
    -- The stack budget and the number of stack argument words.
    let natArg (i : Nat) : TacticM Nat := do
      let e ← instantiateMVars (ty.getArg! i)
      let e ← if e.nat?.isSome || e.rawNatLit?.isSome then pure e else whnf e
      let some n := e.nat? <|> e.rawNatLit?
        | throwError "asm_exec: the stack budget and the number of stack arguments must be \
            numerals, but one is{indentExpr e}"
      return n
    let (d, k) := (← natArg 5, ← natArg 6)
    -- The object arguments.
    -- A type that mentions an earlier argument (`Handle α`) is not an object type.
    let objArgs ← g.withContext <| args.filterMapM fun (n, α, _, _) => do
        let lctx ← getLCtx
        if α.hasAnyFVar fun v => !(lctx.contains v) then return none
        unless ← isDefEq (← inferType α) (mkSort Level.one) do return none
        return if (← synthInstance? (mkApp (mkConst ``SysVObj) α)).isSome then some n else none
    -- A routine is in the general form when it has an SSE argument or result, an object or
    -- stack argument, a stack budget, constants, or a memory operand; otherwise the frame is only
    -- the caller's and the spec is about the argument registers and `rax` (`Implements.intro`).
    let general ← g.withContext do
      let inst ← instantiateMVars (ty.getArg! 1)
      let sseOrObj := (inst.find? fun e => e.isConst && [``instSysVFnRetSSE, ``instSysVFnArgSSE,
        ``instSysVFnArgSSEPi, ``instSysVFnArgObj, ``instSysVFnArgObjPi].contains e.constName!).isSome
      pure (sseOrObj || k > 0 || d > 0 || !(← memoryFree (ty.getArg! 2)))
    let stackMode := general && (d > 0 || k > 0)
    -- An aligned load: the statement is started with an `…Aligned` form, which gives the
    -- alignment of the constants as `h_align`.
    let aligned ← g.withContext <| alignedLoads (ty.getArg! 2)
    -- 1. The entry state.
    withMsg m!"the entry label is not a label of the program, the stack budget is above \
        `maxStack`, the number of stack arguments is above `maxStackArgs`, or the program has \
        constants" do
      let hal := mkIdent `h_align
      if !objArgs.isEmpty && stackMode then
        if aligned then
          evalTactic (← `(tactic| refine Implements.introObjArgsAligned
            (spec := @fun _ $hal:ident R ra $(mkIdent `sa):ident $(mkIdent `hsa):ident => ?_)))
        else
          evalTactic (← `(tactic| refine Implements.introObjArgs
            (spec := @fun _ R ra $(mkIdent `sa):ident $(mkIdent `hsa):ident => ?_)))
        if k == 0 then
          evalTactic (← `(tactic|
            (have $(mkIdent `h_sa):ident := List.eq_nil_of_length_eq_zero $(mkIdent `hsa):ident
             subst $(mkIdent `h_sa):ident
             clear $(mkIdent `hsa):ident)))
      else if k > 0 then
        if aligned then
          evalTactic (← `(tactic| refine Implements.introArgsAligned
            (spec := @fun _ $hal:ident R ra $(mkIdent `sa):ident $(mkIdent `hsa):ident => ?_)))
        else
          evalTactic (← `(tactic| refine Implements.introArgs
            (spec := @fun _ R ra $(mkIdent `sa):ident $(mkIdent `hsa):ident => ?_)))
      else if !objArgs.isEmpty then
        if aligned then
          evalTactic (← `(tactic| refine Implements.introObjAligned
            (spec := @fun _ $hal:ident R ra => ?_)))
        else
          evalTactic (← `(tactic| refine Implements.introObj (spec := @fun _ R ra => ?_)))
      else if general then
        if aligned then
          evalTactic (← `(tactic| refine Implements.introConstsAligned
            (spec := @fun _ $hal:ident R ra => ?_)))
        else
          evalTactic (← `(tactic| refine Implements.introConsts (spec := @fun _ R ra => ?_)))
      else
        evalTactic (← `(tactic| refine Implements.intro (spec := fun R ra => ?_)))
    -- The stack argument words, as variables `stk₁`, `stk₂`, ….
    if k > 0 then
      let (sa, hsa) := (mkIdent `sa, mkIdent `hsa)
      for i in [1:k+1] do
        let w := mkIdent (Name.mkSimple s!"stk{i.toSubscriptString}")
        evalTactic (← `(tactic|
          (rcases $sa:ident with _ | ⟨$w:ident, $sa:ident⟩
           · exact absurd $hsa:ident (by simp))))
      evalTactic (← `(tactic|
        (rcases $sa:ident with _ | ⟨_, _⟩
         rotate_left
         · exact absurd $hsa:ident (by simp)
         clear $hsa:ident)))
    let mut objFacts := #[]
    if objArgs.isEmpty then
      evalTactic (← `(tactic|
        (rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
         rintro $t:ident ⟨-, $hdf:ident, $hmem:ident⟩)))
    else
      let (mp, hp, hpart) := (mkIdent `m_pre, mkIdent `h_pre, mkIdent `h_part)
      evalTactic (← `(tactic|
        (rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
         rintro $t:ident ⟨⟨-, $hdf:ident, $hmem:ident⟩, $mp:ident, $hp:ident, $hpart:ident⟩)))
      -- No stack arguments: `StackArgs []` is the empty memory.
      if stackMode && k == 0 then
        evalTactic (← `(tactic|
          simp only [AsmExtern.stackArgs_nil, Std.ExtHashMap.emp_sep] at $hmem:ident ⊢))
      objFacts ← introObjects objArgs `h_pre `h_part (stack := stackMode)
    let mut stk : Option StackState := none
    let mut constsRw : Option (TSyntax `tactic) := none
    if general then
      -- The constants, at a literal address, as the first conjunct of the memory. The rows of
      -- the subset check (`Profile.admitsRows`) are used only for the program's shape, which does
      -- not depend on the capability set, so they are checked with every capability: a routine
      -- with BMI2 or ADX rows steps too, also a body whose gate a proof has replaced.
      let g ← getMainGoal
      let (len, bytes) ← g.withContext <| constLiterals (ty.getArg! 2)
      let prog ← g.withContext <| Term.exprToSyntax (ty.getArg! 2)
      let entry ← g.withContext <| Term.exprToSyntax (ty.getArg! 3)
      let len ← g.withContext <| Term.exprToSyntax len
      let bytes ← g.withContext <| Term.exprToSyntax bytes
      let hc := mkIdent `h_consts
      let dS : Term := Syntax.mkNumLit (toString d)
      let kS : Term := Syntax.mkNumLit (toString k)
      withMsg m!"the program is not admitted by the profile with stack budget {d} and \
          {k} stack argument words" do
        evalTactic (← `(tactic|
          have $hc:ident := AsmExtern.FloatStep.consts_frame
            (p := $prog) (entry := $entry) (C :=
            [AsmExtern.Profile.Cap.bmi2, AsmExtern.Profile.Cap.adx]) (S := $dS) (K := $kS)
            (by decide +kernel) $hmem:ident))
      let litRw ← `(tactic|
        rw [show (Profile.code $prog).length = $len from rfl,
          show dataBytes $prog = $bytes by
            rw [AsmExtern.FloatStep.dataBytes_eq_data]; rfl])
      evalTactic (← `(tactic|
        rw [show (Profile.code $prog).length = $len from rfl,
          show dataBytes $prog = $bytes by
            rw [AsmExtern.FloatStep.dataBytes_eq_data]; rfl] at $hc:ident))
      if aligned then
        -- The alignment, at the address of the constants in `h_consts`.
        let hal := mkIdent `h_align
        withMsg m!"could not read the alignment of the constants (`constAlign` of the program is \
            not 16)" do
          evalTactic (← `(tactic|
            (replace $hal:ident := AsmExtern.FloatStep.aligned_at_code (p := $prog) (entry := $entry)
              (C := [AsmExtern.Profile.Cap.bmi2, AsmExtern.Profile.Cap.adx]) (S := $dS) (K := $kS)
              (by decide +kernel) (by decide +kernel)
              $hal:ident
             rw [show (Profile.code $prog).length = $len from rfl] at $hal:ident)))
      if stackMode then
        -- The stack arguments one word per conjunct, and the reservation one owned piece.
        if k > 0 then
          evalTactic (← `(tactic|
            rw [AsmExtern.StackStep.stackArgs_words _ _ (by simp [AsmExtern.maxStackArgs])] at $hc:ident))
          evalTactic (← `(tactic| simp only [AsmExtern.StackStep.Words,
            Std.ExtHashMap.sep_emp, Int.reduceAdd] at $hc:ident))
        if d > 0 then
          evalTactic (← `(tactic| rw [AsmExtern.StackStep.reserve_eq $dS $(← rspStx)
            $(← intStx (-(d : Int))) (by decide)] at $hc:ident))
        let g ← getMainGoal
        let cAtom ← g.withContext do
          let some hd := (← getLCtx).findFromUserName? `h_consts
            | throwError "asm_exec: internal error: no `h_consts`"
          return sepLeft (← instantiateMVars hd.type)
        let pieces : Array Piece :=
          if d > 0 then #[{ off := -(d : Int), len := d, slot := none }] else #[]
        let st0 : StackState := { d := d, k := k, consts := cAtom, fresh := 1, splits := #[], pieces := pieces }
        stk := some st0
        constsRw := some (← `(tactic|
          (rw [AsmExtern.FloatStep.consts_at_code (p := $prog) (entry := $entry)
            (C := [AsmExtern.Profile.Cap.bmi2, AsmExtern.Profile.Cap.adx]) (S := $dS) (K := $kS)
            (by decide +kernel)]
           $litRw:tactic)))
    -- 2. Symbolic execution, to every `ret`.
    let specs ← elabSpecs
    let bounds ← IO.mkRef #[]
    let info ← (← getMainGoal).withContext <| progInfo (ty.getArg! 2)
    let counters ← IO.mkRef {}
    let branches ← IO.mkRef 0
    let rc : RunCtx :=
      { info := info, branches := branches, bounds := bounds, objs := objFacts,
        counters := counters, joins := !stackMode, specs := specs }
    let ends ← tryCatchRuntimeEx (run rc (← getMainGoal) stk [] true 0 {}) fun e => do
      if e.isRuntime then
        throwError "asm_exec: symbolic execution ran out of resources ({e.toMessageData}). \
          Split the routine into blocks (`Block`, `asm_exec using`), or raise `maxHeartbeats`."
      throw e
    let paths := ends.map fun
      | .done g st => (g, st)
      | .stop _ g st => (g, st)
    -- 3. The frame, on every path.
    let fns ← paths.mapM fun (g, st) => frame g st constsRw
    -- 4. The functional goals.
    let unfoldF : Array Ident := match f.getAppFn.constName? with
      | some n => #[mkIdent n]
      | none => #[]
    let mut out := #[]
    for g in fns do
      -- The prototype as a variable while the goal is put in shape: unfolding the encoding of a
      -- result (`SysVScalar.encode`) is definitional, and the kernel, checking it, would
      -- otherwise evaluate the prototype's application.
      let (g, hproto) ← generalizeProto g f
      for g' in ← functional g args counters objArgs general do
        let g' ← substProto g' hproto
        out := out ++
          (← tryClose g' unfoldF (args.filterMap fun (n, _, _, e) => if e then some n else none))
    setGoals ((← bounds.get) ++ out).toList
