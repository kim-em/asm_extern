/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Mathlib.Data.Nat.Bitwise
import AsmExtern
import MathlibFloat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Challenge.ContractReal
import Kraken.Tactics
import X86Float.Theory.ErrorBounds
import X86Float.Theory.RoundBasic
import X86Float.Theory.ClassTables
import X86Float.Literal.RoundNatCorrect

/-! # A correctly rounded cube root

Implement `cbrt`, the cube root on `Float32`, correctly rounded to nearest with ties to even, in
x86-64 assembly. Its code, measured on the linked image, is at most 4 KiB.

Target: at most 3 ns per call in throughput and at most 14 ns per call in latency on an AMD EPYC
(Zen 4), shared VM, measured with `Challenge/bench/run.sh`. For comparison, `cr_cbrtf` at CORE-MATH
e47f6991 (gcc 11.5 -O3 -march=x86-64) measures 4.4 ns and 14.7 ns there. The same `cr_cbrtf` code
ships as `cbrtf` in glibc 2.41 and later. -/

section
-- Masks

namespace AsmExtern.KClean

theorem and_0x80000000 (x : Nat) : x &&& 2147483648 = x / 2147483648 % 2 * 2147483648 := by
  rw [show 2147483648 = 2 ^ 31 from rfl, Nat.and_two_pow]
  have h : x / 2 ^ 31 % 2 = 0 ∨ x / 2 ^ 31 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases h with h | h <;> rw [h] <;> rfl

end AsmExtern.KClean

end

section
-- Frame

-- `kclean`/`knat` stand for simp sets, which one file cannot register and use;
-- written out, not every lemma of a set fires in every call.
set_option linter.unusedSimpArgs false


open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

namespace AsmExtern

/-! ## Cleaning up `kstep`'s output

`kstep` writes a register operand as `BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0)`,
leaves width tests such as `(Width.W64 == Width.W8) = true` unreduced, and states the carry of a
subtraction as `(a - b).unsigned != a.unsigned - b.unsigned` in `Int`. The simp set `kclean`
undoes the first two and states carries as comparisons of `toNat`. -/

namespace KClean


theorem width_beq_W64_W8 : (Width.W64 == Width.W8) = false := rfl
theorem width_beq_W32_W8 : (Width.W32 == Width.W8) = false := rfl

theorem toNat_sub_eq {n : Nat} (a b : BitVec n) :
    (a - b).toNat = if a.toNat < b.toNat then 2 ^ n - b.toNat + a.toNat else a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  split
  · exact Nat.mod_eq_of_lt (by lia)
  · rw [show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by lia, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by lia)]

/-- `kstep` writes a narrow read of a register both as `ofNat w r.toNat` and as
`r.toBitVec.setWidth w`; this makes them the same. -/
theorem ofNat_uint64_toNat (w : Nat) (r : UInt64) :
    BitVec.ofNat w r.toNat = r.toBitVec.setWidth w := BitVec.ofNat_toNat w r.toBitVec

theorem uint64_toNat_mk (x : BitVec 64) : ({ toBitVec := x } : UInt64).toNat = x.toNat := rfl
theorem uint32_toNat_mk (x : BitVec 32) : ({ toBitVec := x } : UInt32).toNat = x.toNat := rfl

theorem toNat_zero {n : Nat} : (BitVec.zero n).toNat = 0 := rfl
theorem toNat_one64 : (1 : BitVec 64).toNat = 1 := rfl

/-- The zero flag of `a - b` (`cmp`). -/
theorem zf_sub {n : Nat} (a b : BitVec n) :
    (a - b == BitVec.zero n) = decide (a.toNat = b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, toNat_sub_eq]
  have := a.isLt; have := b.isLt
  simp only [toNat_zero]
  split <;> lia

/-- The carry (borrow) of `a - b`. -/
theorem borrow_sub {n : Nat} (a b : BitVec n) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, BitVec.unsigned, BitVec.unsigned,
    BitVec.unsigned, toNat_sub_eq]
  split <;> lia

/-- The borrow of `a - b - c` (`sbb`). -/
theorem borrow_sbb {n : Nat} (a b : BitVec (n + 1)) (c : Bool) :
    ((a - b - BitVec.ofNat (n + 1) c.toNat).unsigned != a.unsigned - b.unsigned - (c.toNat : Int)) =
      decide (a.toNat < b.toNat + c.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  have h2 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by lia) 2
  have hcv : (BitVec.ofNat (n + 1) c.toNat).toNat = c.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, BitVec.unsigned, BitVec.unsigned,
    BitVec.unsigned, toNat_sub_eq, toNat_sub_eq, hcv]
  split <;> split <;> lia

/-- The high half of a full 64 × 64-bit product (`mulq`). -/
theorem mul_hi (a b : BitVec 64) :
    BitVec.ofInt 64 ((a.unsigned * b.unsigned) >>> 64) = BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  have : (a.unsigned * b.unsigned) >>> 64 = ((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) := by
    rw [BitVec.unsigned, BitVec.unsigned, Int.shiftRight_eq_div_pow, Int.natCast_ediv,
      Int.natCast_mul]
  rw [this, BitVec.ofInt_natCast]

/-- A 128-bit comparison by `cmp` on the low words and `sbb` on the high words: the borrow out. -/
theorem lt_add_borrow_iff {a₁ a₀ b₁ b₀ : Nat} (ha₀ : a₀ < 2 ^ 64) (hb₀ : b₀ < 2 ^ 64) :
    a₁ < b₁ + (decide (a₀ < b₀)).toNat ↔ a₁ * 2 ^ 64 + a₀ < b₁ * 2 ^ 64 + b₀ := by
  by_cases h : a₀ < b₀ <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
    Bool.toNat_false] <;> lia


theorem ushiftRight_toNat {n : Nat} (x : BitVec n) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]



/-! Masks with literal constants, as `%` and `/`. -/

theorem and_0x7fffffff (x : Nat) : x &&& 2147483647 = x % 2147483648 :=
  Nat.and_two_pow_sub_one_eq_mod x 31
theorem and_0x7fffff (x : Nat) : x &&& 8388607 = x % 8388608 :=
  Nat.and_two_pow_sub_one_eq_mod x 23
theorem and_0x1fffffff (x : Nat) : x &&& 536870911 = x % 536870912 :=
  Nat.and_two_pow_sub_one_eq_mod x 29
theorem or_0x800000 (x : Nat) : x % 8388608 ||| 8388608 = x % 8388608 + 8388608 := by
  have := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt x (show 0 < 2 ^ 23 by decide)) 1
  simp only [Nat.mul_one, show (2:Nat) ^ 23 = 8388608 from rfl] at this
  rw [Nat.or_comm]; lia

end KClean

/-- Normalize the goal after `kstep`: inline the `let`s, clean up (`kclean`), go to `toNat`
(`knat`) and drop the `%`s that do nothing (`lia` side goals, with the extra facts `hs`). -/
syntax "knorm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" at " ident)? : tactic
macro_rules
  | `(tactic| knorm $[[$hs,*]]?) => do
    let hs := hs.getD ⟨#[]⟩
    `(tactic| (
        simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
        try simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
        try simp (disch := lia) only [Nat.mod_mod_of_dvd, Nat.mod_eq_of_lt, $hs,*]))
  | `(tactic| knorm $[[$hs,*]]? at $h:ident) => do
    let hs := hs.getD ⟨#[]⟩
    `(tactic| (
        try simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base] at $h:ident
        try simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod] at $h:ident
        try simp (disch := lia) only [Nat.mod_mod_of_dvd, Nat.mod_eq_of_lt, $hs,*] at $h:ident))

/-- The block of `p` from the program point `start` (an index into `p`) to the points `exits`:
from a state `s` with `P s` at `start`, every execution reaches an exit `k`, in a state `s'` with
`Q k s s'`. An exit may be a `ret` instruction, which the block does not execute. -/
def Blk (p : Program) [WellFormedLayout p] (start : Nat) (exits : List Nat)
    (P : MachineData → Prop) (Q : Nat → MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 p.toExecutable)
    (fun st => ∃ k ∈ exits, st.pc = p.toExecutable.addrOf k ∧ Q k s st.data)
    ⟨s, p.toExecutable.addrOf start⟩

namespace Blk

variable {p : Program} [WellFormedLayout p]

/-- Use a block inside a proof of `Eventually`. -/
theorem apply {start : Nat} {exits : List Nat} {P : MachineData → Prop}
    {Q : Nat → MachineData → MachineData → Prop} (h : Blk p start exits P Q)
    {s : MachineData} (hP : P s) {post : MachineState → Prop}
    (hk : ∀ k ∈ exits, ∀ s', Q k s s' →
      Eventually (step1 p.toExecutable) post ⟨s', p.toExecutable.addrOf k⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf start⟩ :=
  eventually_trans _ _ _ _ (h s hP) fun ⟨s', pc⟩ ⟨k, hk', hpc, hq⟩ => by
    dsimp only at hpc hq
    subst hpc
    exact hk k hk' s' hq

/-- A weaker postcondition and a stronger precondition. -/
theorem mono {start : Nat} {exits : List Nat} {P P' : MachineData → Prop}
    {Q Q' : Nat → MachineData → MachineData → Prop} (h : Blk p start exits P Q)
    (hP : ∀ s, P' s → P s) (hQ : ∀ k ∈ exits, ∀ s s', P' s → Q k s s' → Q' k s s') :
    Blk p start exits P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨k, hk, hpc, hq⟩ => ⟨k, hk, hpc, hQ k hk _ _ hs hq⟩)
    (h s (hP s hs))

/-- Two blocks in sequence: the first ends at `mid`, where the second starts. -/
theorem seq {start mid : Nat} {exits : List Nat} {P P₂ : MachineData → Prop}
    {Q₁ Q₂ : Nat → MachineData → MachineData → Prop}
    (h₁ : Blk p start [mid] P Q₁) (h₂ : Blk p mid exits P₂ Q₂)
    (hm : ∀ s s', P s → Q₁ mid s s' → P₂ s') :
    Blk p start exits P (fun k s s'' => ∃ s', Q₁ mid s s' ∧ Q₂ k s' s'') := fun s hs =>
  eventually_trans _ _ _ _ (h₁ s hs) fun ⟨s', pc⟩ ⟨k, hk, hpc, hq⟩ => by
    simp only [List.mem_singleton] at hk
    subst hk
    dsimp only at hpc hq
    subst hpc
    exact eventually_weaken _ _ _ _ (fun _ ⟨k', hk', hpc', hq'⟩ => ⟨k', hk', hpc', s', hq, hq'⟩)
      (h₂ s' (hm s s' hs hq))

/-- Finish a path at an exit. -/
theorem exit {exits : List Nat} {Q : Nat → MachineData → MachineData → Prop}
    {s s' : MachineData} {k : Nat} (hk : k ∈ exits) (hq : Q k s s') :
    Eventually (step1 p.toExecutable)
      (fun st => ∃ k ∈ exits, st.pc = p.toExecutable.addrOf k ∧ Q k s st.data)
      ⟨s', p.toExecutable.addrOf k⟩ :=
  .done _ ⟨k, hk, rfl, hq⟩

/-- A loop at `head`, by an invariant `Inv s₀ a s` and a ghost `a` decreasing for `r`. -/
theorem loop {α : Sort _} {head : Nat} {exits : List Nat} {P : MachineData → Prop}
    {Q : Nat → MachineData → MachineData → Prop} (Inv : MachineData → α → MachineData → Prop)
    (r : α → α → Prop) (hwf : WellFounded r) (init : ∀ s, P s → ∃ a, Inv s a s)
    (body : ∀ s₀ a, Blk p head (head :: exits) (Inv s₀ a)
      (fun k _ s' => (k = head ∧ ∃ a', r a' a ∧ Inv s₀ a' s') ∨ (k ∈ exits ∧ Q k s₀ s'))) :
    Blk p head exits P Q := by
  intro s₀ hs
  obtain ⟨a₀, h₀⟩ := init s₀ hs
  refine tailrec_loop
    (onLoop := fun a st => st.pc = p.toExecutable.addrOf head ∧ Inv s₀ a st.data)
    (onExit := fun _ st => ∃ k ∈ exits, st.pc = p.toExecutable.addrOf k ∧ Q k s₀ st.data)
    r hwf a₀ ⟨rfl, h₀⟩ ?_ (fun _ h => h)
  rintro a ⟨s, pc⟩ ⟨hpc, hinv⟩
  dsimp only at hpc hinv
  subst hpc
  refine eventually_weaken _ _ _ _ ?_ (body s₀ a s hinv)
  rintro ⟨s', pc'⟩ ⟨k, hk, hpc', hq⟩
  dsimp only at hpc' hq
  rcases hq with ⟨rfl, a', hr, hinv'⟩ | ⟨hk', hq⟩
  · exact .loop a' ⟨hpc', hinv'⟩ hr (fun _ h => h)
  · exact .break ⟨k, hk', hpc', hq⟩

end Blk

end AsmExtern

end

section
-- Prog


open Kraken.X64 Kraken.X64.Stack AsmExtern

namespace CbrtLab

/-! ## The program (claude-cbrt-1b, unchanged) -/

def cbrt_code : Program := ⸨prog|
cbrt:
  movd %xmm0, %eax
  imul $178956970, %rax, %rcx
  movabs $0x428c6f552b000000, %r8
  movabs $0xc7e1c4aa2b000000, %r9
  test %eax, %eax
  cmovs %r9, %r8
  sub %rcx, %r8
  mov %eax, %r10d
  add %r10d, %r10d
  sub $0x1000000, %r10d
  movq %r8, %xmm1
  cmp $0xfe000000, %r10d
  jae .Lold
  cvtss2sd %xmm0, %xmm0
  movaps %xmm1, %xmm2
  mulsd %xmm1, %xmm2
  movaps %xmm0, %xmm3
  mulsd %xmm1, %xmm3
  mulsd %xmm3, %xmm2
  mulsd %xmm1, %xmm3
  movaps %xmm2, %xmm4
  mulsd .LCL(%rip), %xmm4
  addsd .LCD(%rip), %xmm4
  mulsd %xmm3, %xmm4
  movaps %xmm2, %xmm5
  addsd .LP0(%rip), %xmm5
  mulsd %xmm2, %xmm5
  addsd .LQ0(%rip), %xmm5
  movaps %xmm2, %xmm6
  addsd .LP1(%rip), %xmm6
  mulsd %xmm2, %xmm6
  addsd .LQ1(%rip), %xmm6
  movaps %xmm2, %xmm7
  addsd .LP2(%rip), %xmm7
  mulsd %xmm2, %xmm7
  addsd .LQ2(%rip), %xmm7
  mulsd %xmm5, %xmm4
  mulsd %xmm7, %xmm6
  mulsd %xmm6, %xmm4
  movq %xmm4, %rcx
  add $0x10040000, %ecx
  and $0x1fffffff, %ecx
  cmp $0x80000, %ecx
  jb .Lold
  cvtsd2ss %xmm4, %xmm0
  ret
.Lold:
  movd %eax, %xmm0
.Lentry:
  movd %xmm0, %eax
  movl %eax, %ecx
  andl $0x7fffffff, %ecx
  movl %ecx, %edx
  subl $1, %edx
  cmpl $0x7f7fffff, %edx
  jae .Lspecial
  movl %eax, %r8d
  andl $0x80000000, %r8d
  movl %ecx, %edx
  shrl $23, %edx
  andl $0x7fffff, %ecx
  cmpl $1, %edx
  jb .Lsub
  orl $0x800000, %ecx
  addl $23, %edx
.Lmain:
  movl %ecx, %r10d
  subl $12582912, %r10d
  cvtsi2sdl %r10d, %xmm1
  imull $43691, %edx, %r9d
  shrl $17, %r9d
  imull $3, %r9d, %r10d
  subl %r10d, %edx
  addl $76, %r9d
  shll $23, %r9d
  orl %r9d, %r8d
  movl %ecx, %r10d
  addl %r10d, %r10d
  movl %ecx, %r11d
  shll $2, %r11d
  movabsq $0x4170000000000000, %rax
  movabsq $0x417428a2f98d728b, %rsi
  movabsq $0x417965fea53d6e3d, %rdi
  cmpl $1, %edx
  cmovel %r10d, %ecx
  cmoveq %rsi, %rax
  cmpl $2, %edx
  cmovel %r11d, %ecx
  cmoveq %rdi, %rax
  movq %rax, %xmm0
  movq %rcx, %rsi
  shlq $49, %rsi
  movq %rcx, %rdi
  shrq $15, %rdi
  movq %xmm1, %xmm2
  mulsd %xmm1, %xmm2
  movq %xmm2, %xmm3
  mulsd %xmm2, %xmm3
  movq %xmm3, %xmm4
  mulsd %xmm3, %xmm4
  movabsq $0x3e6047c701da3719, %rax
  movq %rax, %xmm5
  mulsd %xmm1, %xmm5
  movabsq $0x3ff250bfe18a641a, %rax
  movq %rax, %xmm10
  addsd %xmm10, %xmm5
  movabsq $0x3b457069fc9392fb, %rax
  movq %rax, %xmm6
  mulsd %xmm1, %xmm6
  movabsq $0xbcccf15e126fd15d, %rax
  movq %rax, %xmm10
  addsd %xmm10, %xmm6
  movabsq $0x3842a45be522e793, %rax
  movq %rax, %xmm7
  mulsd %xmm1, %xmm7
  movabsq $0xb9c3107249d00a88, %rax
  movq %rax, %xmm10
  addsd %xmm10, %xmm7
  movabsq $0x35447c64f5fcd7b0, %rax
  movq %rax, %xmm8
  mulsd %xmm1, %xmm8
  movabsq $0xb6c3020e3379a901, %rax
  movq %rax, %xmm10
  addsd %xmm10, %xmm8
  movabsq $0x325066f3183a5b37, %rax
  movq %rax, %xmm9
  mulsd %xmm1, %xmm9
  movabsq $0xb3ccb07af9890fe3, %rax
  movq %rax, %xmm10
  addsd %xmm10, %xmm9
  mulsd %xmm2, %xmm6
  addsd %xmm6, %xmm5
  mulsd %xmm2, %xmm8
  addsd %xmm8, %xmm7
  mulsd %xmm3, %xmm7
  addsd %xmm7, %xmm5
  mulsd %xmm4, %xmm9
  addsd %xmm9, %xmm5
  mulsd %xmm0, %xmm5
  cvttsd2siq %xmm5, %rcx
  movl $0x1000000, %eax
  cmpq %rax, %rcx
  cmovbq %rax, %rcx
  movl $0x2000000, %eax
  cmpq %rax, %rcx
  cmovaq %rax, %rcx
.Lloop:
  movq %rcx, %rax
  imulq %rcx, %rax
  mulq %rcx
  cmpq %rax, %rsi
  movq %rdi, %r10
  sbbq %rdx, %r10
  jb .Ldec
  movq %rcx, %r9
  addq $1, %r9
  movq %r9, %rax
  imulq %r9, %rax
  mulq %r9
  cmpq %rax, %rsi
  movq %rdi, %r10
  sbbq %rdx, %r10
  jae .Linc
  incq %rcx
  shrq $1, %rcx
  addl %r8d, %ecx
  movd %ecx, %xmm0
  ret
.Ldec:
  decq %rcx
  jmp .Lloop
.Linc:
  movq %r9, %rcx
  jmp .Lloop
.Lsub:
  movl $24, %edx
.Lsubloop:
  cmpl $0x800000, %ecx
  jae .Lmain
  addl %ecx, %ecx
  subl $1, %edx
  jmp .Lsubloop
.Lspecial:
  movl $0x7fc00000, %edx
  cmpl $0x7f800000, %ecx
  cmoval %edx, %eax
  movd %eax, %xmm0
  ret
.LCL:
⸩

def _root_.cbrt_prog : Program := cbrt_code ++
  ([.byteArray ⟨#[199, 199, 109, 101, 168, 17, 140, 192]⟩,
   .label ".LCD",
   .byteArray ⟨#[200, 116, 79, 184, 119, 34, 134, 64]⟩,
   .label ".LP0",
   .byteArray ⟨#[248, 51, 100, 246, 37, 96, 230, 191]⟩,
   .label ".LQ0",
   .byteArray ⟨#[50, 96, 154, 148, 135, 243, 210, 63]⟩,
   .label ".LP1",
   .byteArray ⟨#[184, 168, 67, 13, 243, 186, 191, 191]⟩,
   .label ".LQ1",
   .byteArray ⟨#[230, 117, 79, 187, 86, 252, 179, 63]⟩,
   .label ".LP2",
   .byteArray ⟨#[40, 179, 185, 44, 50, 14, 245, 191]⟩,
   .label ".LQ2",
   .byteArray ⟨#[144, 46, 78, 28, 148, 205, 224, 63]⟩] : Program)


/-! ## The model, one piece per block

The routine has a fast path in binary64 (`cbrt` up to the first `ret`), which gives up by jumping
to `.Lold`, and an exact path from `.Lentry`: special values (`.Lspecial`), normalization of
subnormals (`.Lsub`), the setup of an integer cube root (`.Lmain`) and its correction loop
(`.Lloop`). Each block has a piece of the model below. -/

open X86Float

/-- The constants after the code, as binary64 encodings. -/
def kCL : BitVec 64 := 0xc08c11a8656dc7c7#64
def kCD : BitVec 64 := 0x40862277b84f74c8#64
def kP0 : BitVec 64 := 0xbfe66025f66433f8#64
def kQ0 : BitVec 64 := 0x3fd2f387949a6032#64
def kP1 : BitVec 64 := 0xbfbfbaf30d43a8b8#64
def kQ1 : BitVec 64 := 0x3fb3fc56bb4f75e6#64
def kP2 : BitVec 64 := 0xbff50e322cb9b328#64
def kQ2 : BitVec 64 := 0x3fe0cd941c4e2e90#64

/-- The fast path's range test: `x` is a normal number (`2|b| - 2^24 < 2^32 - 2^25`). -/
def inRange (b : BitVec 32) : Bool := b + b - 0x1000000#32 < 0xfe000000#32

/-- The seed, a binary64 encoding near `x^(-1/3)` with the sign of `x`, by integer arithmetic. -/
def seed (b : BitVec 32) : BitVec 64 :=
  (if b.msb then 0xc7e1c4aa2b000000#64 else 0x428c6f552b000000#64) - b.setWidth 64 * 178956970#64

/-- One monic quadratic `(z + P) z + Q`, as computed. -/
def quad (z P Q : BitVec 64) : BitVec 64 := F64.add (F64.mul (F64.add z P) z) Q

/-- The fast path's binary64 approximation `y` of `∛x`, in the order of the program's operations:
`z = V²·(xV) ≈ x V³` and `y = (z·CL + CD)·(xV·V) · q₀(z) · (q₁(z) q₂(z))`. -/
def fastY (b : BitVec 32) : BitVec 64 :=
  let X := F32.toF64 b
  let V := seed b
  let a := F64.mul X V
  let z := F64.mul (F64.mul V V) a
  let L := F64.mul (F64.add (F64.mul z kCL) kCD) (F64.mul a V)
  F64.mul (F64.mul L (quad z kP0 kQ0)) (F64.mul (quad z kP1 kQ1) (quad z kP2 kQ2))

/-- The rounding test: the 29 bits that the conversion to binary32 drops are at least `2^18`
away from the half-way pattern `2^28`. -/
def roundsSafely (y : BitVec 64) : Bool :=
  0x80000#32 ≤ (y.setWidth 32 + 0x10040000#32) &&& 0x1fffffff#32

/-- The fast path: the result, or `none` when it hands over to the exact path. -/
def fast (b : BitVec 32) : Option (BitVec 32) :=
  if inRange b && roundsSafely (fastY b) then some (F64.toF32 (fastY b)) else none

/-- The integer cube root: the largest `r` with `r³ ≤ n` (a binary search; only its
specification `icbrt_spec` matters). -/
def icbrtGo (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid * mid ≤ n then icbrtGo n fuel mid hi else icbrtGo n fuel lo mid

def icbrt (n : Nat) : Nat := icbrtGo n (n + 1) 0 (n + 1)

/-- `.Lmain` and `.Lloop`: for the sign bit `s`, the significand `2^23 ≤ m < 2^24` and the
exponent `T` (the input is `m · 2^(T - 173)`), the result is the binary32 encoding with sign `s`,
exponent field `T/3 + 76` and significand `⌊c/2⌉` for `c = ⌊∛(m · 2^(49 + T mod 3))⌋`. -/
def mainBits (s m T : Nat) : Nat :=
  s + (T / 3 + 76) * 2 ^ 23 + (icbrt (m * 2 ^ (49 + T % 3)) + 1) / 2

/-- `.Lsub`: a subnormal significand `0 < f < 2^23`, shifted up to `[2^23, 2^24)`, and its
exponent. -/
def normSub (f : Nat) : Nat × Nat := (f * 2 ^ (23 - Nat.log2 f), 1 + Nat.log2 f)

/-- The exact path, from `.Lentry`, on the bits `b` of `x` (with `a = |b|`). -/
def exact (b : Nat) : Nat :=
  let a := b % 2 ^ 31
  if a = 0 ∨ 0x7f800000 ≤ a then (if 0x7f800000 < a then 0x7fc00000 else b)
  else
    let s := b / 2 ^ 31 * 2 ^ 31
    if a / 2 ^ 23 = 0 then mainBits s (normSub (a % 2 ^ 23)).1 (normSub (a % 2 ^ 23)).2
    else mainBits s (a % 2 ^ 23 + 2 ^ 23) (a / 2 ^ 23 + 23)

/-- The routine on the bits of its argument. -/
def cbrtBits (b : BitVec 32) : BitVec 32 :=
  (fast b).getD (BitVec.ofNat 32 (exact b.toNat))

end CbrtLab

open CbrtLab in
def cbrt_prototype (x : Float32) : Float32 := Float32.ofBits (.ofBitVec (cbrtBits x.toBits.toBitVec))

end

section
-- Icbrt

/-! # The integer cube root -/

namespace CbrtLab

theorem cube_le_cube {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem cube_lt_cube {a b : Nat} (h : a < b) : a * a * a < b * b * b :=
  Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h h) h

theorem lt_of_cube_lt_cube {a b : Nat} (h : a * a * a < b * b * b) : a < b :=
  Nat.lt_of_not_le fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (cube_le_cube h'))

theorem le_of_cube_le_cube {a b : Nat} (h : a * a * a ≤ b * b * b) : a ≤ b :=
  Nat.le_of_not_lt fun h' => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h (cube_lt_cube h'))

theorem icbrtGo_spec (n : Nat) : ∀ fuel lo hi, lo * lo * lo ≤ n → n < hi * hi * hi →
    hi - lo ≤ 2 ^ fuel →
    icbrtGo n fuel lo hi * icbrtGo n fuel lo hi * icbrtGo n fuel lo hi ≤ n ∧
      n < (icbrtGo n fuel lo hi + 1) * (icbrtGo n fuel lo hi + 1) * (icbrtGo n fuel lo hi + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hhi hd
    have hlt : lo < hi := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt hlo hhi)
    have : hi = lo + 1 := by simp at hd; lia
    subst this
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hlo hhi hd
    have hlt : lo < hi := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt hlo hhi)
    simp only [icbrtGo]
    split
    · have : hi = lo + 1 := by lia
      subst this
      exact ⟨hlo, hhi⟩
    · rw [Nat.pow_succ] at hd
      split
      · exact ih _ _ (by assumption) hhi (by lia)
      · exact ih _ _ hlo (Nat.lt_of_not_le (by assumption)) (by lia)

theorem icbrt_spec (n : Nat) :
    icbrt n * icbrt n * icbrt n ≤ n ∧ n < (icbrt n + 1) * (icbrt n + 1) * (icbrt n + 1) := by
  apply icbrtGo_spec
  · simp
  · have h1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by lia)
    have h2 : (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) :=
      Nat.le_mul_of_pos_right _ (by lia)
    lia
  · have := Nat.lt_two_pow_self (n := n + 1)
    lia

theorem icbrt_unique {n r : Nat} (h1 : r * r * r ≤ n) (h2 : n < (r + 1) * (r + 1) * (r + 1)) :
    icbrt n = r := by
  have ⟨s1, s2⟩ := icbrt_spec n
  have a : icbrt n < r + 1 := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt s1 h2)
  have b : r < icbrt n + 1 := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt h1 s2)
  lia

end CbrtLab

end

section
-- Machine

-- `kclean`/`knat` stand for simp sets, which one file cannot register and use;
-- written out, not every lemma of a set fires in every call.
set_option linter.unusedSimpArgs false

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

-- Mathlib's linter objects to the layout instance that every Kraken proof assumes.
set_option linter.concreteInstances false

namespace CbrtLab

/-! ## `.Lloop`: the correction loop of the integer cube root -/

/-- The 128-bit number `rdi:rsi`. -/
def wide (s : MachineData) : Nat := s.regs.rdi.toNat * 2 ^ 64 + s.regs.rsi.toNat

/-- The distance from `g` to `c`, which the loop decreases. -/
def dist (c g : Nat) : Nat := if g ≤ c then c - g else g - c

/-- The loop invariant: `c = rcx` in `[2^24, 2^25]`, and `rsi`, `rdi`, `r8` as at entry. -/
structure LoopInv (s₀ : MachineData) (c : Nat) (s : MachineData) : Prop where
  keeps : Keeps s₀ s
  rsi : s.regs.rsi = s₀.regs.rsi
  rdi : s.regs.rdi = s₀.regs.rdi
  r8 : s.regs.r8 = s₀.regs.r8
  rcx : s.regs.rcx.toNat = c
  lo : 2 ^ 24 ≤ c
  hi : c ≤ 2 ^ 25

/-- The cube of `c < 2^26`, as `imul` and `mul` compute it: the low and the high word. -/
theorem cube_words (c : Nat) (hc : c < 2 ^ 26) :
    (BitVec.ofNat 64 ((BitVec.ofNat 64 (c * c % 2 ^ 64)).toNat * c % 2 ^ 64)).toNat =
      c * c * c % 2 ^ 64 ∧
    (BitVec.ofNat 64 ((BitVec.ofNat 64 (c * c % 2 ^ 64)).toNat * c / 2 ^ 64)).toNat =
      c * c * c / 2 ^ 64 := by
  have h2 : c * c < 2 ^ 52 := by have := Nat.mul_lt_mul'' hc hc; lia
  have h3 : c * c * c < 2 ^ 78 := by have := Nat.mul_lt_mul'' h2 hc; lia
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c * c < 2 ^ 64 by lia)]
  constructor
  · exact Nat.mod_mod _ _
  · exact Nat.mod_eq_of_lt (by lia)

variable [WellFormedLayout cbrt_prog]

theorem loop_body (s₀ : MachineData) (N g : Nat) :
    Blk cbrt_prog 147 [147, 168] (fun s => N = wide s₀ ∧ 2 ^ 72 ≤ N ∧ N < 2 ^ 75 ∧ LoopInv s₀ g s)
      (fun k _ s' => (k = 147 ∧ ∃ g', InvImage (· < ·) (dist (icbrt N)) g' g ∧ LoopInv s₀ g' s') ∨
        (k ∈ [168] ∧ Keeps s₀ s' ∧
          (xmmOf s' .mm0).setWidth 32 = BitVec.ofNat 32 (s₀.regs.r8.toNat + (icbrt N + 1) / 2))) := by
  rintro s ⟨hN, hN1, hN2, h⟩
  have hc26 : g < 2 ^ 26 := by have := h.hi; lia
  have hNs : s.regs.rdi.toNat * 2 ^ 64 + s.regs.rsi.toNat = N := by rw [h.rdi, h.rsi]; exact hN.symm
  have hsi := s.regs.rsi.toNat_lt_size
  sym => kstep 7; tactic =>
  have hcx : s.regs.rcx.toBitVec.toNat = g := h.rcx
  have hsi' : s.regs.rsi.toBitVec.toNat < 2 ^ 64 := hsi
  have hNs' : s.regs.rdi.toBitVec.toNat * 2 ^ 64 + s.regs.rsi.toBitVec.toNat = N := hNs
  have ⟨hc1, hc2⟩ := icbrt_spec N
  simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base, BitVec.toNat_mul]
  simp only [hcx, (cube_words g hc26).1, (cube_words g hc26).2,
    KClean.lt_add_borrow_iff hsi' (Nat.mod_lt _ (by decide)), hNs', Nat.div_add_mod']
  split
  · -- `c³ > N`: `.Ldec`
    rename_i hlt
    simp only [decide_eq_true_eq] at hlt
    have hg : 2 ^ 24 < g := lt_of_cube_lt_cube (by
      show 2 ^ 24 * 2 ^ 24 * 2 ^ 24 < _; lia)
    have hcr : icbrt N < g := lt_of_cube_lt_cube (by lia)
    sym => kstep 2; tactic =>
    refine .done _ ⟨147, List.mem_cons_self .., rfl, ?_⟩
    refine Or.inl ⟨rfl, g - 1, ?_, ⟨h.keeps.trans ?_, h.rsi, h.rdi, h.r8, ?_, ?_, ?_⟩⟩
    · simp only [InvImage, dist]; split <;> split <;> lia
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base, BitVec.toNat_sub, hcx,
        BitVec.toNat_ofNat]
      lia
    · have := h.lo; lia
    · have := h.hi; lia
  · -- `c³ ≤ N`: test `c + 1`
    rename_i hge
    simp only [decide_eq_true_eq, Nat.not_lt] at hge
    have hc1' : g + 1 < 2 ^ 26 := by have := h.hi; lia
    sym => kstep 9; tactic =>
    simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base, BitVec.toNat_mul]
    have hr9 : (1#64 + s.regs.rcx.toBitVec).toNat = g + 1 := by
      rw [BitVec.toNat_add, hcx]; simp; lia
    simp only [hr9, (cube_words (g + 1) hc1').1, (cube_words (g + 1) hc1').2,
      KClean.lt_add_borrow_iff hsi' (Nat.mod_lt _ (by decide)), hNs', Nat.div_add_mod']
    split
    · -- `(c + 1)³ ≤ N`: `.Linc`
      rename_i hle
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hle
      have h25 : g + 1 < 2 ^ 25 := lt_of_cube_lt_cube (by
        show _ < 2 ^ 25 * 2 ^ 25 * 2 ^ 25; lia)
      have hcr : g + 1 < icbrt N + 1 := lt_of_cube_lt_cube (by lia)
      sym => kstep 2; tactic =>
      refine .done _ ⟨147, List.mem_cons_self .., rfl, ?_⟩
      refine Or.inl ⟨rfl, g + 1, ?_, ⟨h.keeps.trans ?_, h.rsi, h.rdi, h.r8, ?_, ?_, ?_⟩⟩
      · simp only [InvImage, dist]; split <;> split <;> lia
      · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base, hr9, BitVec.toNat_ofNat]; lia
      · have := h.lo; lia
      · lia
    · -- `c³ ≤ N < (c + 1)³`: `c = ⌊∛N⌋`, round and return
      rename_i hlt
      simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hlt
      have hc : icbrt N = g := icbrt_unique (by lia) hlt
      sym => kstep 4; tactic =>
      refine .done _ ⟨168, by simp, rfl, ?_⟩
      refine Or.inr ⟨by simp, h.keeps.trans ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
      simp (config := { zetaDelta := true }) (disch := decide) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base,
        BitVec.setWidth_setWidth_of_le]
      have hsh : ((s.regs.rcx.toBitVec + 1).ushiftRight 1).toNat = (g + 1) / 2 := by
        change ((s.regs.rcx.toBitVec + 1) >>> 1).toNat = _
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hcx, Nat.shiftRight_eq_div_pow,
          KClean.toNat_one64, Nat.mod_eq_of_lt (by lia)]
      have h8 : s.regs.r8.toBitVec.toNat = s₀.regs.r8.toNat := by rw [h.r8]; rfl
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hsh, h8, BitVec.toNat_ofNat, hc]
      lia

/-- `.Lloop`: from any start `2^24 ≤ c ≤ 2^25`, the loop finds `⌊∛N⌋` for `N = rdi:rsi` in
`[2^72, 2^75)`, rounds it to `⌊∛N⌉/2` and returns it plus `r8` in `xmm0`. -/
theorem loop_spec : Blk cbrt_prog 147 [168]
    (fun s => 2 ^ 72 ≤ wide s ∧ wide s < 2 ^ 75 ∧ 2 ^ 24 ≤ s.regs.rcx.toNat ∧ s.regs.rcx.toNat ≤ 2 ^ 25)
    (fun _ s₀ s' => Keeps s₀ s' ∧
      (xmmOf s' .mm0).setWidth 32 = BitVec.ofNat 32 (s₀.regs.r8.toNat + (icbrt (wide s₀) + 1) / 2)) := by
  -- The ghost is `(N, c)`: the measure may not depend on the entry state.
  refine Blk.loop (fun s₀ (a : Nat × Nat) s => a.1 = wide s₀ ∧ 2 ^ 72 ≤ a.1 ∧ a.1 < 2 ^ 75 ∧
      LoopInv s₀ a.2 s)
    (InvImage (· < ·) fun a => dist (icbrt a.1) a.2) (InvImage.wf _ Nat.lt_wfRel.wf) ?_ ?_
  · rintro s ⟨h1, h2, h3, h4⟩
    exact ⟨(wide s, s.regs.rcx.toNat), rfl, h1, h2, Keeps.refl s, rfl, rfl, rfl, rfl, h3, h4⟩
  · intro s₀ ⟨N, g⟩
    refine Blk.mono (loop_body s₀ N g) (fun _ h => h) ?_
    rintro k hk s s' ⟨rfl, h1, h2, -⟩ (⟨rfl, g', hr, h'⟩ | ⟨hk', hq⟩)
    · exact .inl ⟨rfl, (wide s₀, g'), hr, rfl, h1, h2, h'⟩
    · exact .inr ⟨hk', hq⟩

/-! ## `.Lmain`: the setup of the integer cube root -/

/-- The general-purpose registers `rsi`, `rdi` and `r8` are those of `s`. -/
structure KeepsArgs (s s' : MachineData) : Prop where
  keeps : Keeps s s'
  rsi : s'.regs.rsi = s.regs.rsi
  rdi : s'.regs.rdi = s.regs.rdi
  r8 : s'.regs.r8 = s.regs.r8

/-- The starting guess of `.Lmain`, in binary64 (whose value does not matter: the loop corrects
any start in `[2^24, 2^25]`). -/
theorem guess_spec : Blk cbrt_prog 95 [141] (fun _ => True) (fun _ s s' => KeepsArgs s s') := by
  intro s _
  sym => kstep 46; tactic =>
  exact .done _ ⟨141, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

omit [WellFormedLayout cbrt_prog] in
/-- Division by 3 as a multiplication and a shift. -/
theorem div3_magic (a : Nat) (h : a < 2 ^ 16) : a * 43691 / 131072 = a / 3 := by
  have := Nat.div_add_mod a 3
  have := Nat.mod_lt a (show 3 > 0 by decide)
  apply Nat.div_eq_of_lt_le <;> lia

omit [WellFormedLayout cbrt_prog] in
/-- The sign bit and a value below it, `or`ed. -/
theorem sign_or {s b : Nat} (hs : s = 0 ∨ s = 2 ^ 31) (hb : b < 2 ^ 31) : s ||| b = s + b := by
  rcases hs with rfl | rfl
  · simp
  · simpa using (Nat.two_pow_add_eq_or_of_lt hb 1).symm

/-- `.Lmain`, first part: `T mod 3` in `rdx` and the sign and exponent field in `r8`, with
`T / 3` computed as `(43691 T) >> 17`. -/
theorem exp_spec : Blk cbrt_prog 66 [77]
    (fun s => s.regs.rdx.toNat ≤ 277 ∧ (s.regs.r8.toNat = 0 ∨ s.regs.r8.toNat = 2 ^ 31))
    (fun _ s s' => Keeps s s' ∧ s'.regs.rcx = s.regs.rcx ∧
      s'.regs.rdx.toNat = s.regs.rdx.toNat % 3 ∧
      s'.regs.r8.toNat = s.regs.r8.toNat + (s.regs.rdx.toNat / 3 + 76) * 2 ^ 23) := by
  rintro s ⟨hT, hs⟩
  sym => kstep 10; tactic =>
  refine .done _ ⟨77, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
    simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
    simp (disch := lia) only [Nat.mod_eq_of_lt, div3_magic]
    lia
  · simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
    simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
    simp (disch := lia) only [Nat.mod_eq_of_lt, div3_magic]
    rw [sign_or hs (by lia)]
    lia

/-- `.Lmain`, second part: `m' = m · 2^r` for `r = T mod 3` (by `cmov`), and `N = m' · 2^49` in
`rdi:rsi`. -/
theorem wide_spec : Blk cbrt_prog 77 [95]
    (fun s => s.regs.rcx.toNat < 2 ^ 24 ∧ s.regs.rdx.toNat < 3)
    (fun _ s s' => Keeps s s' ∧ s'.regs.r8 = s.regs.r8 ∧
      wide s' = s.regs.rcx.toNat * 2 ^ (49 + s.regs.rdx.toNat)) := by
  rintro s ⟨hm, hr⟩
  sym => kstep 18; tactic =>
  refine .done _ ⟨95, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base, wide]
  simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
  obtain h | h | h : s.regs.rdx.toNat = 0 ∨ s.regs.rdx.toNat = 1 ∨ s.regs.rdx.toNat = 2 := by lia
  all_goals
    simp (config := { decide := true }) only [h, Nat.reduceAdd, Nat.reduceMod,
      ite_true, ite_false, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
    simp (disch := lia) only [Nat.mod_eq_of_lt]
    lia

/-- `.Lmain`, the clamp of the guess to `[2^24, 2^25]`. -/
theorem clamp_spec : Blk cbrt_prog 141 [147] (fun _ => True)
    (fun _ s s' => KeepsArgs s s' ∧ 2 ^ 24 ≤ s'.regs.rcx.toNat ∧ s'.regs.rcx.toNat ≤ 2 ^ 25) := by
  intro s _
  sym => kstep 6; tactic =>
  refine .done _ ⟨147, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩, ?_⟩
  simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
  simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
  split <;> split <;> rename_i h1 h2 <;>
    simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h1 h2 ⊢ <;> lia

/-- `.Lmain` and `.Lloop`: with `rcx = m`, `rdx = T` and the sign `s` in `r8`, return
`mainBits s m T`. -/
theorem main_spec : Blk cbrt_prog 66 [168]
    (fun s => 2 ^ 23 ≤ s.regs.rcx.toNat ∧ s.regs.rcx.toNat < 2 ^ 24 ∧ s.regs.rdx.toNat ≤ 277 ∧
      (s.regs.r8.toNat = 0 ∨ s.regs.r8.toNat = 2 ^ 31))
    (fun _ s s' => Keeps s s' ∧ (xmmOf s' .mm0).setWidth 32 =
      BitVec.ofNat 32 (mainBits s.regs.r8.toNat s.regs.rcx.toNat s.regs.rdx.toNat)) := by
  rintro s ⟨hm1, hm2, hT, hs⟩
  refine exp_spec.apply ⟨hT, hs⟩ ?_
  rintro _ hk s₁ ⟨k₁, hcx₁, hdx₁, h8₁⟩
  obtain rfl := List.mem_singleton.1 hk
  refine wide_spec.apply ⟨by rw [hcx₁]; lia, by rw [hdx₁]; lia⟩ ?_
  rintro _ hk s₂ ⟨k₂, h8₂, hN₂⟩
  obtain rfl := List.mem_singleton.1 hk
  refine guess_spec.apply trivial ?_
  rintro _ hk s₃ h₃
  obtain rfl := List.mem_singleton.1 hk
  refine clamp_spec.apply trivial ?_
  rintro _ hk s₄ ⟨h₄, hc₄⟩
  obtain rfl := List.mem_singleton.1 hk
  have hN : wide s₄ = s.regs.rcx.toNat * 2 ^ (49 + s.regs.rdx.toNat % 3) := by
    rw [wide, h₄.rsi, h₄.rdi, h₃.rsi, h₃.rdi, ← wide, hN₂, hcx₁, hdx₁]
  have hp : 2 ^ (49 + s.regs.rdx.toNat % 3) ≤ 2 ^ 51 := Nat.pow_le_pow_right (by decide) (by lia)
  have hp' : 2 ^ 49 ≤ 2 ^ (49 + s.regs.rdx.toNat % 3) := Nat.pow_le_pow_right (by decide) (by lia)
  refine loop_spec.apply ⟨?_, ?_, hc₄⟩ ?_
  · rw [hN]; calc 2 ^ 72 = 2 ^ 23 * 2 ^ 49 := by norm_num
      _ ≤ _ := Nat.mul_le_mul hm1 hp'
  · rw [hN]; calc _ < 2 ^ 24 * 2 ^ 51 := Nat.mul_lt_mul_of_lt_of_le hm2 hp (by positivity)
      _ = 2 ^ 75 := by norm_num
  rintro _ hk s₅ ⟨k₅, hout⟩
  obtain rfl := List.mem_singleton.1 hk
  refine .done _ ⟨168, List.mem_singleton_self _, rfl,
    k₁.trans (k₂.trans (h₃.keeps.trans (h₄.keeps.trans k₅))), ?_⟩
  rw [hout, hN, h₄.r8, h₃.r8, h8₂, h8₁, mainBits]

/-! ## `.Lsub`: normalizing a subnormal significand -/

omit [WellFormedLayout cbrt_prog] in
/-- The shift that brings `0 < f` into `[2^23, 2^24)` is `23 - log₂ f`. -/
theorem log2_of_normalized {f j : Nat} (hf : 0 < f) (h1 : 2 ^ 23 ≤ f * 2 ^ j)
    (h2 : f * 2 ^ j < 2 ^ 24) : j ≤ 23 ∧ Nat.log2 f = 23 - j := by
  have hj : j ≤ 23 := by
    refine Nat.le_of_not_lt fun h => ?_
    have : 2 ^ 24 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h
    have : 2 ^ j ≤ f * 2 ^ j := Nat.le_mul_of_pos_left _ hf
    lia
  refine ⟨hj, ?_⟩
  rw [Nat.log2_eq_iff (by lia)]
  have e1 : 2 ^ 23 = 2 ^ (23 - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; lia
  have e2 : 2 ^ 24 = 2 ^ (23 - j + 1) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; lia
  have hp : 0 < 2 ^ j := Nat.two_pow_pos _
  constructor
  · rw [e1] at h1; exact Nat.le_of_mul_le_mul_right h1 hp
  · rw [e2] at h2; exact Nat.lt_of_mul_lt_mul_right h2

/-- The invariant of `.Lsubloop`: `rcx = f · 2^(24 - g)` below `2^24` and `rdx = g`. -/
structure SubInv (f : Nat) (s₀ : MachineData) (g : Nat) (s : MachineData) : Prop where
  keeps : Keeps s₀ s
  r8 : s.regs.r8 = s₀.regs.r8
  rdx : s.regs.rdx.toNat = g
  rcx : s.regs.rcx.toNat = f * 2 ^ (24 - g)
  lo : 1 ≤ g
  hi : g ≤ 24
  small : f * 2 ^ (24 - g) < 2 ^ 24

theorem subloop_body (f : Nat) (hf : 0 < f) (s₀ : MachineData) (g : Nat) :
    Blk cbrt_prog 177 [177, 66] (SubInv f s₀ g)
      (fun k _ s' => (k = 177 ∧ ∃ g', g' < g ∧ SubInv f s₀ g' s') ∨
        (k ∈ [66] ∧ Keeps s₀ s' ∧ s'.regs.r8 = s₀.regs.r8 ∧
          s'.regs.rcx.toNat = (normSub f).1 ∧ s'.regs.rdx.toNat = (normSub f).2)) := by
  intro s h
  have hcx : s.regs.rcx.toBitVec.toNat = f * 2 ^ (24 - g) := h.rcx
  have hdx : s.regs.rdx.toBitVec.toNat = g := h.rdx
  have hsm := h.small
  sym => kstep 2; tactic =>
  simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
  simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod, hcx]
  split
  · -- `rcx ≥ 2^23`: normalized; on to `.Lmain`
    rename_i hge
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod] at hge
    simp (disch := lia) only [Nat.mod_eq_of_lt] at hge
    obtain ⟨-, hl⟩ := log2_of_normalized hf (by lia) hsm
    sym => kstep 0; tactic =>
    refine .done _ ⟨66, by simp, rfl, .inr ⟨by simp,
      h.keeps.trans ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, h.r8, ?_, ?_⟩⟩
    · rw [h.rcx, normSub, hl, show 23 - (23 - (24 - g)) = 24 - g by have := h.hi; have := h.lo; lia]
    · rw [h.rdx, normSub, hl]; have := h.hi; have := h.lo; lia
  · rename_i hlt
    simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod] at hlt
    simp (disch := lia) only [Nat.mod_eq_of_lt] at hlt
    have hg : 2 ≤ g := by
      have := h.lo
      refine Nat.le_of_not_lt fun h1 => ?_
      have hg1 : g = 1 := by lia
      rw [hg1] at hlt
      have : 2 ^ 23 ≤ f * 2 ^ 23 := Nat.le_mul_of_pos_left _ hf
      lia
    have hp : f * 2 ^ (24 - (g - 1)) = 2 * (f * 2 ^ (24 - g)) := by
      rw [show 24 - (g - 1) = 24 - g + 1 by have := h.hi; lia, Nat.pow_succ]; ring
    sym => kstep 3; tactic =>
    refine .done _ ⟨177, by simp, rfl, .inl ⟨rfl, g - 1, by lia,
      ⟨h.keeps.trans ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, h.r8, ?_, ?_, by lia,
        by have := h.hi; lia, by lia⟩⟩⟩
    · simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
      simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod, hdx]
      have := h.hi
      lia
    · simp (config := { zetaDelta := true }) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base]
      simp only [AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod, hcx, hp]
      lia

/-- `.Lsub`: shift a subnormal significand `0 < f < 2^23` (in `rcx`) up to `[2^23, 2^24)`,
counting the exponent in `rdx`; then on to `.Lmain`. -/
theorem sub_spec : Blk cbrt_prog 175 [66]
    (fun s => 0 < s.regs.rcx.toNat ∧ s.regs.rcx.toNat < 2 ^ 23)
    (fun _ s s' => Keeps s s' ∧ s'.regs.r8 = s.regs.r8 ∧
      s'.regs.rcx.toNat = (normSub s.regs.rcx.toNat).1 ∧
      s'.regs.rdx.toNat = (normSub s.regs.rcx.toNat).2) := by
  rintro s ⟨hf, hf2⟩
  sym => kstep 1; tactic =>
  have loop : Blk cbrt_prog 177 [66] (SubInv s.regs.rcx.toNat s 24)
      (fun _ _ s' => Keeps s s' ∧ s'.regs.r8 = s.regs.r8 ∧
        s'.regs.rcx.toNat = (normSub s.regs.rcx.toNat).1 ∧
        s'.regs.rdx.toNat = (normSub s.regs.rcx.toNat).2) := by
    refine Blk.loop (fun s₀ (g : Nat) s' => SubInv s.regs.rcx.toNat s g s') (· < ·)
      Nat.lt_wfRel.wf (fun s' h => ⟨24, h⟩) fun s₀ g => ?_
    refine Blk.mono (subloop_body _ hf s g) (fun _ h => h) ?_
    intro k hk s₁ s' _ hq
    rcases hq with ⟨rfl, g', hg, h'⟩ | ⟨hk', hq⟩
    · exact .inl ⟨rfl, g', hg, h'⟩
    · exact .inr ⟨hk', hq⟩
  refine Blk.apply loop ?_ ?_
  · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, by simp, by decide, le_refl _,
      by simp; lia⟩
  rintro _ hk s' hq
  obtain rfl := List.mem_singleton.1 hk
  exact .done _ ⟨66, List.mem_singleton_self _, rfl, hq⟩

/-! ## `.Lentry` and `.Lspecial`: classify the input -/

/-- The bits of a `Float32` argument in `xmm0`. -/
def arg (s : MachineData) : BitVec 32 := (xmmOf s .mm0).setWidth 32

/-- `.Lentry`: with `b` in `xmm0` and `a = |b|`, either a zero, infinity or NaN (to
`.Lspecial`, with `b` in `eax` and `a` in `ecx`), or a subnormal (to `.Lsub`, with its
significand in `rcx`), or a normal (to `.Lmain`, with its significand and exponent), and the sign
in `r8`. -/
theorem entry_spec : Blk cbrt_prog 49 [183, 175, 66] (fun _ => True)
    (fun k s s' => Keeps s s' ∧
      let b := (arg s).toNat
      let a := b % 2 ^ 31
      (k = 183 ∧ (a = 0 ∨ 0x7f800000 ≤ a) ∧ s'.regs.rax.toNat % 2 ^ 32 = b ∧
        s'.regs.rcx.toNat % 2 ^ 32 = a) ∨
      (¬(a = 0 ∨ 0x7f800000 ≤ a) ∧ s'.regs.r8.toNat = b / 2 ^ 31 * 2 ^ 31 ∧
        ((k = 175 ∧ a / 2 ^ 23 = 0 ∧ s'.regs.rcx.toNat = a % 2 ^ 23) ∨
         (k = 66 ∧ a / 2 ^ 23 ≠ 0 ∧ s'.regs.rcx.toNat = a % 2 ^ 23 + 2 ^ 23 ∧
           s'.regs.rdx.toNat = a / 2 ^ 23 + 23)))) := by
  intro s _
  have hb : (s.zmms.get512 RegMm.mm0).toNat % 4294967296 = (arg s).toNat := by
    simp only [arg, xmmOf, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
    exact (Nat.mod_mod_of_dvd _ (by decide)).symm
  have hb32 := (arg s).isLt
  sym => kstep 7; tactic =>
  knorm [hb]
  split
  · rename_i hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    sym => kstep 0; tactic =>
    refine .done _ ⟨183, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
      .inl ⟨rfl, by lia, ?_, ?_⟩⟩
    · knorm [hb]
    · knorm [hb]
  · rename_i hc
    simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hc
    sym => kstep 7; tactic =>
    knorm [hb]
    split
    · rename_i he
      simp only [decide_eq_true_eq] at he
      sym => kstep 0; tactic =>
      refine .done _ ⟨175, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        .inr ⟨by lia, ?_, .inl ⟨rfl, by lia, ?_⟩⟩⟩
      · knorm [hb]
      · (knorm [hb]; lia)
    · rename_i he
      simp only [decide_eq_true_eq] at he
      sym => kstep 2; tactic =>
      refine .done _ ⟨66, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        .inr ⟨by lia, ?_, .inr ⟨rfl, by lia, ?_, ?_⟩⟩⟩
      · knorm [hb]
      · have := KClean.or_0x800000 (arg s).toNat
        knorm [hb]; lia
      · knorm [hb]; lia

/-- `.Lspecial`: zeros and infinities are their own cube roots; a NaN becomes the canonical NaN. -/
theorem special_spec (b a : Nat) : Blk cbrt_prog 183 [188]
    (fun s => s.regs.rax.toNat % 2 ^ 32 = b ∧ s.regs.rcx.toNat % 2 ^ 32 = a)
    (fun _ s s' => Keeps s s' ∧
      (xmmOf s' .mm0).setWidth 32 = BitVec.ofNat 32 (if 0x7f800000 < a then 0x7fc00000 else b)) := by
  rintro s ⟨ha, hc⟩
  simp only [Nat.reducePow] at ha hc
  sym => kstep 4; tactic =>
  refine .done _ ⟨188, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  knorm [hc]
  apply BitVec.eq_of_toNat_eq
  split <;> rename_i h1 <;> split <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod] at h1 ⊢ <;> lia

omit [WellFormedLayout cbrt_prog] in
/-- `normSub` lands in `[2^23, 2^24)` with an exponent at most 23. -/
theorem normSub_spec {f : Nat} (h0 : 0 < f) (h1 : f < 2 ^ 23) :
    2 ^ 23 ≤ (normSub f).1 ∧ (normSub f).1 < 2 ^ 24 ∧ (normSub f).2 ≤ 23 := by
  have hl : Nat.log2 f < 23 := (Nat.log2_lt (by lia)).2 h1
  have hlo : 2 ^ Nat.log2 f ≤ f := Nat.log2_self_le (by lia)
  have hhi : f < 2 ^ (Nat.log2 f + 1) := Nat.lt_log2_self
  have e : ∀ j, 2 ^ j * 2 ^ (23 - j) = 2 ^ 23 ∨ 23 < j := fun j => by
    rcases Nat.lt_or_ge 23 j with h | h
    · exact .inr h
    · exact .inl (by rw [← Nat.pow_add]; congr 1; lia)
  rcases e (Nat.log2 f) with e | e
  · refine ⟨?_, ?_, by simp only [normSub]; lia⟩
    · calc 2 ^ 23 = 2 ^ Nat.log2 f * 2 ^ (23 - Nat.log2 f) := e.symm
        _ ≤ _ := Nat.mul_le_mul_right _ hlo
    · calc f * 2 ^ (23 - Nat.log2 f) < 2 ^ (Nat.log2 f + 1) * 2 ^ (23 - Nat.log2 f) :=
            Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
        _ = 2 ^ 24 := by rw [Nat.pow_succ, Nat.mul_right_comm, e]; norm_num
  · lia

/-- The exact path, from `.Lentry` to one of its two `ret`s: the model `exact`. -/
theorem exact_spec : Blk cbrt_prog 49 [168, 188] (fun _ => True)
    (fun _ s s' => Keeps s s' ∧ arg s' = BitVec.ofNat 32 (exact (arg s).toNat)) := by
  intro s _
  have hb := (arg s).isLt
  refine entry_spec.apply trivial ?_
  rintro k hk s₁ ⟨k₁, h₁⟩
  rcases h₁ with ⟨rfl, hsp, hax, hcx⟩ | ⟨hns, h8, ⟨rfl, hsub, hcx⟩ | ⟨rfl, hnorm, hcx, hdx⟩⟩
  · refine (special_spec _ _).apply ⟨hax, hcx⟩ ?_
    rintro _ hk s₂ ⟨k₂, hout⟩
    obtain rfl := List.mem_singleton.1 hk
    refine .done _ ⟨188, by simp, rfl, k₁.trans k₂, ?_⟩
    rw [arg, hout, exact]; simp only [hsp, ↓reduceIte]
  · have hf : 0 < s₁.regs.rcx.toNat := by lia
    have hf' : s₁.regs.rcx.toNat < 2 ^ 23 := by lia
    obtain ⟨n1, n2, n3⟩ := normSub_spec hf hf'
    refine sub_spec.apply ⟨hf, hf'⟩ ?_
    rintro _ hk s₂ ⟨k₂, h8₂, hcx₂, hdx₂⟩
    obtain rfl := List.mem_singleton.1 hk
    refine main_spec.apply ⟨by lia, by lia, by lia, by rw [h8₂]; lia⟩ ?_
    rintro _ hk s₃ ⟨k₃, hout⟩
    obtain rfl := List.mem_singleton.1 hk
    refine .done _ ⟨168, by simp, rfl, k₁.trans (k₂.trans k₃), ?_⟩
    rw [arg, hout, hcx₂, hdx₂, h8₂, h8, hcx, exact]; simp only [hns, hsub, ↓reduceIte]
  · refine main_spec.apply ⟨by lia, by lia, by lia, by lia⟩ ?_
    rintro _ hk s₃ ⟨k₃, hout⟩
    obtain rfl := List.mem_singleton.1 hk
    refine .done _ ⟨168, by simp, rfl, k₁.trans k₃, ?_⟩
    rw [arg, hout, h8, hcx, hdx, exact]; simp only [hns, hnorm, ↓reduceIte]

end CbrtLab

end

section
-- Consts

/-! Generic: the constants after the code of an admitted program, one slice per tail label. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack

namespace AsmExtern.KClean

/-- In an admitted program, the `n` bytes at the `j`-th directive of the tail (a label, say) are
the bytes of the constants at its data offset, framed. -/
theorem tail_slice {p : Program} [WellFormedLayout p] {entry : Kraken.Label} {S K : Nat}
    (h : FloatProfile.admits p entry S K = true) {R : DataMem → Prop} {m : DataMem}
    (hm : (Consts p ⋆ R) m) (j n : Nat) (hj : j ≤ (FloatProfile.tail p).length)
    (hn : (((FloatProfile.tail p).take j).map unitSize).sum + n ≤ (dataBytes p).length) :
    ∃ R', m =⋆ Eq ((((dataBytes p).drop (((FloatProfile.tail p).take j).map unitSize).sum).take
      n).At (p.toExecutable.addrOf ((FloatProfile.code p).length + j)).toBitVec) ⋆ R' := by
  rw [FloatStep.consts_at_code h] at hm
  have hlt : (dataBytes p).length < 2 ^ 64 := by
    rw [FloatProfile.dataBytes_eq (FloatProfile.shape_of_admits h)]
    exact FloatProfile.dataSize_tail_lt
  have hlen : (dataBytes p).length ≤ 2 ^ 64 := Nat.le_of_lt hlt
  have ho : (((FloatProfile.tail p).take j).map unitSize).sum < 2 ^ 64 := by lia
  rw [FloatProfile.addrOf_tail j hj]
  have e : ((p.toExecutable.addrOf (FloatProfile.code p).length +
      Int64.ofNat (((FloatProfile.tail p).take j).map unitSize).sum).toBitVec -
      (p.toExecutable.addrOf (FloatProfile.code p).length).toBitVec).toNat =
      (((FloatProfile.tail p).take j).map unitSize).sum := by
    rw [Int64.toBitVec_add, FloatStep.add_sub_base', Int64.toBitVec_ofNat', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ho]
  obtain ⟨R', hR'⟩ := FloatStep.consts_slice_ex (base := (p.toExecutable.addrOf (FloatProfile.code p).length).toBitVec)
    (R := R) (m := m) hm hlen (addr := (p.toExecutable.addrOf (FloatProfile.code p).length +
      Int64.ofNat (((FloatProfile.tail p).take j).map unitSize).sum).toBitVec) (n := n)
    (by rw [e]; exact hn)
  rw [e] at hR'
  exact ⟨R', hR'⟩

end AsmExtern.KClean

end

section
-- Fast

-- `kclean`/`knat` stand for simp sets, which one file cannot register and use;
-- written out, not every lemma of a set fires in every call.
set_option linter.unusedSimpArgs false

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern X86Float

set_option linter.concreteInstances false

namespace CbrtLab

theorem inRange_eq (b : BitVec 32) : inRange b =
    decide ((4294967296 - 16777216 + (b.toNat + b.toNat) % 4294967296) % 4294967296 < 4261412864) := by
  simp only [inRange, BitVec.lt_def, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]

theorem seed_eq (b : BitVec 32) : seed b =
    (if b.msb then 0xc7e1c4aa2b000000#64 else 0x428c6f552b000000#64) -
      BitVec.ofNat 64 (b.toNat * 178956970) := by
  have := b.isLt
  simp only [seed]
  congr 1

variable [WellFormedLayout cbrt_prog]

/-- The low 64 bits of an `xmm` register. -/
def lo64 (s : MachineData) (r : RegMm) : BitVec 64 := (xmmOf s r).setWidth 64

/-- `cbrt` up to `jae .Lold`: the seed in `xmm1` and the range test. -/
theorem range_spec : Blk cbrt_prog 0 [47, 14] (fun _ => True)
    (fun k s s' => Keeps s s' ∧ s'.regs.rax.toNat % 2 ^ 32 = (arg s).toNat ∧
      ((k = 47 ∧ inRange (arg s) = false) ∨
       (k = 14 ∧ inRange (arg s) = true ∧ lo64 s' .mm1 = seed (arg s) ∧
         s'.zmms.get512 .mm0 = s.zmms.get512 .mm0))) := by
  intro s _
  have hb : (s.zmms.get512 RegMm.mm0).toNat % 4294967296 = (arg s).toNat := by
    simp only [arg, xmmOf, AsmExtern.KClean.and_0x80000000, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.and_0x7fffffff, AsmExtern.KClean.and_0x7fffff, AsmExtern.KClean.and_0x1fffffff, AsmExtern.KClean.or_0x800000, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, AsmExtern.KClean.ushiftRight_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.shiftLeft_eq, BitVec.toNat_and, BitVec.toNat_or, Nat.reducePow, Nat.reduceMod]
    exact (Nat.mod_mod_of_dvd _ (by decide)).symm
  have hb32 := (arg s).isLt
  sym => kstep 13; tactic =>
  split
  · rename_i h
    sym => kstep 0; tactic =>
    refine .done _ ⟨47, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_, .inl ⟨rfl, ?_⟩⟩
    · knorm [hb]
    · knorm [hb] at h
      rw [inRange_eq]
      simpa using h
  · rename_i h
    sym => kstep 0; tactic =>
    refine .done _ ⟨14, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_, .inr ⟨rfl, ?_, ?_, ?_⟩⟩
    · knorm [hb]
    · knorm [hb] at h
      rw [inRange_eq]
      simpa using h
    · have harg : ((s.zmms.get512 RegMm.mm0).setWidth 128).setWidth 32 = arg s := rfl
      simp only [lo64, xmmOf, FloatStep.get512_set512_self]
      simp (disch := simp) only [FloatStep.setWidth_replaceLow_le]
      simp (config := { zetaDelta := true }) (disch := lia) only [AsmExtern.KClean.width_beq_W64_W8, AsmExtern.KClean.width_beq_W32_W8, AsmExtern.KClean.ofNat_uint64_toNat, AsmExtern.KClean.uint64_toNat_mk, AsmExtern.KClean.uint32_toNat_mk, AsmExtern.KClean.toNat_zero, AsmExtern.KClean.toNat_one64, AsmExtern.KClean.zf_sub, AsmExtern.KClean.borrow_sub, AsmExtern.KClean.borrow_sbb, AsmExtern.KClean.mul_hi, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true, ite_false, ite_true, xmmOf, FloatStep.get512_set512_self, FloatStep.low_replaceLow, FloatStep.low_replaceLow64, FloatStep.setWidth_replaceLow_le, AvxReg.base,
        BitVec.setWidth_setWidth_of_le, harg, BitVec.and_self, seed]
    · simp only [FloatStep.get512_set512_ne _ _ _ _ (show RegMm.mm1 ≠ .mm0 by decide)]

/-! ## The constants -/

omit [WellFormedLayout cbrt_prog] in
theorem admits_cbrt : FloatProfile.admits cbrt_prog "cbrt" = true := by decide +kernel

/-- The `k`-th binary64 constant's bytes. -/
def cbytes (k : Nat) : List UInt8 := ((dataBytes cbrt_prog).drop (8 * k)).take 8

/-- The `k`-th constant, at the directive `189 + 2k` (its label), framed. -/
theorem const_at {R : DataMem → Prop} {m : DataMem} (hm : (Consts cbrt_prog ⋆ R) m) (k i : Nat)
    (hk : k < 8) (hi : i = 189 + 2 * k) :
    ∃ R', m =⋆ Eq ((cbytes k).At (cbrt_prog.toExecutable.addrOf i).toBitVec) ⋆ R' := by
  subst hi
  have hoff : (((FloatProfile.tail cbrt_prog).take (2 * k)).map unitSize).sum = 8 * k := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by lia
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcode : (FloatProfile.code cbrt_prog).length = 189 := by decide +kernel
  have htail : (FloatProfile.tail cbrt_prog).length = 16 := by decide +kernel
  have hlen : (dataBytes cbrt_prog).length = 64 := by rw [FloatStep.dataBytes_eq_data]; decide
  have := KClean.tail_slice admits_cbrt hm (2 * k) 8 (by lia) (by lia)
  rwa [hoff, hcode] at this

omit [WellFormedLayout cbrt_prog] in
theorem cbytes_length (k : Nat) (hk : k < 8) : (cbytes k).length = 8 := by
  have hlen : (dataBytes cbrt_prog).length = 64 := by rw [FloatStep.dataBytes_eq_data]; decide
  simp only [cbytes, List.length_take, List.length_drop, hlen]; lia

omit [WellFormedLayout cbrt_prog] in
theorem cbytes_vals :
    BitVec.ofInt 64 (Int.ofBytes (cbytes 0)) = kCL ∧ BitVec.ofInt 64 (Int.ofBytes (cbytes 1)) = kCD ∧
    BitVec.ofInt 64 (Int.ofBytes (cbytes 2)) = kP0 ∧ BitVec.ofInt 64 (Int.ofBytes (cbytes 3)) = kQ0 ∧
    BitVec.ofInt 64 (Int.ofBytes (cbytes 4)) = kP1 ∧ BitVec.ofInt 64 (Int.ofBytes (cbytes 5)) = kQ1 ∧
    BitVec.ofInt 64 (Int.ofBytes (cbytes 6)) = kP2 ∧ BitVec.ofInt 64 (Int.ofBytes (cbytes 7)) = kQ2 := by
  simp only [cbytes, FloatStep.dataBytes_eq_data]; decide

-- `kstep` does not unfold the operand of `movaps` and the legacy-SSE register writes by itself.
attribute [local kstep] AvxRegOrMem.interp MachineData.setAvxLegacy MachineData.setAvxLegacyReg

/-- A block of SSE code: the frame, `rax`, and every vector register outside `ws` unchanged. -/
structure FKeep (s s' : MachineData) (ws : List RegMm) : Prop where
  keeps : Keeps s s'
  rax : s'.regs.rax = s.regs.rax
  zmm : ∀ r, r ∉ ws → s'.zmms.get512 r = s.zmms.get512 r

omit [WellFormedLayout cbrt_prog] in
theorem frame_ne {ws : List RegMm} {r : RegMm} (hr : r ∉ ws) {q : RegMm} (hq : q ∈ ws) : q ≠ r :=
  fun h => hr (h ▸ hq)

/-- The frame goal of an `FKeep`: the registers outside the written list. -/
macro "kframe" : tactic => `(tactic| (
  intro r hr
  simp (disch := (apply frame_ne hr; simp)) only [FloatStep.get512_set512_ne]))

/-- Clean up the vector registers after `kstep`: reads of written registers, low halves. -/
syntax "kxmm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| kxmm $[[$hs,*]]?) => do
    let hs := hs.getD ⟨#[]⟩
    `(tactic| (
        simp (config := { zetaDelta := true }) (disch := decide) only [lo64, xmmOf,
          FloatStep.get512_set512_self, FloatStep.get512_set512_ne, AvxReg.base,
          FloatStep.low_replaceLow64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero,
          $hs,*]
        try simp (disch := simp) only [FloatStep.setWidth_replaceLow_le, BitVec.setWidth_setWidth_of_le,
          BitVec.setWidth_eq]))

theorem fpA_spec (V : BitVec 64) : Blk cbrt_prog 14 [21] (fun s => lo64 s .mm1 = V)
    (fun _ s s' => FKeep s s' [.mm0, .mm2, .mm3] ∧
      let a := F64.mul (F32.toF64 (arg s)) V
      lo64 s' .mm2 = F64.mul (F64.mul V V) a ∧ lo64 s' .mm3 = F64.mul a V) := by
  intro s hv
  have hv' : (s.zmms.get512 .mm1).setWidth 64 = V := by
    rw [← hv, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  sym => kstep 7; tactic =>
  refine .done _ ⟨21, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩, ?_, ?_⟩
  · kframe
  · kxmm [arg]
    rw [hv']
  · kxmm [arg]
    rw [hv']

/-- `xmm4 = (z·CL + CD)·w`, with `z` in `xmm2` and `w` in `xmm3`. -/
theorem fpB_spec (R : DataMem → Prop) (z w : BitVec 64) : Blk cbrt_prog 21 [25]
    (fun s => (Consts cbrt_prog ⋆ R) s.dmem ∧ lo64 s .mm2 = z ∧ lo64 s .mm3 = w)
    (fun _ s s' => FKeep s s' [.mm4] ∧ lo64 s' .mm4 = F64.mul (F64.add (F64.mul z kCL) kCD) w) := by
  rintro s ⟨hm, hz, hw⟩
  have hz' : (s.zmms.get512 .mm2).setWidth 64 = z := by
    rw [← hz, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  have hw' : (s.zmms.get512 .mm3).setWidth 64 = w := by
    rw [← hw, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  obtain ⟨_, h0⟩ := const_at hm 0 189 (by decide) rfl
  obtain ⟨_, h1⟩ := const_at hm 1 191 (by decide) rfl
  sym =>
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h0
  case h_len => tactic => exact cbytes_length 0 (by decide)
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h1
  case h_len => tactic => exact cbytes_length 1 (by decide)
  kstep 1
  tactic =>
  refine .done _ ⟨25, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩, ?_⟩
  · kframe
  · kxmm [cbytes_vals.1, cbytes_vals.2.1]
    rw [hz', hw']

/-- `mm5 = (z + P0)·z + Q0`, with `z` in `xmm2`. -/
theorem fpQ0_spec (R : DataMem → Prop) (z : BitVec 64) : Blk cbrt_prog 25 [29]
    (fun s => (Consts cbrt_prog ⋆ R) s.dmem ∧ lo64 s .mm2 = z)
    (fun _ s s' => FKeep s s' [.mm5] ∧ lo64 s' .mm5 = quad z kP0 kQ0) := by
  rintro s ⟨hm, hz⟩
  have hz' : (s.zmms.get512 .mm2).setWidth 64 = z := by
    rw [← hz, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  obtain ⟨_, h2⟩ := const_at hm 2 193 (by decide) rfl
  obtain ⟨_, h3⟩ := const_at hm 3 195 (by decide) rfl
  sym =>
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h2
  case h_len => tactic => exact cbytes_length 2 (by decide)
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h3
  case h_len => tactic => exact cbytes_length 3 (by decide)
  kstep 0 -- workaround: normalise after a load before `tactic =>`; remove once kstep does it
  tactic =>
  refine .done _ ⟨29, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩, ?_⟩
  · kframe
  · kxmm [quad, cbytes_vals.2.2.1, cbytes_vals.2.2.2.1]
    rw [hz']

/-- `mm6 = (z + P1)·z + Q1`, with `z` in `xmm2`. -/
theorem fpQ1_spec (R : DataMem → Prop) (z : BitVec 64) : Blk cbrt_prog 29 [33]
    (fun s => (Consts cbrt_prog ⋆ R) s.dmem ∧ lo64 s .mm2 = z)
    (fun _ s s' => FKeep s s' [.mm6] ∧ lo64 s' .mm6 = quad z kP1 kQ1) := by
  rintro s ⟨hm, hz⟩
  have hz' : (s.zmms.get512 .mm2).setWidth 64 = z := by
    rw [← hz, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  obtain ⟨_, h4⟩ := const_at hm 4 197 (by decide) rfl
  obtain ⟨_, h5⟩ := const_at hm 5 199 (by decide) rfl
  sym =>
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h4
  case h_len => tactic => exact cbytes_length 4 (by decide)
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h5
  case h_len => tactic => exact cbytes_length 5 (by decide)
  kstep 0 -- workaround: normalise after a load before `tactic =>`; remove once kstep does it
  tactic =>
  refine .done _ ⟨33, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩, ?_⟩
  · kframe
  · kxmm [quad, cbytes_vals.2.2.2.2.1, cbytes_vals.2.2.2.2.2.1]
    rw [hz']

/-- `mm7 = (z + P2)·z + Q2`, with `z` in `xmm2`. -/
theorem fpQ2_spec (R : DataMem → Prop) (z : BitVec 64) : Blk cbrt_prog 33 [37]
    (fun s => (Consts cbrt_prog ⋆ R) s.dmem ∧ lo64 s .mm2 = z)
    (fun _ s s' => FKeep s s' [.mm7] ∧ lo64 s' .mm7 = quad z kP2 kQ2) := by
  rintro s ⟨hm, hz⟩
  have hz' : (s.zmms.get512 .mm2).setWidth 64 = z := by
    rw [← hz, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  obtain ⟨_, h6⟩ := const_at hm 6 201 (by decide) rfl
  obtain ⟨_, h7⟩ := const_at hm 7 203 (by decide) rfl
  sym =>
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h6
  case h_len => tactic => exact cbytes_length 6 (by decide)
  kstep 1
  kstep
  case h_mem => tactic =>
    dsimp only []
    rw [FloatStep.lea_rip]
    exact h7
  case h_len => tactic => exact cbytes_length 7 (by decide)
  kstep 0 -- workaround: normalise after a load before `tactic =>`; remove once kstep does it
  tactic =>
  refine .done _ ⟨37, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩, ?_⟩
  · kframe
  · kxmm [quad, cbytes_vals.2.2.2.2.2.2.1, cbytes_vals.2.2.2.2.2.2.2]
    rw [hz']

/-- `xmm4 = (L·q₀)·(q₁·q₂)`. -/
theorem fpD_spec (L q0 q1 q2 : BitVec 64) : Blk cbrt_prog 37 [40]
    (fun s => lo64 s .mm4 = L ∧ lo64 s .mm5 = q0 ∧ lo64 s .mm6 = q1 ∧ lo64 s .mm7 = q2)
    (fun _ s s' => FKeep s s' [.mm4, .mm6] ∧ lo64 s' .mm4 = F64.mul (F64.mul L q0) (F64.mul q1 q2)) := by
  rintro s ⟨h4, h5, h6, h7⟩
  have e : ∀ r v, lo64 s r = v → (s.zmms.get512 r).setWidth 64 = v := by
    intro r v h; rw [← h, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  sym => kstep 3; tactic =>
  refine .done _ ⟨40, by simp, rfl, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩, ?_⟩
  · kframe
  · kxmm
    rw [e _ _ h4, e _ _ h5, e _ _ h6, e _ _ h7]

omit [WellFormedLayout cbrt_prog] in
theorem roundsSafely_iff (y : BitVec 64) : roundsSafely y = true ↔
    524288 ≤ (268697600 + y.toNat % 4294967296) % 536870912 := by
  have h1 : ((y.setWidth 32 + 0x10040000#32) &&& 0x1fffffff#32).toNat =
      (268697600 + y.toNat % 4294967296) % 536870912 := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth]
    rw [show (0x1fffffff#32).toNat = 536870911 from rfl,
      show (0x10040000#32).toNat = 268697600 from rfl, KClean.and_0x1fffffff]
    lia
  simp only [roundsSafely, decide_eq_true_eq, BitVec.le_def, h1]
  rfl

/-- The rounding test on `y` in `xmm4`; if it passes, `xmm0 = y` rounded to binary32 and return,
otherwise on to `.Lold`. -/
theorem check_spec (y : BitVec 64) : Blk cbrt_prog 40 [46, 47] (fun s => lo64 s .mm4 = y)
    (fun k s s' => Keeps s s' ∧ s'.regs.rax = s.regs.rax ∧
      ((k = 46 ∧ roundsSafely y = true ∧ arg s' = F64.toF32 y) ∨ (k = 47 ∧ roundsSafely y = false))) := by
  intro s hy
  have hy' : (s.zmms.get512 .mm4).setWidth 64 = y := by
    rw [← hy, lo64, xmmOf, BitVec.setWidth_setWidth_of_le _ (by decide)]
  have hyn : (s.zmms.get512 .mm4).toNat % 4294967296 = y.toNat % 4294967296 := by
    rw [← hy']; simp only [BitVec.toNat_setWidth]; lia
  sym => kstep 5; tactic =>
  split
  · rename_i h
    sym => kstep 0; tactic =>
    refine .done _ ⟨47, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, .inr ⟨rfl, ?_⟩⟩
    knorm at h
    rw [hyn] at h
    rw [Bool.eq_false_iff, ne_eq, roundsSafely_iff]
    simp only [decide_eq_true_eq] at h
    lia
  · rename_i h
    sym => kstep 1; tactic =>
    refine .done _ ⟨46, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, .inl ⟨rfl, ?_, ?_⟩⟩
    · knorm at h
      rw [hyn] at h
      rw [roundsSafely_iff]
      simp only [decide_eq_true_eq] at h
      lia
    · simp only [arg]
      kxmm
      rw [hy']

/-- `.Lold`: back to the exact path with the argument from `eax`. -/
theorem old_spec : Blk cbrt_prog 47 [49] (fun _ => True)
    (fun _ s s' => Keeps s s' ∧ (arg s').toNat = s.regs.rax.toNat % 2 ^ 32) := by
  intro s _
  sym => kstep 1; tactic =>
  refine .done _ ⟨49, by simp, rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  simp only [arg]
  kxmm
  knorm

omit [WellFormedLayout cbrt_prog] in
theorem FKeep.lo64_eq {s s' : MachineData} {ws : List RegMm} (h : FKeep s s' ws) {r : RegMm}
    (hr : r ∉ ws := by simp) : lo64 s' r = lo64 s r := by
  simp only [lo64, xmmOf, h.zmm r hr]

omit [WellFormedLayout cbrt_prog] in
theorem FKeep.trans {s₁ s₂ s₃ : MachineData} {ws ws' : List RegMm} (h : FKeep s₁ s₂ ws)
    (h' : FKeep s₂ s₃ ws') : FKeep s₁ s₃ (ws ++ ws') :=
  ⟨h.keeps.trans h'.keeps, h'.rax.trans h.rax, fun r hr => by
    simp only [List.mem_append, not_or] at hr
    rw [h'.zmm r hr.2, h.zmm r hr.1]⟩

/-- The binary64 part of the fast path: `y = fastY b` in `xmm4`. -/
theorem poly_spec (R : DataMem → Prop) (b : BitVec 32) : Blk cbrt_prog 14 [40]
    (fun s => (Consts cbrt_prog ⋆ R) s.dmem ∧ arg s = b ∧ lo64 s .mm1 = seed b)
    (fun _ s s' => Keeps s s' ∧ s'.regs.rax = s.regs.rax ∧ lo64 s' .mm4 = fastY b) := by
  rintro s ⟨hm, hb, hv⟩
  let V := seed b
  let a := F64.mul (F32.toF64 b) V
  let z := F64.mul (F64.mul V V) a
  let w := F64.mul a V
  let L := F64.mul (F64.add (F64.mul z kCL) kCD) w
  refine (fpA_spec V).apply hv ?_
  rintro _ hk s₁ ⟨f₁, hz, hw⟩
  obtain rfl := List.mem_singleton.1 hk
  rw [hb] at hz hw
  have hm₁ : (Consts cbrt_prog ⋆ R) s₁.dmem := by rw [f₁.keeps.2.2.2]; exact hm
  refine (fpB_spec R z w).apply ⟨hm₁, hz, hw⟩ ?_
  rintro _ hk s₂ ⟨f₂, hL⟩
  obtain rfl := List.mem_singleton.1 hk
  have hm₂ : (Consts cbrt_prog ⋆ R) s₂.dmem := by rw [f₂.keeps.2.2.2]; exact hm₁
  refine (fpQ0_spec R z).apply ⟨hm₂, by rw [f₂.lo64_eq, hz]⟩ ?_
  rintro _ hk s₃ ⟨f₃, h0⟩
  obtain rfl := List.mem_singleton.1 hk
  have hm₃ : (Consts cbrt_prog ⋆ R) s₃.dmem := by rw [f₃.keeps.2.2.2]; exact hm₂
  refine (fpQ1_spec R z).apply ⟨hm₃, by rw [f₃.lo64_eq, f₂.lo64_eq, hz]⟩ ?_
  rintro _ hk s₄ ⟨f₄, h1⟩
  obtain rfl := List.mem_singleton.1 hk
  have hm₄ : (Consts cbrt_prog ⋆ R) s₄.dmem := by rw [f₄.keeps.2.2.2]; exact hm₃
  refine (fpQ2_spec R z).apply ⟨hm₄, by rw [f₄.lo64_eq, f₃.lo64_eq, f₂.lo64_eq, hz]⟩ ?_
  rintro _ hk s₅ ⟨f₅, h2⟩
  obtain rfl := List.mem_singleton.1 hk
  refine (fpD_spec L (quad z kP0 kQ0) (quad z kP1 kQ1) (quad z kP2 kQ2)).apply
    ⟨by rw [f₅.lo64_eq, f₄.lo64_eq, f₃.lo64_eq, hL], by rw [f₅.lo64_eq, f₄.lo64_eq, h0],
      by rw [f₅.lo64_eq, h1], h2⟩ ?_
  rintro _ hk s₆ ⟨f₆, hy⟩
  obtain rfl := List.mem_singleton.1 hk
  have f := f₁.trans (f₂.trans (f₃.trans (f₄.trans (f₅.trans f₆))))
  exact .done _ ⟨40, by simp, rfl, f.keeps, f.rax, hy⟩

/-- From `.Lold`, with the argument's bits in `eax`: the exact path. -/
theorem old_exact {s : MachineData} {post : MachineState → Prop} (b : BitVec 32)
    (hax : s.regs.rax.toNat % 2 ^ 32 = b.toNat)
    (hk : ∀ k ∈ [168, 188], ∀ s', Keeps s s' → arg s' = BitVec.ofNat 32 (exact b.toNat) →
      Eventually (step1 cbrt_prog.toExecutable) post ⟨s', cbrt_prog.toExecutable.addrOf k⟩) :
    Eventually (step1 cbrt_prog.toExecutable) post ⟨s, cbrt_prog.toExecutable.addrOf 47⟩ := by
  refine old_spec.apply trivial ?_
  rintro _ hk' s₁ ⟨k₁, ha⟩
  obtain rfl := List.mem_singleton.1 hk'
  have hb : arg s₁ = b := BitVec.eq_of_toNat_eq (by rw [ha, hax])
  refine exact_spec.apply trivial ?_
  rintro k hk₂ s₂ ⟨k₂, hout⟩
  rw [hb] at hout
  exact hk k hk₂ s₂ (k₁.trans k₂) hout

/-- The whole routine, from its entry to one of its three `ret`s: `cbrtBits`. -/
theorem body_spec (R : DataMem → Prop) : Blk cbrt_prog 0 [46, 168, 188]
    (fun s => (Consts cbrt_prog ⋆ R) s.dmem)
    (fun _ s s' => Keeps s s' ∧ arg s' = cbrtBits (arg s)) := by
  intro s hm
  refine range_spec.apply trivial ?_
  rintro k hk s₁ ⟨k₁, hax, h⟩
  rcases h with ⟨rfl, hr⟩ | ⟨rfl, hr, hv, h0⟩
  · refine old_exact (arg s) hax fun k hk s' k' hout => ?_
    refine .done _ ⟨k, by simp at hk ⊢; lia, rfl, k₁.trans k', ?_⟩
    rw [hout, cbrtBits, fast, hr, Bool.false_and,
      ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), Option.getD_none]
  · have hb : arg s₁ = arg s := by simp only [arg, xmmOf, h0]
    have hm₁ : (Consts cbrt_prog ⋆ R) s₁.dmem := by rw [k₁.2.2.2]; exact hm
    refine (poly_spec R (arg s)).apply ⟨hm₁, hb, hv⟩ ?_
    rintro _ hk s₂ ⟨k₂, hax₂, hy⟩
    obtain rfl := List.mem_singleton.1 hk
    refine (check_spec _).apply hy ?_
    rintro k hk s₃ ⟨k₃, hax₃, h⟩
    rcases h with ⟨rfl, hs, hout⟩ | ⟨rfl, hs⟩
    · refine .done _ ⟨46, by simp, rfl, k₁.trans (k₂.trans k₃), ?_⟩
      rw [hout, cbrtBits, fast, hr, hs, Bool.and_self, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        Option.getD_some]
    · refine old_exact (arg s) (by rw [hax₃, hax₂, hax]) fun k hk s' k' hout => ?_
      refine .done _ ⟨k, by simp at hk ⊢; lia, rfl, k₁.trans (k₂.trans (k₃.trans k')), ?_⟩
      rw [hout, cbrtBits, fast, hs, Bool.and_false,
        ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), Option.getD_none]

end CbrtLab

end

section
-- Math1b

open Challenge
open AsmExtern AsmExtern.FloatStep

namespace CbrtM
namespace CbrtImpl

/-- `icbrtGo n fuel lo hi`: binary search for the integer cube root of `n` in `[lo, hi)`. -/
def icbrtGo (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid * mid ≤ n then icbrtGo n fuel mid hi else icbrtGo n fuel lo mid

/-- The integer cube root: the largest `r` with `r³ ≤ n`. -/
def icbrt (n : Nat) : Nat := icbrtGo n (n + 1) 0 (n + 1)

theorem cube_le_cube {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem cube_lt_cube {a b : Nat} (h : a < b) : a * a * a < b * b * b :=
  Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h h) h

theorem lt_of_cube_lt_cube {a b : Nat} (h : a * a * a < b * b * b) : a < b :=
  Nat.lt_of_not_le fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (cube_le_cube h'))

theorem le_of_cube_le_cube {a b : Nat} (h : a * a * a ≤ b * b * b) : a ≤ b :=
  Nat.le_of_not_lt fun h' => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h (cube_lt_cube h'))

theorem icbrtGo_spec (n : Nat) : ∀ fuel lo hi, lo * lo * lo ≤ n → n < hi * hi * hi →
    hi - lo ≤ 2 ^ fuel →
    icbrtGo n fuel lo hi * icbrtGo n fuel lo hi * icbrtGo n fuel lo hi ≤ n ∧
      n < (icbrtGo n fuel lo hi + 1) * (icbrtGo n fuel lo hi + 1) * (icbrtGo n fuel lo hi + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hhi hd
    have hlt : lo < hi := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt hlo hhi)
    have : hi = lo + 1 := by simp at hd; lia
    subst this
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hlo hhi hd
    have hlt : lo < hi := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt hlo hhi)
    simp only [icbrtGo]
    split
    · have : hi = lo + 1 := by lia
      subst this
      exact ⟨hlo, hhi⟩
    · rw [Nat.pow_succ] at hd
      split
      · exact ih _ _ (by assumption) hhi (by lia)
      · exact ih _ _ hlo (Nat.lt_of_not_le (by assumption)) (by lia)

theorem icbrt_spec (n : Nat) :
    icbrt n * icbrt n * icbrt n ≤ n ∧ n < (icbrt n + 1) * (icbrt n + 1) * (icbrt n + 1) := by
  apply icbrtGo_spec
  · simp
  · have h1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by lia)
    have h2 : (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) :=
      Nat.le_mul_of_pos_right _ (by lia)
    lia
  · have := Nat.lt_two_pow_self (n := n + 1)
    lia

theorem icbrt_unique {n r : Nat} (h1 : r * r * r ≤ n) (h2 : n < (r + 1) * (r + 1) * (r + 1)) :
    icbrt n = r := by
  have ⟨s1, s2⟩ := icbrt_spec n
  have a : icbrt n < r + 1 := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt s1 h2)
  have b : r < icbrt n + 1 := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt h1 s2)
  lia

def mainBits (s m T : Nat) : Nat :=
  s + (T / 3 + 76) * 2 ^ 23 + (icbrt (m * 2 ^ (49 + T % 3)) + 1) / 2

def normSub (f : Nat) : Nat × Nat := (f * 2 ^ (23 - Nat.log2 f), 1 + Nat.log2 f)

def cbrtBits (b : Nat) : Nat :=
  let a := b % 2 ^ 31
  if a = 0 ∨ 0x7f800000 ≤ a then (if 0x7f800000 < a then 0x7fc00000 else b)
  else
    let s := b / 2 ^ 31 * 2 ^ 31
    if a / 2 ^ 23 = 0 then mainBits s (normSub (a % 2 ^ 23)).1 (normSub (a % 2 ^ 23)).2
    else mainBits s (a % 2 ^ 23 + 2 ^ 23) (a / 2 ^ 23 + 23)

/-! ## The analytic part: the model is the correctly rounded cube root -/

theorem cube_div (A D : Nat) (hD : 0 < D) :
    ((A : Rat) / D) ^ 3 = ((A * A * A : Nat) : Rat) / ((D * D * D : Nat) : Rat) := by
  have : (D : Rat) ≠ 0 := by
    have := (Rat.natCast_pos (a := D)).2 hD
    exact Rat.ne_of_gt this
  push_cast
  grind

theorem div_lt_div_nat (X Y B E : Nat) (hY : 0 < Y) (hE : 0 < E) :
    ((X : Rat) / Y < (B : Rat) / E) ↔ X * E < B * Y := by
  have hY' : (0 : Rat) < Y := (Rat.natCast_pos).2 hY
  have hE' : (0 : Rat) < E := (Rat.natCast_pos).2 hE
  rw [Rat.div_lt_iff hY', show (B : Rat) / E * Y = ((B * Y : Nat) : Rat) / E by push_cast; grind,
    Rat.lt_div_iff hE', ← Rat.natCast_mul, Rat.natCast_lt_natCast]

/-- `(A/D)³ < B/E` in naturals. -/
theorem cube_lt_iff (A D B E : Nat) (hD : 0 < D) (hE : 0 < E) :
    ((A : Rat) / D) ^ 3 < (B : Rat) / E ↔ A * A * A * E < B * (D * D * D) := by
  rw [cube_div A D hD, div_lt_div_nat _ _ _ _ (by
    have := Nat.mul_pos (Nat.mul_pos hD hD) hD; lia) hE]

/-- `B/E < (A/D)³` in naturals. -/
theorem lt_cube_iff (A D B E : Nat) (hD : 0 < D) (hE : 0 < E) :
    (B : Rat) / E < ((A : Rat) / D) ^ 3 ↔ B * (D * D * D) < A * A * A * E := by
  rw [cube_div A D hD, div_lt_div_nat _ _ _ _ hE (by
    have := Nat.mul_pos (Nat.mul_pos hD hD) hD; lia)]

/-! ## Encodings -/

/-- The value of the nonnegative encoding `n`, times `2^150`. -/
def encNat (n : Nat) : Nat :=
  if n / 2 ^ 23 = 0 then 2 * (n % 2 ^ 23) else (2 ^ 23 + n % 2 ^ 23) * 2 ^ (n / 2 ^ 23)

theorem encodingValue_eq (n : Nat) : encodingValue n = (encNat n : Rat) / ((2 ^ 150 : Nat) : Rat) := by
  unfold encodingValue finiteValue encNat
  split
  · rw [Rat.mkRat_eq_div, show (2 : Nat) ^ 150 = 2 ^ 149 * 2 from Nat.pow_succ 2 149]
    have h : 0 < 2 ^ 149 := Nat.two_pow_pos _
    generalize 2 ^ 149 = D at h ⊢
    rw [Rat.natCast_mul, Rat.natCast_mul]
    have h2 : (D : Rat) ≠ 0 := Rat.ne_of_gt ((Rat.natCast_pos).2 h)
    simp only [Rat.intCast_natCast]
    grind
  · rw [Rat.mkRat_eq_div]
    generalize (2 : Nat) ^ 150 = D
    generalize n / 2 ^ 23 = e
    generalize n % 2 ^ 23 = f
    push_cast
    rfl

theorem encNat_succ_le (n : Nat) : encNat n ≤ encNat (n + 1) := by
  unfold encNat
  have hc : (n + 1) / 2 ^ 23 = n / 2 ^ 23 ∧ (n + 1) % 2 ^ 23 = n % 2 ^ 23 + 1 ∨
      (n + 1) / 2 ^ 23 = n / 2 ^ 23 + 1 ∧ (n + 1) % 2 ^ 23 = 0 ∧ n % 2 ^ 23 = 2 ^ 23 - 1 := by
    lia
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
    split
    · lia
    · exact Nat.mul_le_mul_right _ (by lia)
  · rw [h1, h2, h3, ite_eq_right_of_eq_false _ _ (eq_false (show ¬(n / 2 ^ 23 + 1 = 0) by lia)), Nat.pow_succ 2 (n / 2 ^ 23)]
    split
    · rename_i h
      rw [h]; decide
    · generalize 2 ^ (n / 2 ^ 23) = P
      lia

theorem encNat_mono {n n' : Nat} (h : n ≤ n') : encNat n ≤ encNat n' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (encNat_succ_le _)

/-- The encoding with exponent field `E - 1` and significand `G`, for `2^23 ≤ G ≤ 2^24` (so that
`G = 2^24` is the first encoding of the next binade). -/
theorem encNat_sig (E G : Nat) (hE : 1 ≤ E) (hG1 : 2 ^ 23 ≤ G) (hG2 : G ≤ 2 ^ 24) :
    encNat ((E - 1) * 2 ^ 23 + G) = G * 2 ^ E := by
  unfold encNat
  rcases Nat.lt_or_ge G (2 ^ 24) with h | h
  · have h1 : ((E - 1) * 2 ^ 23 + G) / 2 ^ 23 = E := by lia
    have h2 : ((E - 1) * 2 ^ 23 + G) % 2 ^ 23 = G - 2 ^ 23 := by lia
    rw [h1, h2, ite_eq_right_of_eq_false _ _ (eq_false (show ¬(E = 0) by lia))]
    rw [show 2 ^ 23 + (G - 2 ^ 23) = G by lia]
  · have h1 : ((E - 1) * 2 ^ 23 + G) / 2 ^ 23 = E + 1 := by lia
    have h2 : ((E - 1) * 2 ^ 23 + G) % 2 ^ 23 = 0 := by lia
    have hG : G = 2 ^ 24 := by lia
    rw [h1, h2, ite_eq_right_of_eq_false _ _ (eq_false (show ¬(E + 1 = 0) by lia)), Nat.pow_succ 2 E, hG]
    generalize 2 ^ E = P
    lia

/-- The binary search finds `K`: the encodings up to `K` are not above, `K + 1` is (if it is in
range), and being above is upward closed. -/
theorem lastNotAbove_eq (above : Rat → Prop) [DecidablePred above] (Q : Nat → Prop)
    (hQ : ∀ n, above (encodingValue n) ↔ Q n) (K : Nat)
    (hmono : ∀ i j, i ≤ j → Q i → Q j) (hK : ¬ Q K) (hK1 : Q (K + 1)) :
    ∀ fuel lo hi, lo ≤ K → K < hi → hi - lo ≤ 2 ^ fuel → lastNotAbove above fuel lo hi = K := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h1 h2 h3
    simp only [Nat.pow_zero] at h3
    have : lo = K := by lia
    subst this
    rfl
  | succ fuel ih =>
    intro lo hi h1 h2 h3
    simp only [lastNotAbove]
    split
    · lia
    · rw [Nat.pow_succ] at h3
      generalize 2 ^ fuel = P at h3 ih
      split
      · rename_i _ hm
        rw [hQ] at hm
        exact ih _ _ h1 (Nat.lt_of_not_le fun h => hK (hmono _ _ h hm)) (by lia)
      · rename_i _ hm
        rw [hQ] at hm
        exact ih _ _ (Nat.le_of_not_lt fun h => hm (hmono _ _ (by lia) hK1)) h2 (by lia)

--BASE

theorem pos3 (P : Nat) (hP : 0 < P) (k : Nat) : 0 < P * P * P * 2 ^ k :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP hP) hP) (Nat.two_pow_pos _)

theorem enc_lt (X V M P : Nat) (hP : 0 < P) (hV : V * 2 ^ 23 = M * (P * P * P)) :
    (((X * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 150 : Nat) : Rat)) ^ 3 < (V : Rat) / ((2 ^ 150 : Nat) : Rat) ↔
      2 * X * (2 * X) * (2 * X) < M * 2 ^ 49 := by
  rw [cube_lt_iff _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    ← Nat.mul_lt_mul_right (show 0 < 2 ^ 23 from Nat.two_pow_pos _)]
  have e1 : X * P * 2 ^ 77 * (X * P * 2 ^ 77) * (X * P * 2 ^ 77) * 2 ^ 150 * 2 ^ 23 =
      2 * X * (2 * X) * (2 * X) * (P * P * P * 2 ^ 401) := by grind
  have e2 : V * (2 ^ 150 * 2 ^ 150 * 2 ^ 150) * 2 ^ 23 = M * 2 ^ 49 * (P * P * P * 2 ^ 401) := by
    grind
  rw [e1, e2]
  exact Nat.mul_lt_mul_right (pos3 P hP 401)

theorem lt_enc (X V M P : Nat) (hP : 0 < P) (hV : V * 2 ^ 23 = M * (P * P * P)) :
    (V : Rat) / ((2 ^ 150 : Nat) : Rat) < (((X * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 150 : Nat) : Rat)) ^ 3 ↔
      M * 2 ^ 49 < 2 * X * (2 * X) * (2 * X) := by
  rw [lt_cube_iff _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    ← Nat.mul_lt_mul_right (show 0 < 2 ^ 23 from Nat.two_pow_pos _)]
  have e1 : X * P * 2 ^ 77 * (X * P * 2 ^ 77) * (X * P * 2 ^ 77) * 2 ^ 150 * 2 ^ 23 =
      2 * X * (2 * X) * (2 * X) * (P * P * P * 2 ^ 401) := by grind
  have e2 : V * (2 ^ 150 * 2 ^ 150 * 2 ^ 150) * 2 ^ 23 = M * 2 ^ 49 * (P * P * P * 2 ^ 401) := by
    grind
  rw [e1, e2]
  exact Nat.mul_lt_mul_right (pos3 P hP 401)

theorem mid_lt (Y V M P : Nat) (hP : 0 < P) (hV : V * 2 ^ 23 = M * (P * P * P)) :
    (((Y * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 151 : Nat) : Rat)) ^ 3 < (V : Rat) / ((2 ^ 150 : Nat) : Rat) ↔
      Y * Y * Y < M * 2 ^ 49 := by
  rw [cube_lt_iff _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    ← Nat.mul_lt_mul_right (show 0 < 2 ^ 23 from Nat.two_pow_pos _)]
  have e1 : Y * P * 2 ^ 77 * (Y * P * 2 ^ 77) * (Y * P * 2 ^ 77) * 2 ^ 150 * 2 ^ 23 =
      Y * Y * Y * (P * P * P * 2 ^ 404) := by grind
  have e2 : V * (2 ^ 151 * 2 ^ 151 * 2 ^ 151) * 2 ^ 23 = M * 2 ^ 49 * (P * P * P * 2 ^ 404) := by
    grind
  rw [e1, e2]
  exact Nat.mul_lt_mul_right (pos3 P hP 404)

theorem lt_mid (Y V M P : Nat) (hP : 0 < P) (hV : V * 2 ^ 23 = M * (P * P * P)) :
    (V : Rat) / ((2 ^ 150 : Nat) : Rat) < (((Y * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 151 : Nat) : Rat)) ^ 3 ↔
      M * 2 ^ 49 < Y * Y * Y := by
  rw [lt_cube_iff _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    ← Nat.mul_lt_mul_right (show 0 < 2 ^ 23 from Nat.two_pow_pos _)]
  have e1 : Y * P * 2 ^ 77 * (Y * P * 2 ^ 77) * (Y * P * 2 ^ 77) * 2 ^ 150 * 2 ^ 23 =
      Y * Y * Y * (P * P * P * 2 ^ 404) := by grind
  have e2 : V * (2 ^ 151 * 2 ^ 151 * 2 ^ 151) * 2 ^ 23 = M * 2 ^ 49 * (P * P * P * 2 ^ 404) := by
    grind
  rw [e1, e2]
  exact Nat.mul_lt_mul_right (pos3 P hP 404)

theorem mid_eq (G P : Nat) :
    ((((G * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 150 : Nat) : Rat)) +
      (((G + 1) * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 150 : Nat) : Rat)) / 2 =
      (((2 * G + 1) * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 151 : Nat) : Rat) := by
  rw [show (2 : Nat) ^ 151 = 2 ^ 150 * 2 from Nat.pow_succ 2 150]
  have hD : 0 < 2 ^ 150 := Nat.two_pow_pos 150
  generalize (2 : Nat) ^ 150 = D at hD ⊢
  generalize (2 : Nat) ^ 77 = F
  have : (D : Rat) ≠ 0 := Rat.ne_of_gt ((Rat.natCast_pos).2 hD)
  push_cast
  grind

theorem pow_T (q r : Nat) : 2 ^ (3 * q + r) = 2 ^ r * (2 ^ q * 2 ^ q * 2 ^ q) := by
  rw [show 3 * q + r = r + (q + q + q) by lia, Nat.pow_add, Nat.pow_add, Nat.pow_add]

theorem odd_cube (G : Nat) : (2 * G + 1) * (2 * G + 1) * (2 * G + 1) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.mul_mod (2 * G + 1)]; simp [Nat.add_mod]

theorem core (V m T : Nat) (hm1 : 2 ^ 23 ≤ m) (hm2 : m < 2 ^ 24) (hT2 : T ≤ 277)
    (hV : V * 2 ^ 23 = m * 2 ^ T)
    (below above : Rat → Prop) [DecidablePred below] [DecidablePred above]
    (hb : ∀ q, below q ↔ q ^ 3 < (V : Rat) / ((2 ^ 150 : Nat) : Rat))
    (ha : ∀ q, above q ↔ (V : Rat) / ((2 ^ 150 : Nat) : Rat) < q ^ 3) :
    roundNonneg below above = mainBits 0 m T := by
  have hT : T = 3 * (T / 3) + T % 3 := by lia
  have hP : 0 < 2 ^ (T / 3) := Nat.two_pow_pos _
  have hVP : V * 2 ^ 23 = m * 2 ^ (T % 3) * (2 ^ (T / 3) * 2 ^ (T / 3) * 2 ^ (T / 3)) := by
    have h2 := pow_T (T / 3) (T % 3)
    rw [← hT] at h2
    rw [hV, h2]; exact (Nat.mul_assoc _ _ _).symm
  have hN : m * 2 ^ (49 + T % 3) = m * 2 ^ (T % 3) * 2 ^ 49 := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ 49), Nat.mul_assoc]
  have hr : 2 ^ (T % 3) ≤ 4 := by
    have : T % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (by lia : T % 3 = 0 ∨ T % 3 = 1 ∨ T % 3 = 2) with h | h | h <;> rw [h] <;> decide
  have hr1 : 1 ≤ 2 ^ (T % 3) := Nat.one_le_two_pow
  generalize hM : m * 2 ^ (T % 3) = M at hVP hN
  have hM1 : 2 ^ 23 ≤ M := by rw [← hM]; exact Nat.le_trans hm1 (Nat.le_mul_of_pos_right _ hr1)
  have hM2 : M < 2 ^ 26 := by
    rw [← hM]
    calc m * 2 ^ (T % 3) ≤ m * 4 := Nat.mul_le_mul_left _ hr
      _ < 2 ^ 26 := by lia
  have hc := icbrt_spec (m * 2 ^ (49 + T % 3))
  rw [hN] at hc
  unfold mainBits
  rw [hN]
  generalize icbrt (M * 2 ^ 49) = c at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hc3 : 2 ^ 24 ≤ c := by
    have : 2 ^ 24 * 2 ^ 24 * 2 ^ 24 < (c + 1) * (c + 1) * (c + 1) := by
      have : 2 ^ 24 * 2 ^ 24 * 2 ^ 24 ≤ M * 2 ^ 49 := by
        have := Nat.mul_le_mul_right (2 ^ 49) hM1
        rw [show 2 ^ 24 * 2 ^ 24 * 2 ^ 24 = 2 ^ 23 * 2 ^ 49 by rfl]; exact this
      exact Nat.lt_of_le_of_lt this hc2
    have := lt_of_cube_lt_cube this
    lia
  have hc4 : c < 2 ^ 25 := by
    apply Nat.lt_of_not_le; intro h
    have : M * 2 ^ 49 < 2 ^ 25 * 2 ^ 25 * 2 ^ 25 := by
      have := Nat.mul_lt_mul_of_pos_right hM2 (Nat.two_pow_pos 49)
      rw [show 2 ^ 25 * 2 ^ 25 * 2 ^ 25 = 2 ^ 26 * 2 ^ 49 by rfl]; exact this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this (Nat.le_trans (cube_le_cube h) hc1))
  -- the encodings around the result
  have hG1 : 2 ^ 23 ≤ c / 2 := by lia
  have hG2 : c / 2 < 2 ^ 24 := by lia
  have heK : encNat ((T / 3 + 76) * 2 ^ 23 + c / 2) = c / 2 * 2 ^ (T / 3) * 2 ^ 77 := by
    have := encNat_sig (T / 3 + 76 + 1) (c / 2) (by lia) hG1 (by lia)
    rw [Nat.add_sub_cancel] at this
    rw [this, show T / 3 + 76 + 1 = T / 3 + 77 from rfl, Nat.pow_add, Nat.mul_assoc]
  have heK1 : encNat ((T / 3 + 76) * 2 ^ 23 + c / 2 + 1) = (c / 2 + 1) * 2 ^ (T / 3) * 2 ^ 77 := by
    have := encNat_sig (T / 3 + 76 + 1) (c / 2 + 1) (by lia) (by lia) (by lia)
    rw [Nat.add_sub_cancel, ← Nat.add_assoc] at this
    rw [this, show T / 3 + 76 + 1 = T / 3 + 77 from rfl, Nat.pow_add, Nat.mul_assoc]
  have hKlt : (T / 3 + 76) * 2 ^ 23 + c / 2 < infEncoding := by
    clear heK heK1 hc1 hc2 hVP hN hM hV ha hb
    unfold infEncoding; lia
  generalize 2 ^ (T / 3) = P at hP hVP heK heK1
  obtain ⟨K, hKdef⟩ : ∃ K, K = (T / 3 + 76) * 2 ^ 23 + c / 2 := ⟨_, rfl⟩
  rw [← hKdef] at heK heK1 hKlt
  have hgoal : ∀ X, (X = K + 1 ∧ c % 2 = 1) ∨ (X = K ∧ c % 2 = 0) →
      X = 0 + (T / 3 + 76) * 2 ^ 23 + (c + 1) / 2 := by
    clear heK heK1 hc1 hc2 hVP hN hM hV ha hb
    lia
  clear hT hr hr1 hM hN hV hm1 hm2 hT2
  have hmono : ∀ i j, i ≤ j → above (encodingValue i) → above (encodingValue j) := by
    intro i j hij hi
    rw [ha, encodingValue_eq, lt_cube_iff _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)] at hi ⊢
    exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (cube_le_cube (encNat_mono hij)))
  have hK : ¬ above (encodingValue K) := by
    rw [ha, encodingValue_eq, heK, lt_enc _ _ _ _ hP hVP]
    intro h
    have := cube_le_cube (show 2 * (c / 2) ≤ c by lia)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans this hc1))
  have hK1 : above (encodingValue (K + 1)) := by
    rw [ha, encodingValue_eq, heK1, lt_enc _ _ _ _ hP hVP]
    exact Nat.lt_of_lt_of_le hc2 (cube_le_cube (by lia))
  have hk : lastNotAbove above 32 0 infEncoding = K :=
    lastNotAbove_eq above (fun n => above (encodingValue n)) (fun _ => Iff.rfl) K hmono hK hK1
      32 0 infEncoding (Nat.zero_le _) hKlt (by unfold infEncoding; decide)
  simp only [roundNonneg, hk]
  rw [encodingValue_eq, encodingValue_eq, heK, heK1, mid_eq]
  rcases Nat.mod_two_eq_zero_or_one c with h2 | h2
  · have hnb : ¬ below ((((2 * (c / 2) + 1) * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 151 : Nat) : Rat)) := by
      rw [hb, mid_lt _ _ _ _ hP hVP, show 2 * (c / 2) + 1 = c + 1 by lia]
      exact Nat.lt_asymm hc2
    have ham : above ((((2 * (c / 2) + 1) * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 151 : Nat) : Rat)) := by
      rw [ha, lt_mid _ _ _ _ hP hVP, show 2 * (c / 2) + 1 = c + 1 by lia]
      exact hc2
    simp only [hnb, ham, ↓reduceIte]
    exact hgoal _ (Or.inr ⟨rfl, h2⟩)
  · have hbm : below ((((2 * (c / 2) + 1) * P * 2 ^ 77 : Nat) : Rat) / ((2 ^ 151 : Nat) : Rat)) := by
      rw [hb, mid_lt _ _ _ _ hP hVP]
      have hodd := odd_cube (c / 2)
      rw [show 2 * (c / 2) + 1 = c by lia] at hodd ⊢
      refine Nat.lt_of_le_of_ne hc1 (fun h => ?_)
      rw [h, Nat.mul_mod] at hodd
      simp at hodd
    simp only [hbm, ↓reduceIte]
    exact hgoal _ (Or.inl ⟨rfl, h2⟩)

theorem normSub_bound (f : Nat) (hf1 : 1 ≤ f) (hf2 : f < 2 ^ 23) :
    2 ^ 23 ≤ (normSub f).1 ∧ (normSub f).1 < 2 ^ 24 ∧ (normSub f).2 ≤ 23 := by
  have hL : Nat.log2 f < 23 := (Nat.log2_lt (by lia)).2 hf2
  have h1 : 2 ^ Nat.log2 f ≤ f := Nat.log2_self_le (by lia)
  have h2 : f < 2 ^ (Nat.log2 f + 1) := Nat.lt_log2_self
  have e1 : 2 ^ 23 = 2 ^ Nat.log2 f * 2 ^ (23 - Nat.log2 f) := by rw [← Nat.pow_add]; congr 1; lia
  have e2 : 2 ^ 24 = 2 ^ (Nat.log2 f + 1) * 2 ^ (23 - Nat.log2 f) := by rw [← Nat.pow_add]; congr 1; lia
  have hp : 0 < 2 ^ (23 - Nat.log2 f) := Nat.two_pow_pos _
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact Nat.mul_le_mul_right _ h1
  · rw [e2]; exact Nat.mul_lt_mul_of_pos_right h2 hp
  · simp only [normSub]; lia

theorem pos_case (a : Nat) (ha1 : a ≠ 0) (ha2 : a < 0x7f800000)
    (below above : Rat → Prop) [DecidablePred below] [DecidablePred above]
    (hb : ∀ q, below q ↔ q ^ 3 < encodingValue a) (ha : ∀ q, above q ↔ encodingValue a < q ^ 3) :
    roundNonneg below above = cbrtBits a := by
  rw [encodingValue_eq] at hb ha
  have h31 : a % 2 ^ 31 = a := Nat.mod_eq_of_lt (by lia)
  have hs : a / 2 ^ 31 * 2 ^ 31 = 0 := by
    rw [Nat.div_eq_of_lt (by lia), Nat.zero_mul]
  unfold cbrtBits
  simp only [h31, hs]
  have hsp : ¬(a = 0 ∨ 0x7f800000 ≤ a) := by lia
  simp only [hsp, ↓reduceIte]
  split
  · rename_i he
    have hf : a % 2 ^ 23 = a := by lia
    rw [hf]
    obtain ⟨h1, h2, h3⟩ := normSub_bound a (by lia) (by lia)
    refine core (encNat a) _ _ h1 h2 (by lia) ?_ below above hb ha
    unfold encNat
    simp only [he, hf, normSub, ↓reduceIte]
    have hL : Nat.log2 a < 23 := (Nat.log2_lt ha1).2 (by lia)
    rw [Nat.mul_assoc a, ← Nat.pow_add, show 23 - Nat.log2 a + (1 + Nat.log2 a) = 24 by lia]
    rw [show (2 : Nat) ^ 24 = 2 * 2 ^ 23 from rfl]
    grind
  · rename_i he
    refine core (encNat a) _ _ (by lia) (by lia) (by lia) ?_ below above hb ha
    unfold encNat
    simp only [he, ↓reduceIte]
    rw [Nat.pow_add]
    grind

theorem and31 (B : Nat) : B &&& 2147483647 = B % 2 ^ 31 := Nat.and_two_pow_sub_one_eq_mod B 31

theorem cbrtBits_special (B : Nat)
    (h : B % 2 ^ 31 = 0 ∨ (0x7f800000 ≤ B % 2 ^ 31 ∧ (0x7f800000 < B % 2 ^ 31 → B = 0x7fc00000))) :
    cbrtBits B = B := by
  unfold cbrtBits
  have hsp : B % 2 ^ 31 = 0 ∨ 0x7f800000 ≤ B % 2 ^ 31 := by lia
  simp only [hsp, ↓reduceIte]
  split
  · lia
  · rfl

theorem cbrtBits_pos (B : Nat) (h : B < 2 ^ 31) : cbrtBits B = cbrtBits (B % 2 ^ 31) := by
  rw [Nat.mod_eq_of_lt h]

theorem cbrtBits_neg (B : Nat) (h1 : 2 ^ 31 ≤ B) (h2 : B < 2 ^ 32) (ha1 : B % 2 ^ 31 ≠ 0)
    (ha2 : B % 2 ^ 31 < 0x7f800000) : cbrtBits B = 2 ^ 31 + cbrtBits (B % 2 ^ 31) := by
  have e3 : B % 2 ^ 31 % 2 ^ 31 = B % 2 ^ 31 := Nat.mod_mod _ _
  have e2 : B / 2 ^ 31 * 2 ^ 31 = 2 ^ 31 := by lia
  have e4 : B % 2 ^ 31 / 2 ^ 31 * 2 ^ 31 = 0 := by
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_mul]
  have hsp : ¬(B % 2 ^ 31 = 0 ∨ 0x7f800000 ≤ B % 2 ^ 31) := by lia
  unfold cbrtBits
  simp only [e2, e3, e4, hsp, ↓reduceIte]
  split <;> (simp only [mainBits]; lia)

theorem encodingValue_pos (a : Nat) (ha : a ≠ 0) : 0 < encodingValue a := by
  rw [encodingValue_eq]
  have : 0 < encNat a := by
    unfold encNat; split
    · lia
    · exact Nat.mul_pos (by lia) (Nat.two_pow_pos _)
  rw [Rat.lt_div_iff ((Rat.natCast_pos).2 (Nat.two_pow_pos _)), Rat.zero_mul]
  exact (Rat.natCast_pos).2 this

theorem nan_bits (x : Float32) (h : 0x7f800000 < x.toBits.toNat % 2 ^ 31) :
    x.toBits.toNat = 0x7fc00000 := by
  have hc := AsmExtern.F32.canon_toBits x
  unfold AsmExtern.F32.canon AsmExtern.F32.isNaNBits at hc
  have hn : (0x7f800000#32 < (x.toBits.toBitVec &&& 0x7fffffff#32)) := by
    rw [BitVec.lt_def, BitVec.toNat_and]
    show _ < x.toBits.toNat &&& 2147483647
    rw [and31]; exact h
  simp only [hn, decide_true, ↓reduceIte] at hc
  rw [UInt32.toNat, ← hc]; rfl

/-! ## Facts about the model used by the ABI wrapper -/

theorem icbrt_lt (N : Nat) (h : N < 2 ^ 75) : icbrt N < 2 ^ 25 := by
  have hc := (icbrt_spec N).1
  apply Nat.lt_of_not_le
  intro h'
  have := cube_le_cube h'
  have e : 2 ^ 25 * 2 ^ 25 * 2 ^ 25 = 2 ^ 75 := by decide
  lia

theorem mainBits_bound (s m T : Nat) (hm : m < 2 ^ 24) (hT : T ≤ 277) :
    s ≤ mainBits s m T ∧ mainBits s m T ≤ s + 170 * 2 ^ 23 := by
  have hN : m * 2 ^ (49 + T % 3) < 2 ^ 75 := by
    have : 2 ^ (49 + T % 3) ≤ 2 ^ 51 := Nat.pow_le_pow_right (by decide) (by lia)
    have : m * 2 ^ (49 + T % 3) < 2 ^ 24 * 2 ^ 51 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _))
        (Nat.mul_le_mul_left _ this)
    simpa using this
  have := icbrt_lt _ hN
  unfold mainBits
  lia

theorem cbrtBits_range (b : Nat) (hb : b < 2 ^ 32) :
    cbrtBits b = 0x7fc00000 ∨ (cbrtBits b < 2 ^ 32 ∧ cbrtBits b % 2 ^ 31 ≤ 0x7f800000) := by
  unfold cbrtBits
  simp only
  split
  · split
    · exact Or.inl rfl
    · right; lia
  · rename_i h
    have hs : b / 2 ^ 31 * 2 ^ 31 = 0 ∨ b / 2 ^ 31 * 2 ^ 31 = 2 ^ 31 := by lia
    split
    · have ⟨h1, h2, h3⟩ := normSub_bound (b % 2 ^ 31 % 2 ^ 23) (by lia) (by lia)
      have := mainBits_bound (b / 2 ^ 31 * 2 ^ 31) _ _ h2 (by lia : (normSub (b % 2 ^ 31 % 2 ^ 23)).2 ≤ 277)
      right; lia
    · have := mainBits_bound (b / 2 ^ 31 * 2 ^ 31) (b % 2 ^ 31 % 2 ^ 23 + 2 ^ 23)
        (b % 2 ^ 31 / 2 ^ 23 + 23) (by lia) (by lia)
      right; lia

open AsmExtern in
theorem canon_cbrtBits (b : Nat) (hb : b < 2 ^ 32) :
    F32.canon (BitVec.ofNat 32 (cbrtBits b)) = BitVec.ofNat 32 (cbrtBits b) := by
  unfold F32.canon F32.isNaNBits
  rcases cbrtBits_range b hb with h | ⟨h1, h2⟩
  · rw [h]; decide
  · have : ¬ (0x7f800000#32 < (BitVec.ofNat 32 (cbrtBits b) &&& 0x7fffffff#32)) := by
      rw [BitVec.lt_def]; simp [and31]; lia
    simp [this]

open AsmExtern in
theorem cbrtBits_canon (b : BitVec 32) : cbrtBits (F32.canon b).toNat = cbrtBits b.toNat := by
  unfold F32.canon F32.isNaNBits
  split
  · rename_i h
    simp only [decide_eq_true_eq, BitVec.lt_def] at h; simp [and31] at h
    have e : cbrtBits b.toNat = 0x7fc00000 := by
      unfold cbrtBits; simp only
      have : b.toNat % 2 ^ 31 = 0 ∨ 0x7f800000 ≤ b.toNat % 2 ^ 31 := by lia
      simp only [this, ↓reduceIte]
      simp only [show 0x7f800000 < b.toNat % 2 ^ 31 by lia, ↓reduceIte]
    rw [e]; decide
  · rfl

end CbrtImpl

/-! ## The fast path, analytically

The routine first tries a fast path in binary64: a seed `V ≈ x^(-1/3)` from integer arithmetic on
the bits of `x`, the products `z = V³x` and `L = V²x · (c₁ z + c₀)`, and a degree-7 correction
`y = L · q₀(z) q₁(z) q₂(z)` with three monic quadratics. The sections below prove, for every normal
`x`:
* `CbrtFP`: one rounding of `+` or `×` in binary64 has relative error at most `2⁻⁵³`;
* `CbrtPoly`: on the range of `z`, `|z (c₁ z + c₀)³ (q₀ q₁ q₂)³ - 1| ≤ 2⁻³⁴` (a kernel-checked
  certificate over 64 Taylor chunks);
* `CbrtSeed`: `V³x` lies in `[0.3326, 0.3949]` (kernel-checked over all exponent and leading-bit
  classes);
* `CbrtChain`: so `y³` is within relative `2⁻³⁴ + 2⁻⁴⁴` of `x`;
* `CbrtF32`, `CbrtFinal`, `CbrtModel`: if `y` is not within `2⁻¹¹` binary32 ulp of a midpoint
  between two binary32 values (the check the program makes on the 29 low bits of `y`), converting
  `y` to binary32 gives `cbrtBits`.
The program falls back to the exact integer path of the previous sections whenever `x` is zero,
subnormal, infinite or NaN, or the check fails. -/

section
open X86Float Grid

namespace CbrtFP

theorem grid_pow (E : Int) (hE : Format.binary64.emin ≤ E) : OnGrid Format.binary64 (2 ^ E) :=
  pow_onGrid Format.binary64_wf hE

/-- No overflow and normal range for a rational of moderate size. -/
theorem round_close (q : Rat) (h1 : (2 : Rat) ^ (-1000 : Int) ≤ q.abs) (h2 : q.abs ≤ (2 : Rat) ^ (1000 : Int)) :
    ∃ r, (round Format.binary64 .nearestEven q).1.toRat? = some r ∧
      (r - q).abs ≤ q.abs * (2 : Rat) ^ (-53 : Int) := by
  have hq : q ≠ 0 := by
    intro h; subst h
    exact absurd h1 (Rat.not_le.mpr (X86Float.two_zpow_pos _))
  have ha := abs_pos_of_ne hq
  have hr : rmag Format.binary64 .nearestEven (decide (q < 0)) q.abs ≤ Format.binary64.maxFiniteRat := by
    have e1 := rmag_le_hi (f := Format.binary64) .nearestEven (decide (q < 0)) (x := q.abs)
    have e2 : hi Format.binary64 q.abs ≤ 2 ^ (1001 : Int) :=
      hi_le Format.binary64_wf ha (grid_pow 1001 (by decide))
        (Std.lt_of_le_of_lt h2 (two_zpow_lt_two_zpow (by decide)))
    have e3 : (2 : Rat) ^ (1001 : Int) ≤ Format.binary64.maxFiniteRat :=
      Rat.le_trans (pow_le_pow_iff.mpr (by decide)) (pow_emax_le_maxFiniteRat Format.binary64_wf)
    grind
  obtain ⟨_, _, _, _, _, _, ho, _⟩ := (round_cases Format.binary64_wf .nearestEven hq).2 hr
  have hn : Format.binary64.emin ≤ Rat'.log2 q.abs := by
    have := (Rat'.log2_spec ha).2
    have := Std.lt_of_le_of_lt h1 this
    have := two_zpow_lt_two_zpow_iff.mp this
    show (-1022 : Int) ≤ _
    lia
  obtain ⟨r, e, b1, b2⟩ := round_error_normal_nearest Format.binary64_wf (Or.inl rfl) hq hn ho
  exact ⟨r, e, Rat.le_trans b1 b2⟩


theorem toRat_some {b : BitVec 64} {x : Rat} (h : F64.toRat? b = some x) :
    Bits.isFinite (f := Format.binary64) b = true ∧ (decode (f := Format.binary64) b).rat = x := by
  unfold F64.toRat? Bits.toRat? at h
  unfold Bits.isFinite Value.rat
  rw [h]
  refine ⟨?_, rfl⟩
  revert h
  cases decode (f := Format.binary64) b <;> simp [Value.toRat?, Value.isFinite]

theorem finite_toRat (q : Rat) (zs : Bool) (h1 : (2 : Rat) ^ (-1000 : Int) ≤ q.abs)
    (h2 : q.abs ≤ (2 : Rat) ^ (1000 : Int)) :
    ∃ r, F64.toRat? (Spec.finite Format.binary64 .nearestEven q zs).1 = some r ∧
      (r - q).abs ≤ q.abs * (2 : Rat) ^ (-53 : Int) := by
  have hq : q ≠ 0 := by
    intro h; subst h
    exact absurd h1 (Rat.not_le.mpr (X86Float.two_zpow_pos _))
  obtain ⟨r, e, b⟩ := round_close q h1 h2
  refine ⟨r, ?_, b⟩
  simp only [Spec.finite, hq, ↓reduceIte, roundBits, F64.toRat?, Bits.toRat?]
  rw [decode_encode (round_valid Format.binary64_wf _ _)]
  exact e

theorem mul_close {a b : BitVec 64} {x y : Rat} (ha : F64.toRat? a = some x)
    (hb : F64.toRat? b = some y) (h1 : (2 : Rat) ^ (-1000 : Int) ≤ (x * y).abs)
    (h2 : (x * y).abs ≤ (2 : Rat) ^ (1000 : Int)) :
    ∃ r, F64.toRat? (F64.mul a b) = some r ∧ (r - x * y).abs ≤ (x * y).abs * (2 : Rat) ^ (-53 : Int) := by
  obtain ⟨fa, ra⟩ := toRat_some ha
  obtain ⟨fb, rb⟩ := toRat_some hb
  unfold F64.mul F64.mulWith
  rw [Spec.mul_finite fa fb, ra, rb]
  exact finite_toRat _ _ h1 h2

theorem add_close {a b : BitVec 64} {x y : Rat} (ha : F64.toRat? a = some x)
    (hb : F64.toRat? b = some y) (h1 : (2 : Rat) ^ (-1000 : Int) ≤ (x + y).abs)
    (h2 : (x + y).abs ≤ (2 : Rat) ^ (1000 : Int)) :
    ∃ r, F64.toRat? (F64.add a b) = some r ∧ (r - (x + y)).abs ≤ (x + y).abs * (2 : Rat) ^ (-53 : Int) := by
  obtain ⟨fa, ra⟩ := toRat_some ha
  obtain ⟨fb, rb⟩ := toRat_some hb
  unfold F64.add F64.addWith
  rw [Spec.add_finite fa fb, ra, rb]
  exact finite_toRat _ _ h1 h2


theorem abs_def (a : Rat) : a.abs = if 0 ≤ a then a else -a := by unfold Rat.abs; rfl

theorem abs_le_iff {a b : Rat} : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  rw [abs_def]; split <;> constructor <;> intro h <;> grind

theorem le_abs (a : Rat) : a ≤ a.abs ∧ -a ≤ a.abs := by rw [abs_def]; split <;> grind

theorem abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  rw [abs_le_iff]; have := le_abs a; have := le_abs b; grind

theorem abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with ha | ha <;>
    rcases (Rat.le_total : (0:Rat) ≤ b ∨ b ≤ 0) with hb | hb
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb, Rat.abs_of_nonpos]
    · grind
    · have := Rat.mul_nonneg ha (show 0 ≤ -b by grind); grind
  · rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonpos]
    · grind
    · have := Rat.mul_nonneg (show 0 ≤ -a by grind) hb; grind
  · rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonpos hb, Rat.abs_of_nonneg]
    · grind
    · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind); grind

theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have e1 := Rat.mul_le_mul_of_nonneg_right h1 hc
  have e2 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1)
  exact Rat.le_trans e1 e2

/-- `r` approximates `q` with relative error at most `d`. -/
def Close (d r q : Rat) : Prop := (r - q).abs ≤ d * q.abs

theorem Close.upper {d r q : Rat} (h : Close d r q) : r.abs ≤ (1 + d) * q.abs := by
  have := abs_add_le (r - q) q
  rw [show r - q + q = r by grind] at this
  unfold Close at h; grind

theorem Close.lower {d r q : Rat} (h : Close d r q) : (1 - d) * q.abs ≤ r.abs := by
  have := abs_add_le (q - r) r
  rw [show q - r + r = q by grind, Rat.abs_sub_comm] at this
  unfold Close at h; grind

theorem Close.mono {d e r q : Rat} (h : Close d r q) (hde : d ≤ e) : Close e r q :=
  Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hde Rat.abs_nonneg)

theorem Close.refl {d q : Rat} (hd : 0 ≤ d) : Close d q q := by
  unfold Close; rw [show q - q = 0 by grind]
  exact Rat.mul_nonneg hd Rat.abs_nonneg

theorem Close.mul {d1 d2 r1 q1 r2 q2 : Rat} (h1 : Close d1 r1 q1) (h2 : Close d2 r2 q2) : Close (d1 + d2 + d1 * d2) (r1 * r2) (q1 * q2) := by
  have u2 := h2.upper
  unfold Close at *
  have e : r1 * r2 - q1 * q2 = (r1 - q1) * r2 + q1 * (r2 - q2) := by grind
  rw [e]
  refine Rat.le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_mul]
  have a1 := mul_le_mul' h1 u2 Rat.abs_nonneg Rat.abs_nonneg
  have a2 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.abs_nonneg (x := q1))
  grind

theorem Close.trans {d1 d2 r q p : Rat} (h1 : Close d1 r q) (h2 : Close d2 q p) (hd1 : 0 ≤ d1) :
    Close (d1 + d2 + d1 * d2) r p := by
  have u := h2.upper
  unfold Close at *
  have := abs_add_le (r - q) (q - p)
  rw [show r - q + (q - p) = r - p by grind] at this
  have := Rat.mul_le_mul_of_nonneg_left u hd1
  grind

theorem Close.symm {d e r q : Rat} (h : Close d r q) (hde : d ≤ e * (1 - d))
    (he : 0 ≤ e) : Close e q r := by
  have l := h.lower
  unfold Close at *
  rw [Rat.abs_sub_comm]
  have := Rat.mul_le_mul_of_nonneg_right hde (Rat.abs_nonneg (x := q))
  have := Rat.mul_le_mul_of_nonneg_left l he
  grind

theorem Close.add_const {d r q c A B : Rat} (h : Close d r q) (hd : 0 ≤ d) (hA : q.abs ≤ A)
    (hB : B ≤ (q + c).abs) (e : Rat) (he : d * A ≤ e * B) (he0 : 0 ≤ e) :
    Close e (r + c) (q + c) := by
  unfold Close at *
  rw [show r + c - (q + c) = r - q by grind]
  have := Rat.mul_le_mul_of_nonneg_left hA hd
  have := Rat.mul_le_mul_of_nonneg_left hB he0
  grind

end CbrtFP

end


section

namespace CbrtPoly

/-- Polynomials as coefficient lists, constant term first. -/
def peval : List Rat → Rat → Rat
  | [], _ => 0
  | a :: p, x => a + x * peval p x

def padd : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (c : Rat) : List Rat → List Rat
  | [] => []
  | a :: p => (c * a) :: pscale c p

/-- `(X + c) * p` -/
def pmulLin (c : Rat) (p : List Rat) : List Rat := padd (pscale c p) (0 :: p)

def pmul : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

/-- `p (X + c)` -/
def pshift (c : Rat) : List Rat → List Rat
  | [] => []
  | a :: p => padd [a] (pmulLin c (pshift c p))

def pabs : List Rat → List Rat
  | [] => []
  | a :: p => a.abs :: pabs p

theorem peval_padd (p q : List Rat) (x : Rat) : peval (padd p q) x = peval p x + peval q x := by
  induction p generalizing q with
  | nil => simp only [padd, peval]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [padd, peval]; grind
    | cons b q => simp only [padd, peval, ih]; grind

theorem peval_pscale (c : Rat) (p : List Rat) (x : Rat) : peval (pscale c p) x = c * peval p x := by
  induction p with
  | nil => simp [pscale, peval]
  | cons a p ih => simp only [pscale, peval, ih]; grind

theorem peval_pmulLin (c : Rat) (p : List Rat) (x : Rat) :
    peval (pmulLin c p) x = (x + c) * peval p x := by
  simp only [pmulLin, peval_padd, peval_pscale, peval]; grind

theorem peval_pmul (p q : List Rat) (x : Rat) : peval (pmul p q) x = peval p x * peval q x := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a p ih => simp only [pmul, peval_padd, peval_pscale, peval, ih]; grind

theorem peval_pshift (c : Rat) (p : List Rat) (t : Rat) : peval (pshift c p) t = peval p (c + t) := by
  induction p with
  | nil => simp [pshift, peval]
  | cons a p ih => simp only [pshift, peval_padd, peval_pmulLin, peval, ih]; grind


theorem peval_pabs_nonneg (p : List Rat) {h : Rat} (hh : 0 ≤ h) : 0 ≤ peval (pabs p) h := by
  induction p with
  | nil => simp only [pabs, peval]; exact Rat.le_refl
  | cons a p ih =>
    simp only [pabs, peval]
    have := Rat.mul_nonneg hh ih
    have := CbrtFP.abs_def a
    have : 0 ≤ a.abs := Rat.abs_nonneg
    grind

theorem peval_abs_le (p : List Rat) {t h : Rat} (ht : t.abs ≤ h) : (peval p t).abs ≤ peval (pabs p) h := by
  have hh : 0 ≤ h := Rat.le_trans Rat.abs_nonneg ht
  induction p with
  | nil => simp only [pabs, peval]; rw [Rat.abs_of_nonneg Rat.le_refl]
  | cons a p ih =>
    simp only [pabs, peval]
    refine Rat.le_trans (CbrtFP.abs_add_le _ _) ?_
    rw [CbrtFP.abs_mul]
    have := CbrtFP.mul_le_mul' ht ih Rat.abs_nonneg Rat.abs_nonneg
    grind

theorem chunk_le (p : List Rat) (c h e w : Rat) (hok : peval (pabs (pshift c p) ) h ≤ e)
    (h1 : c - h ≤ w) (h2 : w ≤ c + h) : (peval p w).abs ≤ e := by
  have := peval_pshift c p (w - c)
  rw [show c + (w - c) = w by grind] at this
  rw [← this]
  refine Rat.le_trans (peval_abs_le _ ?_) hok
  rw [CbrtFP.abs_le_iff]; grind

/-- A cover of `[lo, lo + 2 (n+1) h]` by centered chunks. -/
theorem cover (p : List Rat) (lo h e : Rat) (n : Nat)
    (hok : ∀ j < n + 1, ∀ w, lo + (2 * j + 1) * h - h ≤ w → w ≤ lo + (2 * j + 1) * h + h →
      (peval p w).abs ≤ e) :
    ∀ w, lo ≤ w → w ≤ lo + 2 * ((n + 1 : Nat) : Rat) * h → (peval p w).abs ≤ e := by
  induction n with
  | zero =>
    intro w h1 h2
    have := hok 0 (by lia)
    refine this w ?_ ?_ <;> simp at h2 ⊢ <;> grind
  | succ n ih =>
    intro w h1 h2
    by_cases hw : w ≤ lo + 2 * ((n + 1 : Nat) : Rat) * h
    · exact ih (fun j hj => hok j (by lia)) w h1 hw
    · have := hok (n + 1) (by lia)
      refine this w ?_ ?_
      · rw [Rat.natCast_add] at hw ⊢; grind
      · rw [Rat.natCast_add, Rat.natCast_add] at h2; rw [Rat.natCast_add]; grind

end CbrtPoly

end


section
namespace CbrtPoly
def cCL : Rat := ((-7900714301769671) / 8796093022208 : Rat)
def cCD : Rat := (778793384537753 / 1099511627776 : Rat)
def cP0 : Rat := ((-787270706431615) / 1125899906842624 : Rat)
def cP1 : Rat := ((-1116409667548439) / 9007199254740992 : Rat)
def cP2 : Rat := ((-740822896555621) / 562949953421312 : Rat)
def cQ0 : Rat := (2667156610035737 / 9007199254740992 : Rat)
def cQ1 : Rat := (2812736998718195 / 36028797018963968 : Rat)
def cQ2 : Rat := (295602227569385 / 562949953421312 : Rat)
def Pp : List Rat := pmul [cCD, cCL] (pmul [cQ0, cP0, 1] (pmul [cQ1, cP1, 1] [cQ2, cP2, 1]))
def fpoly : List Rat := padd (pmul [0, 0, 1] (pmul Pp (pmul Pp Pp))) [-1]
def clo : Rat := 133 / 400
def chi : Rat := 79 / 200
def nch : Nat := 64
def chh : Rat := (chi - clo) / (2 * nch)
def ceps : Rat := 1 / 2 ^ 34
def chunkOK (j : Nat) : Bool := decide (peval (pabs (pshift (clo + (2 * j + 1) * chh) fpoly)) chh ≤ ceps)


def Lw (w : Rat) : Rat := w * cCL + cCD
def Qf (P Q w : Rat) : Rat := (w + P) * w + Q
def Pw (w : Rat) : Rat := Lw w * Qf cP0 cQ0 w * (Qf cP1 cQ1 w * Qf cP2 cQ2 w)

theorem fpoly_eval (w : Rat) : peval fpoly w = w * w * Pw w ^ 3 - 1 := by
  simp only [fpoly, Pp, peval_padd, peval_pmul, peval, Pw, Lw, Qf]
  have e1 : ∀ a b : Rat, a + w * (b + w * (1 + w * 0)) = (w + b) * w + a := fun a b => by grind
  have e2 : cCD + w * (cCL + w * 0) = w * cCL + cCD := by grind
  have e3 : (w + 0) * w + 0 = w * w := by grind
  have e4 : (-1 + w * 0) = -1 := by grind
  simp only [e1, e2, e4]
  rw [e3]
  generalize w * cCL + cCD = L
  generalize (w + cP0) * w + cQ0 = A
  generalize (w + cP1) * w + cQ1 = B
  generalize (w + cP2) * w + cQ2 = C
  rw [show L * A * (B * C) = L * (A * (B * C)) by grind]
  generalize L * (A * (B * C)) = R
  grind

/-! The chunks in integer arithmetic: with `S = 51200`, `S · w` for `w` in chunk `j` is
`Cⱼ + x` with `|x| ≤ 25`, and `fpoly` scaled by `K = 2^600 · S^23` has integer coefficients. -/



/-- An integer polynomial (coefficients, constant term first) at a rational point. -/
def ieval : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: q, x => a + x * ieval q x

def iadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: iadd p q

def iscale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: iscale c p

/-- `p (X + C)`, with integer coefficients. -/
def ishift (C : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => iadd [a] (iadd (iscale C (ishift C p)) (0 :: ishift C p))

/-- `Σ |qᵢ| Hⁱ`. -/
def iabsum (H : ℕ) : List ℤ → ℕ
  | [] => 0
  | a :: q => a.natAbs + H * iabsum H q

theorem ieval_iadd (p q : List ℤ) (x : ℚ) : ieval (iadd p q) x = ieval p x + ieval q x := by
  induction p generalizing q with
  | nil => simp [iadd, ieval]
  | cons a p ih =>
    cases q with
    | nil => simp [iadd, ieval]
    | cons b q => simp only [iadd, ieval, ih]; push_cast; ring

theorem ieval_iscale (c : ℤ) (p : List ℤ) (x : ℚ) : ieval (iscale c p) x = c * ieval p x := by
  induction p with
  | nil => simp [iscale, ieval]
  | cons a p ih => simp only [iscale, ieval, ih]; push_cast; ring

theorem ieval_ishift (C : ℤ) (p : List ℤ) (x : ℚ) : ieval (ishift C p) x = ieval p (C + x) := by
  induction p with
  | nil => simp [ishift, ieval]
  | cons a p ih =>
    simp only [ishift, ieval_iadd, ieval_iscale, ieval, ih]; push_cast; ring

theorem abs_ieval_le (H : ℕ) (q : List ℤ) {x : ℚ} (hx : |x| ≤ H) : |ieval q x| ≤ iabsum H q := by
  induction q with
  | nil => simp [ieval, iabsum]
  | cons a q ih =>
    simp only [ieval, iabsum]; push_cast
    calc |(a : ℚ) + x * ieval q x| ≤ |(a : ℚ)| + |x| * |ieval q x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a : ℚ)| + H * iabsum H q := by
          gcongr
      _ = _ := by rw [Nat.cast_natAbs, Int.cast_abs]

/-- Rational coefficients scaled: coefficient `i` times `K / Sⁱ`. -/
def scaled : List ℚ → ℚ → ℚ → List ℚ
  | [], _, _ => []
  | a :: p, K, S => a * K :: scaled p (K / S) S


theorem peval_scaled (p : List ℚ) (K S w : ℚ) (hS : S ≠ 0) :
    peval p w * K = peval (scaled p K S) (S * w) := by
  induction p generalizing K with
  | nil => simp [peval, scaled]
  | cons a p ih =>
    simp only [peval, scaled, ← ih]; field_simp

theorem peval_eq_ieval (q : List ℚ) (h : q.all (·.den == 1) = true) (x : ℚ) :
    peval q x = ieval (q.map (·.num)) x := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [peval, List.map_cons, ieval, ih h.2]
    congr 1
    exact (Rat.intCast_num_of_den_eq_one h.1).symm


def Kc : ℚ := 2 ^ 600 * 51200 ^ 23
def qf : List ℤ := (scaled fpoly Kc 51200).map (·.num)
theorem qf_den : (scaled fpoly Kc 51200).all (·.den == 1) = true := by decide +kernel
def Cj (j : Nat) : ℤ := 17024 + 25 * (2 * j + 1)
def chunkI (j : Nat) : Bool := iabsum 25 (ishift (Cj j) qf) * 2 ^ 34 ≤ 2 ^ 600 * 51200 ^ 23
theorem all_okI : allBelow 64 chunkI = true := by decide +kernel

theorem rabs_eq (q : ℚ) : q.abs = |q| := by
  unfold Rat.abs; split
  · rename_i h; exact (abs_of_nonneg h).symm
  · rename_i h; exact (abs_of_neg (lt_of_not_ge h)).symm

theorem chunk_bound (j : Nat) (hj : j < 64) (w : ℚ) (h1 : clo + (2 * j + 1) * chh - chh ≤ w)
    (h2 : w ≤ clo + (2 * j + 1) * chh + chh) : (peval fpoly w).abs ≤ ceps := by
  have hc := allBelow_eq_true_iff.1 all_okI j hj
  simp only [chunkI, decide_eq_true_eq] at hc
  have e1 := peval_scaled fpoly Kc 51200 w (by norm_num)
  rw [peval_eq_ieval _ qf_den] at e1
  change _ = ieval qf _ at e1
  rw [show (51200 : ℚ) * w = (Cj j : ℚ) + (51200 * w - Cj j) by ring, ← ieval_ishift] at e1
  have hx : |51200 * w - (Cj j : ℚ)| ≤ (25 : ℕ) := by
    simp only [Cj, clo, chh, nch, chi] at h1 h2 ⊢; push_cast at h1 h2 ⊢
    rw [abs_le]; constructor <;> linarith
  have hb := abs_ieval_le 25 (ishift (Cj j) qf) hx
  rw [← e1, abs_mul] at hb
  have hK : (0 : ℚ) < Kc := by unfold Kc; positivity
  rw [abs_of_pos hK] at hb
  have hc' : ((iabsum 25 (ishift (Cj j) qf) : ℕ) : ℚ) * 2 ^ 34 ≤ Kc := by
    unfold Kc; exact_mod_cast hc
  have h3 : |peval fpoly w| * 2 ^ 34 * Kc ≤ 1 * Kc := by
    calc |peval fpoly w| * 2 ^ 34 * Kc = |peval fpoly w| * Kc * 2 ^ 34 := by ring
      _ ≤ _ * 2 ^ 34 := by gcongr
      _ ≤ Kc := hc'
      _ = 1 * Kc := (one_mul _).symm
  have h4 := le_of_mul_le_mul_right h3 hK
  rw [rabs_eq, ceps, le_div_iff₀ (by norm_num)]
  exact h4

theorem cert (w : Rat) (h1 : clo ≤ w) (h2 : w ≤ chi) : (w * w * Pw w ^ 3 - 1).abs ≤ ceps := by
  rw [← fpoly_eval]
  refine cover fpoly clo chh ceps 63 (fun j hj => chunk_bound j hj) w h1 ?_
  · have : clo + 2 * ((63 + 1 : Nat) : Rat) * chh = chi := by
      simp only [chh, clo, chi, nch]; decide +kernel
    rw [this]; exact h2

end CbrtPoly

end


section

namespace CbrtSeed

def p2 (k : Int) : Rat := if 0 ≤ k then ((2 ^ k.toNat : Nat) : Rat) else 1 / ((2 ^ (-k).toNat : Nat) : Rat)

theorem p2_eq (k : Int) : p2 k = (2 : Rat) ^ k := by
  unfold p2
  split
  · rename_i h
    rw [← X86Float.two_zpow_natCast, Int.toNat_of_nonneg h]
  · rename_i h
    rw [← X86Float.two_zpow_natCast, Int.toNat_of_nonneg (by lia), Rat.div_def, Rat.one_mul,
      ← Rat.zpow_neg, Int.neg_neg]

theorem p2_add (a b : Int) : p2 (a + b) = p2 a * p2 b := by
  rw [p2_eq, p2_eq, p2_eq, X86Float.two_zpow_add]

theorem p2_pos (k : Int) : 0 < p2 k := by rw [p2_eq]; exact X86Float.two_zpow_pos k

def pval (n : Nat) : Rat := ((2 ^ 52 + n % 2 ^ 52 : Nat) : Rat) * p2 ((n / 2 ^ 52 : Nat) - 1075)
def xval (a : Nat) : Rat := ((2 ^ 23 + a % 2 ^ 23 : Nat) : Rat) * p2 ((a / 2 ^ 23 : Nat) - 150)

def KP : Nat := 0x428c6f552b000000
def VB (a : Nat) : Nat := KP - 178956970 * a
def slo : Rat := 3326 / 10000
def shi : Rat := 3949 / 10000

def lowOK (E0 i : Nat) : Bool :=
  decide (slo ≤ xval (E0 * 2 ^ 23 + i * 2 ^ 13) * pval (VB (E0 * 2 ^ 23 + i * 2 ^ 13 + (2 ^ 13 - 1))) ^ 3)
def highOK (E0 i : Nat) : Bool :=
  decide (xval (E0 * 2 ^ 23 + i * 2 ^ 13 + (2 ^ 13 - 1)) * pval (VB (E0 * 2 ^ 23 + i * 2 ^ 13) + 84 * 2 ^ 24) ^ 3 ≤ shi)

/-- `r / s ≤ M · 2^e`, in natural numbers. -/
def leScaled (r s M : ℕ) (e : ℤ) : Bool :=
  if 0 ≤ e then r ≤ s * M * 2 ^ e.toNat else r * 2 ^ (-e).toNat ≤ s * M

/-- `M · 2^e ≤ r / s`, in natural numbers. -/
def geScaled (r s M : ℕ) (e : ℤ) : Bool :=
  if 0 ≤ e then s * M * 2 ^ e.toNat ≤ r else s * M ≤ r * 2 ^ (-e).toNat

theorem leScaled_spec {r s M : ℕ} {e : ℤ} (hs : 0 < s) (h : leScaled r s M e = true) :
    (r / s : ℚ) ≤ M * 2 ^ e := by
  unfold leScaled at h
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ hs']
  split at h
  · rename_i he
    have h' : (r : ℚ) ≤ s * M * 2 ^ e.toNat := by exact_mod_cast of_decide_eq_true h
    rw [← Int.toNat_of_nonneg he, zpow_natCast]; linarith
  · rename_i he
    have h' : (r : ℚ) * 2 ^ (-e).toNat ≤ s * M := by exact_mod_cast of_decide_eq_true h
    have e' : e = -((-e).toNat : ℤ) := by lia
    rw [e', zpow_neg, zpow_natCast]
    have hp : (0 : ℚ) < 2 ^ (-e).toNat := by positivity
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hp]; linarith

theorem geScaled_spec {r s M : ℕ} {e : ℤ} (hs : 0 < s) (h : geScaled r s M e = true) :
    (M * 2 ^ e : ℚ) ≤ r / s := by
  unfold geScaled at h
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ hs']
  split at h
  · rename_i he
    have h' : (s : ℚ) * M * 2 ^ e.toNat ≤ r := by exact_mod_cast of_decide_eq_true h
    rw [← Int.toNat_of_nonneg he, zpow_natCast]; linarith
  · rename_i he
    have h' : (s : ℚ) * M ≤ r * 2 ^ (-e).toNat := by exact_mod_cast of_decide_eq_true h
    have e' : e = -((-e).toNat : ℤ) := by lia
    rw [e', zpow_neg, zpow_natCast]
    have hp : (0 : ℚ) < 2 ^ (-e).toNat := by positivity
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hp]; linarith

/-- `xval a · pval n ^ 3` as a natural number times a power of two. -/
theorem prod_eq (a n : ℕ) : xval a * pval n ^ 3 =
    (((2 ^ 23 + a % 2 ^ 23) * (2 ^ 52 + n % 2 ^ 52) ^ 3 : ℕ) : ℚ) *
      2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150 + 3 * (((n / 2 ^ 52 : ℕ) : ℤ) - 1075)) := by
  unfold xval pval
  have h3 : ∀ t : ℤ, (2 : ℚ) ^ (3 * t) = (2 ^ t) ^ 3 := fun t => by
    rw [mul_comm, zpow_mul]; norm_cast
  rw [p2_eq, p2_eq, zpow_add₀ (by norm_num), h3]
  push_cast
  ring

def lowOKN (E0 i : ℕ) : Bool :=
  let a := E0 * 2 ^ 23 + i * 2 ^ 13
  let n := VB (E0 * 2 ^ 23 + i * 2 ^ 13 + (2 ^ 13 - 1))
  leScaled 3326 10000 ((2 ^ 23 + a % 2 ^ 23) * (2 ^ 52 + n % 2 ^ 52) ^ 3)
    (((a / 2 ^ 23 : ℕ) : ℤ) - 150 + 3 * (((n / 2 ^ 52 : ℕ) : ℤ) - 1075))

def highOKN (E0 i : ℕ) : Bool :=
  let a := E0 * 2 ^ 23 + i * 2 ^ 13 + (2 ^ 13 - 1)
  let n := VB (E0 * 2 ^ 23 + i * 2 ^ 13) + 84 * 2 ^ 24
  geScaled 3949 10000 ((2 ^ 23 + a % 2 ^ 23) * (2 ^ 52 + n % 2 ^ 52) ^ 3)
    (((a / 2 ^ 23 : ℕ) : ℤ) - 150 + 3 * (((n / 2 ^ 52 : ℕ) : ℤ) - 1075))

theorem lowOK_of {E0 i : ℕ} (h : lowOKN E0 i = true) : lowOK E0 i = true := by
  unfold lowOK
  rw [decide_eq_true_eq, prod_eq]
  have := leScaled_spec (by norm_num) h
  simp only [slo]; push_cast at this ⊢; linarith

theorem highOK_of {E0 i : ℕ} (h : highOKN E0 i = true) : highOK E0 i = true := by
  unfold highOK
  rw [decide_eq_true_eq, prod_eq]
  have := geScaled_spec (by norm_num) h
  simp only [shi]; push_cast at this ⊢; linarith

theorem seed_okN : allBelow 3 (fun E0 => allBelow 1024 fun i =>
    lowOKN (E0 + 1) i && highOKN (E0 + 1) i) = true := by
  decide +kernel

theorem seed_ok : ∀ E0 < 3, ∀ i < 1024, (lowOK (E0 + 1) i && highOK (E0 + 1) i) = true := by
  intro E0 h i hi
  have := allBelow_eq_true_iff.1 (allBelow_eq_true_iff.1 seed_okN E0 h) i hi
  rw [Bool.and_eq_true] at this ⊢
  exact ⟨lowOK_of this.1, highOK_of this.2⟩


theorem pval_pos (n : Nat) : 0 < pval n := by
  unfold pval
  exact Rat.mul_pos (by exact_mod_cast (show 0 < 2 ^ 52 + n % 2 ^ 52 by lia)) (p2_pos _)

theorem xval_pos (n : Nat) : 0 < xval n := by
  unfold xval
  exact Rat.mul_pos (by exact_mod_cast (show 0 < 2 ^ 23 + n % 2 ^ 23 by lia)) (p2_pos _)

theorem pval_succ (n : Nat) : pval n ≤ pval (n + 1) := by
  unfold pval
  by_cases h : (n + 1) % 2 ^ 52 = 0
  · have e1 : n % 2 ^ 52 = 2 ^ 52 - 1 := by lia
    have e2 : (n + 1) / 2 ^ 52 = n / 2 ^ 52 + 1 := by lia
    rw [h, e1, e2, show (((n / 2 ^ 52 + 1 : Nat) : Int) - 1075) = ((n / 2 ^ 52 : Nat) - 1075) + 1 by lia,
      p2_add, show p2 1 = 2 from rfl]
    have := p2_pos (((n / 2 ^ 52 : Nat) : Int) - 1075)
    generalize p2 (((n / 2 ^ 52 : Nat) : Int) - 1075) = P at *
    have : ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Rat) ≤ ((2 ^ 52 + 0 : Nat) : Rat) * 2 := by
      rw [show ((2 ^ 52 + 0 : Nat) : Rat) * 2 = ((2 ^ 53 : Nat) : Rat) by
        rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul]; rfl]
      exact Rat.natCast_le_natCast.mpr (by decide)
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt ‹0 < P›)
    grind
  · have e1 : (n + 1) % 2 ^ 52 = n % 2 ^ 52 + 1 := by lia
    have e2 : (n + 1) / 2 ^ 52 = n / 2 ^ 52 := by lia
    rw [e1, e2]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia)) (Rat.le_of_lt (p2_pos _))

theorem pval_mono {n m : Nat} (h : n ≤ m) : pval n ≤ pval m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih => exact Rat.le_trans ih (pval_succ (n + d))

theorem pval_shift (n j : Nat) : pval (n + j * 2 ^ 52) = pval n * p2 j := by
  unfold pval
  rw [show (n + j * 2 ^ 52) % 2 ^ 52 = n % 2 ^ 52 by lia,
    show (((n + j * 2 ^ 52) / 2 ^ 52 : Nat) : Int) - 1075 = (((n / 2 ^ 52 : Nat) : Int) - 1075) + j by lia,
    p2_add, Rat.mul_assoc]

theorem xval_shift (a j : Nat) : xval (a + j * 2 ^ 23) = xval a * p2 j := by
  unfold xval
  rw [show (a + j * 2 ^ 23) % 2 ^ 23 = a % 2 ^ 23 by lia,
    show (((a + j * 2 ^ 23) / 2 ^ 23 : Nat) : Int) - 150 = (((a / 2 ^ 23 : Nat) : Int) - 150) + j by lia,
    p2_add, Rat.mul_assoc]

theorem xval_mono {a a' : Nat} (h : a ≤ a') (he : a / 2 ^ 23 = a' / 2 ^ 23) : xval a ≤ xval a' := by
  unfold xval
  rw [he]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia)) (Rat.le_of_lt (p2_pos _))

theorem cube_le {a b : Rat} (h : a ≤ b) (ha : 0 ≤ a) : a ^ 3 ≤ b ^ 3 := by
  have hb := Rat.le_trans ha h
  have e1 := CbrtFP.mul_le_mul' h h ha ha
  have e2 := CbrtFP.mul_le_mul' e1 h (Rat.mul_nonneg ha ha) ha
  have s1 : a ^ 3 = a * a * a := by grind
  have s2 : b ^ 3 = b * b * b := by grind
  rw [s1, s2]; exact e2

theorem cube_nonneg {a : Rat} (ha : 0 ≤ a) : 0 ≤ a ^ 3 := by
  have s1 : a ^ 3 = a * a * a := by grind
  rw [s1]; exact Rat.mul_nonneg (Rat.mul_nonneg ha ha) ha

theorem seed_range (a : Nat) (h1 : 2 ^ 23 ≤ a) (h2 : a < 0x7f800000) :
    slo ≤ xval a * pval (VB a) ^ 3 ∧ xval a * pval (VB a) ^ 3 ≤ shi := by
  have hE := seed_ok ((a / 2 ^ 23 - 1) % 3) (by lia) ((a % 2 ^ 23) / 2 ^ 13) (by lia)
  simp only [Bool.and_eq_true, lowOK, highOK, decide_eq_true_eq] at hE
  obtain ⟨hl, hh⟩ := hE
  generalize hE0 : (a / 2 ^ 23 - 1) % 3 + 1 = E0 at hl hh
  generalize hi : (a % 2 ^ 23) / 2 ^ 13 = i at hl hh
  generalize hj : (a / 2 ^ 23 - 1) / 3 = j
  have hj84 : j ≤ 84 := by lia
  have ha0 : a = (E0 * 2 ^ 23 + a % 2 ^ 23) + (3 * j) * 2 ^ 23 := by lia
  have hz : xval a * pval (VB a) ^ 3 = xval (E0 * 2 ^ 23 + a % 2 ^ 23) *
      pval (VB (E0 * 2 ^ 23 + a % 2 ^ 23) + j * 2 ^ 24) ^ 3 := by
    have e1 : VB (E0 * 2 ^ 23 + a % 2 ^ 23) + j * 2 ^ 24 = VB a + j * 2 ^ 52 := by
      unfold VB KP; lia
    rw [e1, pval_shift]
    conv => lhs; rw [ha0, xval_shift]
    rw [show ((3 * j : Nat) : Int) = (j : Int) + j + j by lia, p2_add, p2_add]
    grind
  rw [hz]
  have hx0 := xval_pos (E0 * 2 ^ 23 + a % 2 ^ 23)
  have hp0 := pval_pos (VB (E0 * 2 ^ 23 + a % 2 ^ 23) + j * 2 ^ 24)
  constructor
  · refine Rat.le_trans hl (CbrtFP.mul_le_mul' (xval_mono (by lia) (by lia)) (cube_le ?_ ?_)
      (Rat.le_of_lt (xval_pos _)) ?_)
    · exact pval_mono (by unfold VB KP; lia)
    · exact Rat.le_of_lt (pval_pos _)
    · exact cube_nonneg (Rat.le_of_lt (pval_pos _))
  · refine Rat.le_trans (CbrtFP.mul_le_mul' (xval_mono (by lia) (by lia)) (cube_le ?_ ?_)
      (Rat.le_of_lt hx0) ?_) hh
    · exact pval_mono (by unfold VB KP; lia)
    · exact Rat.le_of_lt hp0
    · exact cube_nonneg (Rat.le_of_lt hp0)

end CbrtSeed

end


section
open X86Float CbrtFP CbrtPoly

namespace CbrtChain

def u : Rat := (2 : Rat) ^ (-53 : Int)

theorem u_eq : u = 1 / 9007199254740992 := by decide +kernel

/-- Magnitude range. -/
def Rng (i j : Int) (q : Rat) : Prop := (2 : Rat) ^ i ≤ q.abs ∧ q.abs ≤ (2 : Rat) ^ j

theorem Rng.mul {i j k l : Int} {a b : Rat} (h1 : Rng i j a) (h2 : Rng k l b) :
    Rng (i + k) (j + l) (a * b) := by
  unfold Rng at *
  rw [abs_mul, X86Float.two_zpow_add, X86Float.two_zpow_add]
  exact ⟨mul_le_mul' h1.1 h2.1 (Rat.le_of_lt (X86Float.two_zpow_pos _)) (Rat.le_of_lt (X86Float.two_zpow_pos _)),
    mul_le_mul' h1.2 h2.2 Rat.abs_nonneg Rat.abs_nonneg⟩

theorem Rng.mono {i j i' j' : Int} {a : Rat} (h : Rng i j a) (hi : i' ≤ i) (hj : j ≤ j') : Rng i' j' a :=
  ⟨Rat.le_trans (X86Float.two_zpow_le_two_zpow hi) h.1, Rat.le_trans h.2 (X86Float.two_zpow_le_two_zpow hj)⟩

theorem two_zpow_sub_one (i : Int) : (2 : Rat) ^ (i - 1) = (2 : Rat) ^ i / 2 := by
  rw [X86Float.two_zpow_sub]; rfl

theorem two_zpow_add_one (i : Int) : (2 : Rat) ^ (i + 1) = (2 : Rat) ^ i * 2 := by
  rw [X86Float.two_zpow_add]; rfl

theorem _root_.CbrtM.CbrtFP.Close.rng {d r q : Rat} {i j : Int} (h : Close d r q) (hd : d ≤ 1 / 2) (hd0 : 0 ≤ d)
    (hq : Rng i j q) : Rng (i - 1) (j + 1) r := by
  have l := h.lower
  have u := h.upper
  unfold Rng at *
  rw [two_zpow_sub_one, two_zpow_add_one]
  have a1 := Rat.mul_le_mul_of_nonneg_right hd (Rat.abs_nonneg (x := q))
  have a2 := Rat.mul_le_mul_of_nonneg_right hd0 (Rat.abs_nonneg (x := q))
  constructor <;> grind

theorem close_round {r q : Rat} (h : (r - q).abs ≤ q.abs * (2 : Rat) ^ (-53 : Int)) : Close u r q := by
  unfold Close u; rw [Rat.mul_comm]; exact h

theorem rng_lim {i j : Int} {q : Rat} (h : Rng i j q) (hi : -1000 ≤ i) (hj : j ≤ 1000) :
    (2 : Rat) ^ (-1000 : Int) ≤ q.abs ∧ q.abs ≤ (2 : Rat) ^ (1000 : Int) :=
  ⟨Rat.le_trans (X86Float.two_zpow_le_two_zpow hi) h.1, Rat.le_trans h.2 (X86Float.two_zpow_le_two_zpow hj)⟩

macro "rnum" : tactic => `(tactic| first | (simp only [u_eq]; decide +kernel) | decide +kernel)

theorem u_nonneg : 0 ≤ u := Rat.le_of_lt (X86Float.two_zpow_pos _)

/-- One multiplication, with the errors of the operands. -/
theorem stepMul {A B : BitVec 64} {a b qa qb da db d : Rat} {i1 j1 i2 j2 : Int}
    (ha : F64.toRat? A = some a) (hb : F64.toRat? B = some b) (ca : Close da a qa) (cb : Close db b qb)
    (hda : 0 ≤ da) (hdb : 0 ≤ db) (hda2 : da ≤ 1 / 2) (hdb2 : db ≤ 1 / 2)
    (ra : Rng i1 j1 qa) (rb : Rng i2 j2 qb) (hi : -1000 ≤ i1 + i2 - 2) (hj : j1 + j2 + 2 ≤ 1000)
    (hd : u + (da + db + da * db) + u * (da + db + da * db) ≤ d) :
    ∃ r, F64.toRat? (F64.mul A B) = some r ∧ Close d r (qa * qb) := by
  have r2 := Rng.mul (ca.rng hda2 hda ra) (cb.rng hdb2 hdb rb)
  obtain ⟨l1, l2⟩ := rng_lim r2 (by lia) (by lia)
  obtain ⟨r, hr, hc⟩ := mul_close ha hb l1 l2
  exact ⟨r, hr, ((close_round hc).trans (ca.mul cb) u_nonneg).mono hd⟩

/-- One addition of a constant, with the error of the variable operand. -/
theorem stepAdd {A C : BitVec 64} {a qa c da e d AA BB : Rat} {i j : Int}
    (ha : F64.toRat? A = some a) (hc : F64.toRat? C = some c) (ca : Close da a qa)
    (hda : 0 ≤ da) (hA : qa.abs ≤ AA) (hB : BB ≤ (qa + c).abs) (he : da * AA ≤ e * BB)
    (he0 : 0 ≤ e) (he2 : e ≤ 1 / 2)
    (rq : Rng i j (qa + c)) (hi : -1000 ≤ i - 1) (hj : j + 1 ≤ 1000)
    (hd : u + e + u * e ≤ d) :
    ∃ r, F64.toRat? (F64.add A C) = some r ∧ Close d r (qa + c) := by
  have c1 := ca.add_const hda hA hB e he he0
  obtain ⟨l1, l2⟩ := rng_lim (c1.rng he2 he0 rq) (by lia) (by lia)
  obtain ⟨r, hr, hc'⟩ := add_close ha hc l1 l2
  exact ⟨r, hr, ((close_round hc').trans c1 u_nonneg).mono hd⟩


def bCL : BitVec 64 := 0xc08c11a8656dc7c7#64
def bCD : BitVec 64 := 0x40862277b84f74c8#64
def bP0 : BitVec 64 := 0xbfe66025f66433f8#64
def bQ0 : BitVec 64 := 0x3fd2f387949a6032#64
def bP1 : BitVec 64 := 0xbfbfbaf30d43a8b8#64
def bQ1 : BitVec 64 := 0x3fb3fc56bb4f75e6#64
def bP2 : BitVec 64 := 0xbff50e322cb9b328#64
def bQ2 : BitVec 64 := 0x3fe0cd941c4e2e90#64

theorem vCL : F64.toRat? bCL = some cCL := by decide +kernel
theorem vCD : F64.toRat? bCD = some cCD := by decide +kernel
theorem vP0 : F64.toRat? bP0 = some cP0 := by decide +kernel
theorem vQ0 : F64.toRat? bQ0 = some cQ0 := by decide +kernel
theorem vP1 : F64.toRat? bP1 = some cP1 := by decide +kernel
theorem vQ1 : F64.toRat? bQ1 = some cQ1 := by decide +kernel
theorem vP2 : F64.toRat? bP2 = some cP2 := by decide +kernel
theorem vQ2 : F64.toRat? bQ2 = some cQ2 := by decide +kernel

/-- One quadratic factor `(z + P) z + Q`, as computed. -/
def qfac (z P Q : BitVec 64) : BitVec 64 := F64.add (F64.mul (F64.add z P) z) Q

/-- The floating-point evaluation, from `X = x` (widened) and the seed `V`. -/
def fastY (X V : BitVec 64) : BitVec 64 :=
  let s1 := F64.mul V V
  let a := F64.mul X V
  let z := F64.mul s1 a
  let bb := F64.mul a V
  let L := F64.mul (F64.add (F64.mul z bCL) bCD) bb
  F64.mul (F64.mul L (qfac z bP0 bQ0)) (F64.mul (qfac z bP1 bQ1) (qfac z bP2 bQ2))

theorem abs_bounds {q lo hi : Rat} (h1 : lo ≤ q) (h2 : q ≤ hi) (h0 : 0 ≤ lo) : lo ≤ q.abs ∧ q.abs ≤ hi := by
  rw [Rat.abs_of_nonneg (Rat.le_trans h0 h1)]; exact ⟨h1, h2⟩

theorem abs_bounds_neg {q lo hi : Rat} (h1 : lo ≤ q) (h2 : q ≤ hi) (h0 : hi ≤ 0) : -hi ≤ q.abs ∧ q.abs ≤ -lo := by
  rw [Rat.abs_of_nonpos (Rat.le_trans h2 h0)]; grind

theorem rng_of {q lo hi : Rat} (i j : Int) (h : lo ≤ q.abs ∧ q.abs ≤ hi) (hi' : (2 : Rat) ^ i ≤ lo)
    (hj : hi ≤ (2 : Rat) ^ j) : Rng i j q := ⟨Rat.le_trans hi' h.1, Rat.le_trans h.2 hj⟩

theorem close_bounds {d r q : Rat} (h : Close d r q) : q - d * q.abs ≤ r ∧ r ≤ q + d * q.abs := by
  unfold Close at h; rw [abs_le_iff] at h; grind

/-- The quadratic factor, given `z ∈ [clo, chi]`. -/
theorem qfac_close {Z P Q : BitVec 64} {z p q A B e : Rat} (hZ : F64.toRat? Z = some z)
    (hP : F64.toRat? P = some p) (hQ : F64.toRat? Q = some q)
    (htr : Rng (-4) 0 (z + p)) (hA : ((z + p) * z).abs ≤ A) (hB : B ≤ ((z + p) * z + q).abs)
    (he : 3 * u * A ≤ e * B) (he0 : 0 ≤ e) (he2 : e ≤ 1 / 2) (hz : Rng (-2) 0 z)
    (hr : Rng (-6) 0 ((z + p) * z + q)) :
    ∃ r, F64.toRat? (qfac Z P Q) = some r ∧ Close (e + 2 * u) r ((z + p) * z + q) := by
  have hu := u_eq
  have z0 : Close 0 z z := Close.refl Rat.le_refl
  have hz0 : z.abs ≤ z.abs := Rat.le_refl
  obtain ⟨t, ht, ct⟩ := stepAdd (e := 0) (d := u) (AA := z.abs) (BB := 0) hZ hP z0 Rat.le_refl hz0
    (Rat.abs_nonneg) (by grind) Rat.le_refl (by rnum) htr (by lia) (by lia) (by grind)
  obtain ⟨m, hm, cm⟩ := stepMul (d := 3 * u) ht hZ ct z0 u_nonneg Rat.le_refl (by rnum) (by rnum)
    htr hz (by lia) (by lia) (by rnum)
  unfold qfac
  obtain ⟨r, hr', cr⟩ := stepAdd (d := e + 2 * u) hm hQ cm (by rnum) hA hB he he0 he2 hr
    (by lia) (by lia) (by
      have := Rat.mul_le_mul_of_nonneg_left he2 u_nonneg
      have := u_nonneg
      grind)
  exact ⟨r, hr', cr⟩


theorem sq_nonneg' (a : Rat) : 0 ≤ a * a := by
  rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind

theorem sq_lower (z P Q B : Rat) (h : B ≤ Q - P * P / 4) : B ≤ (z + P) * z + Q := by
  have := sq_nonneg' (z + P / 2)
  grind

theorem abs_mul_le {a b A B : Rat} (ha : a.abs ≤ A) (hb : b.abs ≤ B) : (a * b).abs ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul' ha hb Rat.abs_nonneg Rat.abs_nonneg

theorem fac_facts {z P Q T A B : Rat} (zlo : clo ≤ z) (zhi : z ≤ chi) (hT1 : -T ≤ clo + P)
    (hT2 : chi + P ≤ T) (hTA : T * chi ≤ A) (hB : B ≤ Q - P * P / 4) (hB0 : 1 / 64 ≤ B)
    (hAQ : A + Q ≤ 1) :
    ((z + P) * z).abs ≤ A ∧ B ≤ ((z + P) * z + Q).abs ∧ Rng (-6) 0 ((z + P) * z + Q) := by
  have h0 : 0 ≤ clo := by unfold clo; rnum
  have e1 : ((z + P) * z).abs ≤ A := by
    refine Rat.le_trans (abs_mul_le (A := T) (B := chi) ?_ ?_) hTA
    · rw [abs_le_iff]; grind
    · rw [Rat.abs_of_nonneg (by grind)]; exact zhi
  have e2 := sq_lower z P Q B hB
  have e3 : B ≤ ((z + P) * z + Q).abs := by
    rw [Rat.abs_of_nonneg (by grind)]; exact e2
  refine ⟨e1, e3, rng_of _ _ ⟨e3, Rat.le_refl⟩ (Rat.le_trans (by rnum) hB0) ?_⟩
  rw [Rat.abs_of_nonneg (by grind)]
  have := (le_abs ((z + P) * z)).1
  have : (1 : Rat) ≤ 2 ^ (0 : Int) := by rnum
  grind

def eta : Rat := 1 / 2 ^ 34 + 1 / 2 ^ 44

theorem chain (X V : BitVec 64) (x Xr v : Rat) (hX : F64.toRat? X = some Xr) (hXc : Close u Xr x)
    (hV : F64.toRat? V = some v) (hv : Rng (-50) 50 v) (hx : Rng (-130) 130 x)
    (hs1 : CbrtSeed.slo ≤ x * (v * v * v)) (hs2 : x * (v * v * v) ≤ CbrtSeed.shi) :
    ∃ y, F64.toRat? (fastY X V) = some y ∧ Close eta (y * y * y) x := by
  have hu := u_eq
  have hu0 := u_nonneg
  have v0 : Close 0 v v := Close.refl Rat.le_refl
  obtain ⟨s1, hs1v, cs1⟩ := stepMul (d := u) hV hV v0 v0 Rat.le_refl Rat.le_refl (by rnum) (by rnum)
    hv hv (by lia) (by lia) (by rnum)
  obtain ⟨a, ha, ca⟩ := stepMul (d := 3 * u) hX hV hXc v0 hu0 Rat.le_refl (by rnum) (by rnum)
    hx hv (by lia) (by lia) (by rnum)
  obtain ⟨z, hz, cz⟩ := stepMul (d := 7 * u) hs1v ha cs1 ca hu0 (by rnum) (by rnum) (by rnum)
    (hv.mul hv) (hx.mul hv) (by lia) (by lia) (by rnum)
  obtain ⟨bb, hbb, cbb⟩ := stepMul (d := 5 * u) ha hV ca v0 (by rnum) Rat.le_refl (by rnum) (by rnum)
    (hx.mul hv) hv (by lia) (by lia) (by rnum)
  -- the range of `z`
  have hz0 : v * v * (x * v) = x * (v * v * v) := by grind
  have zb := close_bounds cz
  rw [hz0] at zb
  have hz0p : 0 ≤ x * (v * v * v) := Rat.le_trans (by unfold CbrtSeed.slo; rnum) hs1
  rw [Rat.abs_of_nonneg hz0p] at zb
  have zlo : clo ≤ z := by
    unfold clo; unfold CbrtSeed.slo at hs1; rw [hu] at zb; grind
  have zhi : z ≤ chi := by
    unfold chi; unfold CbrtSeed.shi at hs2; rw [hu] at zb; grind
  have zr : Rng (-2) 0 z := rng_of _ _ (abs_bounds zlo zhi (by unfold clo; rnum))
    (by unfold clo; rnum) (by unfold chi; rnum)
  have zc : Close 0 z z := Close.refl Rat.le_refl
  -- `L`
  obtain ⟨m5, hm5, cm5⟩ := stepMul (d := u) hz vCL zc (Close.refl Rat.le_refl) Rat.le_refl
    Rat.le_refl (by rnum) (by rnum) zr (i2 := 9) (j2 := 10)
    (rng_of _ _ (abs_bounds_neg Rat.le_refl Rat.le_refl (by unfold cCL; rnum))
      (by unfold cCL; rnum) (by unfold cCL; rnum)) (by lia) (by lia) (by rnum)
  have zl1 : chi * cCL ≤ z * cCL := by unfold cCL; grind
  have zl2 : z * cCL ≤ clo * cCL := by unfold cCL; grind
  obtain ⟨L, hL, cL⟩ := stepAdd (d := 4 * u) (e := 2 * u) (AA := 356) (BB := 352) (i := 8) (j := 9)
    hm5 vCD cm5 hu0
    (Rat.le_trans (abs_bounds_neg zl1 zl2 (by unfold cCL clo; rnum)).2 (by unfold cCL chi; rnum))
    (Rat.le_trans (by unfold cCL cCD chi; rnum)
      (abs_bounds (Rat.add_le_add_right.mpr zl1) (Rat.add_le_add_right.mpr zl2) (by unfold cCL cCD chi; rnum)).1)
    (by rnum) (by rnum) (by rnum)
    (rng_of _ _ (abs_bounds (Rat.add_le_add_right.mpr zl1) (Rat.add_le_add_right.mpr zl2) (by unfold cCL cCD chi; rnum))
      (by unfold cCL cCD chi; rnum) (by unfold cCL cCD clo; rnum))
    (by lia) (by lia) (by rnum)
  obtain ⟨Lb, hLb, cLb⟩ := stepMul (d := 12 * u) hL hbb cL cbb (by rnum) (by rnum) (by rnum) (by rnum)
    (rng_of 8 9 (abs_bounds (Rat.add_le_add_right.mpr zl1) (Rat.add_le_add_right.mpr zl2) (by unfold cCL cCD chi; rnum))
      (by unfold cCL cCD chi; rnum) (by unfold cCL cCD clo; rnum))
    ((hx.mul hv).mul hv) (by lia) (by lia) (by rnum)
  -- the quadratic factors
  obtain ⟨f0A, f0B, f0R⟩ := fac_facts (P := cP0) (Q := cQ0) (T := 3668 / 10000) (A := 145 / 1000)
    (B := 1738 / 10000) zlo zhi (by unfold cP0 clo; rnum) (by unfold cP0 chi; rnum)
    (by unfold chi; rnum) (by unfold cP0 cQ0; rnum) (by rnum) (by unfold cQ0; rnum)
  obtain ⟨q0, hq0, cq0⟩ := qfac_close (e := 3 * u) hz vP0 vQ0
    (rng_of _ _ (abs_bounds_neg (Rat.add_le_add_right.mpr zlo) (Rat.add_le_add_right.mpr zhi)
      (by unfold cP0 chi; rnum)) (by unfold cP0 chi; rnum) (by unfold cP0 clo; rnum))
    f0A f0B (by rnum) (by rnum) (by rnum) zr f0R
  obtain ⟨f1A, f1B, f1R⟩ := fac_facts (P := cP1) (Q := cQ1) (T := 2711 / 10000) (A := 1071 / 10000)
    (B := 742 / 10000) zlo zhi (by unfold cP1 clo; rnum) (by unfold cP1 chi; rnum)
    (by unfold chi; rnum) (by unfold cP1 cQ1; rnum) (by rnum) (by unfold cQ1; rnum)
  obtain ⟨q1, hq1, cq1⟩ := qfac_close (e := 5 * u) hz vP1 vQ1
    (rng_of _ _ (abs_bounds (Rat.add_le_add_right.mpr zlo) (Rat.add_le_add_right.mpr zhi)
      (by unfold cP1 clo; rnum)) (by unfold cP1 clo; rnum) (by unfold cP1 chi; rnum))
    f1A f1B (by rnum) (by rnum) (by rnum) zr f1R
  obtain ⟨f2A, f2B, f2R⟩ := fac_facts (P := cP2) (Q := cQ2) (T := 9835 / 10000) (A := 3885 / 10000)
    (B := 921 / 10000) zlo zhi (by unfold cP2 clo; rnum) (by unfold cP2 chi; rnum)
    (by unfold chi; rnum) (by unfold cP2 cQ2; rnum) (by rnum) (by unfold cQ2; rnum)
  obtain ⟨q2, hq2, cq2⟩ := qfac_close (e := 13 * u) hz vP2 vQ2
    (rng_of _ _ (abs_bounds_neg (Rat.add_le_add_right.mpr zlo) (Rat.add_le_add_right.mpr zhi)
      (by unfold cP2 chi; rnum)) (by unfold cP2 chi; rnum) (by unfold cP2 clo; rnum))
    f2A f2B (by rnum) (by rnum) (by rnum) zr f2R
  -- the products
  have rLb : Rng (8 - 230) (9 + 230) ((z * cCL + cCD) * (x * v * v)) :=
    (rng_of 8 9 (abs_bounds (Rat.add_le_add_right.mpr zl1) (Rat.add_le_add_right.mpr zl2)
      (by unfold cCL cCD chi; rnum)) (by unfold cCL cCD chi; rnum) (by unfold cCL cCD clo; rnum)).mul
      ((hx.mul hv).mul hv)
  obtain ⟨y1, hy1, cy1⟩ := stepMul (d := 20 * u) hLb hq0 cLb cq0 (by rnum) (by rnum) (by rnum) (by rnum)
    rLb f0R (by lia) (by lia) (by rnum)
  obtain ⟨y2, hy2, cy2⟩ := stepMul (d := 25 * u) hq1 hq2 cq1 cq2 (by rnum) (by rnum) (by rnum) (by rnum)
    f1R f2R (by lia) (by lia) (by rnum)
  obtain ⟨y, hy, cy⟩ := stepMul (d := 48 * u) hy1 hy2 cy1 cy2 (by rnum) (by rnum) (by rnum) (by rnum)
    (rLb.mul f0R) (f1R.mul f2R) (by lia) (by lia) (by rnum)
  refine ⟨y, hy, ?_⟩
  have c3 := ((cy.mul cy).mul cy).mono (e := 150 * u) (by rnum)
  have hid : (z * cCL + cCD) * (x * v * v) * ((z + cP0) * z + cQ0) * (((z + cP1) * z + cQ1) * ((z + cP2) * z + cQ2)) *
      ((z * cCL + cCD) * (x * v * v) * ((z + cP0) * z + cQ0) * (((z + cP1) * z + cQ1) * ((z + cP2) * z + cQ2))) *
      ((z * cCL + cCD) * (x * v * v) * ((z + cP0) * z + cQ0) * (((z + cP1) * z + cQ1) * ((z + cP2) * z + cQ2))) =
      x * ((v * v * (x * v)) * (v * v * (x * v))) * Pw z ^ 3 := by
    unfold Pw Lw Qf
    generalize z * cCL + cCD = L
    generalize (z + cP0) * z + cQ0 = A
    generalize (z + cP1) * z + cQ1 = B
    generalize (z + cP2) * z + cQ2 = C
    grind
  rw [hid] at c3
  have csym := cz.symm (e := 8 * u) (by rnum) (by rnum)
  have cz2 := (csym.mul csym).mono (e := 17 * u) (by rnum)
  have cx : Close 0 x x := Close.refl Rat.le_refl
  have cP : Close 0 (Pw z ^ 3) (Pw z ^ 3) := Close.refl Rat.le_refl
  have c4 := ((cx.mul cz2).mul cP).mono (e := 17 * u) (by rnum)
  have hc := cert z zlo zhi
  have certC : Close ceps (z * z * Pw z ^ 3) 1 := by
    unfold Close; rw [show (1 : Rat).abs = 1 by rnum, Rat.mul_one]; exact hc
  have c5 := cx.mul certC
  rw [← Rat.mul_assoc x (z * z) (Pw z ^ 3), Rat.mul_one] at c5
  have c6 := (c3.trans c4 (by rnum)).trans c5 (by rnum)
  refine c6.mono ?_
  unfold eta ceps
  rnum

end CbrtChain

end


section
open X86Float

namespace CbrtF32

def rne (N D : Nat) : Nat := (LitConv.divRound .nearestEven false N D).1

theorem rne_bounds (N D : Nat) : N / D ≤ rne N D ∧ rne N D ≤ N / D + 1 := by
  unfold rne LitConv.divRound
  simp only
  split <;> (try split) <;> (try split) <;> lia

theorem toF32_normal (Y : BitVec 64) (hE1 : 897 ≤ Bits.bexp (f := Format.binary64) Y)
    (hE2 : Bits.bexp (f := Format.binary64) Y ≤ 1149) :
    (F64.toF32 Y).toNat = (if Bits.sign (f := Format.binary64) Y then 2 ^ 31 else 0) +
      (Bits.bexp (f := Format.binary64) Y - 897) * 2 ^ 23 +
      rne (2 ^ 52 + Bits.frac (f := Format.binary64) Y) (2 ^ 29) := by
  have hd : decode (f := Format.binary64) Y = .finite (Bits.sign (f := Format.binary64) Y)
      (Bits.bexp (f := Format.binary64) Y) (Bits.frac (f := Format.binary64) Y) := by
    unfold decode
    have : ¬ Bits.bexp (f := Format.binary64) Y = Format.binary64.maxBExp := by
      show ¬ _ = 2047; lia
    simp only [this, ↓reduceIte]
  unfold F64.toF32 F64.toF32With Spec.convert
  rw [hd]
  simp only
  generalize Bits.sign (f := Format.binary64) Y = s at *
  generalize hbe : Bits.bexp (f := Format.binary64) Y = be at *
  generalize hm : Bits.frac (f := Format.binary64) Y = m at *
  have hm2 : m < 2 ^ 52 := hm ▸ Bits.frac_lt (f := Format.binary64) Y
  have hbe0 : be ≠ 0 := by lia
  have hr : (Value.finite s be m : Value Format.binary64).rat =
      Value.signRat s * ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) := by
    simp only [Value.rat, Value.toRat?, Value.sig, Value.qexp, hbe0, ↓reduceIte, Option.getD_some]
    congr 2
    rw [show max be 1 = be by lia]
    show (be : Int) - ((1023 : Nat) : Int) - ((52 : Nat) : Int) = _
    lia
  rw [hr, show (Value.finite s be m : Value Format.binary64).sign = s from rfl]
  have hpos : 0 < ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) :=
    Rat.mul_pos (by exact_mod_cast (show 0 < 2 ^ 52 + m by lia)) (X86Float.two_zpow_pos _)
  have hq0 : Value.signRat s * ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) ≠ 0 := by
    cases s <;> simp only [Value.signRat] <;> grind
  have hneg : decide (Value.signRat s * ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) < 0) = s := by
    cases s <;> simp only [Value.signRat] <;> simp <;> grind
  have habs : (Value.signRat s * ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075)).abs =
      ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) := by
    cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte]
    · rw [Rat.one_mul, Rat.abs_of_nonneg (Rat.le_of_lt hpos)]
    · rw [Rat.abs_of_nonpos (by grind)]; grind
  have hA : (if s = true then -(Value.signRat s * ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075))
      else Value.signRat s * ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075)) =
      ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) := by
    cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte] <;> grind
  have hlog : Rat'.log2 (((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075)) = (be : Int) - 1023 := by
    apply Rat'.log2_eq_of_bounds
    · rw [show (be : Int) - 1023 = ((52 : Nat) : Int) + ((be : Int) - 1075) by lia, X86Float.two_zpow_add,
        X86Float.two_zpow_natCast]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia))
        (Rat.le_of_lt (X86Float.two_zpow_pos _))
    · rw [show (be : Int) - 1023 + 1 = ((53 : Nat) : Int) + ((be : Int) - 1075) by lia, X86Float.two_zpow_add,
        X86Float.two_zpow_natCast]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by lia)) (X86Float.two_zpow_pos _)
  have hQ : Format.binary32.quantumExp ((be : Int) - 1023) = (be : Int) - 1046 := by
    rw [Grid.quantumExp_of_le (by show (-126 : Int) ≤ _; lia)]; show _ - ((23 : Nat) : Int) = _; lia
  have hdiv : ((2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 1075) / (2 : Rat) ^ ((be : Int) - 1046) =
      ((2 ^ 52 + m : Nat) : Rat) / ((2 ^ 29 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc, ← Rat.div_def, ← X86Float.two_zpow_sub,
      show (be : Int) - 1075 - ((be : Int) - 1046) = -((29 : Nat) : Int) by lia, Rat.zpow_neg,
      X86Float.two_zpow_natCast, ← Rat.div_def]
  unfold Spec.finite roundBits X86Float.round
  simp only [hq0, ↓reduceIte, hneg, hA, hlog, hQ, hdiv, LitConv.roundToInt_natDiv _ _ (show 0 < 2 ^ 29 by lia)]
  have hdr : (LitConv.divRound RoundingMode.nearestEven s (2 ^ 52 + m) (2 ^ 29)).fst = rne (2 ^ 52 + m) (2 ^ 29) := by
    cases s <;> rfl
  rw [hdr]
  have hb := rne_bounds (2 ^ 52 + m) (2 ^ 29)
  generalize rne (2 ^ 52 + m) (2 ^ 29) = r at hb ⊢
  have hb1 : 2 ^ 23 ≤ r := by lia
  have hb2 : r ≤ 2 ^ 24 := by lia
  have hp : (2 : Nat) ^ Format.binary32.p = 2 ^ 24 := rfl
  have hf : (2 : Nat) ^ Format.binary32.fracBits = 2 ^ 23 := rfl
  have hbound : ∀ k : Int, k ≤ 104 → ¬ Format.binary32.maxQuantumExp < k := fun k hk => by
    show ¬ (104 : Int) < k; lia
  have hemin : Format.binary32.emin - (Format.binary32.fracBits : Int) = -149 := rfl
  by_cases hc : r = 2 ^ 24
  · subst hc
    simp only [hp, ↓reduceIte, hbound ((be : Int) - 1046 + 1) (by lia), hf, Nat.lt_irrefl]
    rw [encode]; erw [Bits.toNat_ofFields (f := Format.binary32) (by show _ < 256; rw [hemin]; lia) (by show _ < 2 ^ 23; lia)]; rw [hemin]
    have e1 : Format.binary32.e + Format.binary32.fracBits = 31 := rfl
    have e2 : Format.binary32.fracBits = 23 := rfl
    rw [e1, e2]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> lia
  · simp only [hp, hc, ↓reduceIte, hbound ((be : Int) - 1046) (by lia), hf,
      show ¬ r < 2 ^ 23 by lia]
    rw [encode]; erw [Bits.toNat_ofFields (f := Format.binary32) (by show _ < 256; rw [hemin]; lia) (by show _ < 2 ^ 23; lia)]; rw [hemin]
    have e1 : Format.binary32.e + Format.binary32.fracBits = 31 := rfl
    have e2 : Format.binary32.fracBits = 23 := rfl
    rw [e1, e2]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> lia

end CbrtF32

end


section
open X86Float CbrtFP CbrtPoly CbrtChain CbrtF32 CbrtImpl

namespace CbrtFinal

theorem eta_eq : eta = 1 / 2 ^ 34 + 1 / 2 ^ 44 := rfl

theorem cubic_up (A : Rat) (h1 : 2 ^ 50 ≤ A) (h2 : A ≤ 2 ^ 53 + 2 ^ 28) :
    (A - 262144) * (A - 262144) * (A - 262144) < (1 - eta) * (A * A * A) := by
  rw [eta_eq]
  have hc : 3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * (2 ^ 53 + 2 ^ 28) ≤
      3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * A := by grind
  have p1 := mul_le_mul' h1 hc (by decide +kernel) (by decide +kernel)
  have hA : 0 < A := Std.lt_of_lt_of_le (by decide +kernel) h1
  have p3 : 0 < A * (A * (3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * A) - 3 * 262144 * 262144) :=
    Rat.mul_pos hA (by
      have : (0 : Rat) < 2 ^ 50 * (3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * (2 ^ 53 + 2 ^ 28)) -
          3 * 262144 * 262144 := by decide +kernel
      grind)
  have e : (1 - (1 / 2 ^ 34 + 1 / 2 ^ 44)) * (A * A * A) - (A - 262144) * (A - 262144) * (A - 262144) =
      A * (A * (3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * A) - 3 * 262144 * 262144) + 262144 * 262144 * 262144 := by
    grind
  grind

theorem cubic_dn (A : Rat) (h1 : 0 ≤ A) (h2 : A ≤ 2 ^ 53) :
    (1 + eta) * (A * A * A) < (A + 262144) * (A + 262144) * (A + 262144) := by
  rw [eta_eq]
  have hc : 0 ≤ 3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * A := by grind
  have p1 := Rat.mul_nonneg (Rat.mul_nonneg h1 h1) hc
  have p2 := Rat.mul_nonneg h1 (show (0 : Rat) ≤ 3 * 262144 * 262144 by decide +kernel)
  have e : (A + 262144) * (A + 262144) * (A + 262144) - (1 + (1 / 2 ^ 34 + 1 / 2 ^ 44)) * (A * A * A) =
      A * A * (3 * 262144 - (1 / 2 ^ 34 + 1 / 2 ^ 44) * A) + A * (3 * 262144 * 262144) + 262144 * 262144 * 262144 := by
    grind
  have : (0 : Rat) < 262144 * 262144 * 262144 := by decide +kernel
  grind


theorem cube_mono_rat {a b : Rat} (h : a ≤ b) (ha : 0 ≤ a) : a * a * a ≤ b * b * b := by
  have e1 := mul_le_mul' h h ha ha
  exact mul_le_mul' e1 h (Rat.mul_nonneg ha ha) ha

theorem cast_cube (n : Nat) : ((n * n * n : Nat) : Rat) = (n : Rat) * n * n := by push_cast; rfl

/-- The main case: the double `W / 2^28` approximates the cube root of `N`. -/
theorem core_round (W N : Nat) (hW1 : 2 ^ 52 ≤ W) (hW2 : W < 2 ^ 53)
    (hlo : (1 - eta) * ((N : Rat) * 2 ^ 84) ≤ (W : Rat) * W * W)
    (hhi : (W : Rat) * W * W ≤ (1 + eta) * ((N : Rat) * 2 ^ 84))
    (hchk : 2 ^ 19 ≤ (W + 268697600) % 2 ^ 29) : rne W (2 ^ 29) = (icbrt N + 1) / 2 := by
  have hk : 2 ^ 28 * (2 * rne W (2 ^ 29) - 1) + 2 ^ 18 ≤ W ∧ W + 2 ^ 18 ≤ 2 ^ 28 * (2 * rne W (2 ^ 29) + 1) ∧
      2 ^ 23 ≤ rne W (2 ^ 29) ∧ rne W (2 ^ 29) ≤ 2 ^ 24 := by
    unfold rne LitConv.divRound
    simp only
    split <;> (try split) <;> (try split) <;> lia
  generalize rne W (2 ^ 29) = k at hk ⊢
  obtain ⟨k1, k2, k3, k4⟩ := hk
  have hw0 : (0 : Rat) ≤ W := Rat.natCast_nonneg
  have heta : 0 < 1 - eta := by rw [eta_eq]; decide +kernel
  have heta' : 0 < 1 + eta := by rw [eta_eq]; decide +kernel
  have p84 : (0 : Rat) < 2 ^ 84 := by decide +kernel
  -- `N < (2k+1)^3`
  have up : N < (2 * k + 1) * (2 * k + 1) * (2 * k + 1) := by
    have hA : ((W : Rat)) ≤ ((2 ^ 28 * (2 * k + 1) : Nat) : Rat) - 262144 := by
      have : ((W + 2 ^ 18 : Nat) : Rat) ≤ ((2 ^ 28 * (2 * k + 1) : Nat) : Rat) := Rat.natCast_le_natCast.mpr k2
      push_cast at this ⊢; grind
    have c1 := cube_mono_rat hA hw0
    have c2 := cubic_up ((2 ^ 28 * (2 * k + 1) : Nat) : Rat)
      (by have : 2 ^ 50 ≤ 2 ^ 28 * (2 * k + 1) := by lia
          exact_mod_cast this)
      (by have : 2 ^ 28 * (2 * k + 1) ≤ 2 ^ 53 + 2 ^ 28 := by lia
          exact_mod_cast this)
    have e : ((2 ^ 28 * (2 * k + 1) : Nat) : Rat) * ((2 ^ 28 * (2 * k + 1) : Nat) : Rat) *
        ((2 ^ 28 * (2 * k + 1) : Nat) : Rat) = (((2 * k + 1) * (2 * k + 1) * (2 * k + 1) : Nat) : Rat) * 2 ^ 84 := by
      push_cast; grind
    rw [e] at c2
    have : (1 - eta) * ((N : Rat) * 2 ^ 84) < (1 - eta) * ((((2 * k + 1) * (2 * k + 1) * (2 * k + 1) : Nat) : Rat) * 2 ^ 84) :=
      Std.lt_of_le_of_lt hlo (Std.lt_of_le_of_lt c1 c2)
    have := Rat.lt_of_mul_lt_mul_left this (Rat.le_of_lt heta)
    have := Rat.lt_of_mul_lt_mul_right this (Rat.le_of_lt p84)
    exact Rat.natCast_lt_natCast.mp this
  -- `(2k-1)^3 < N`
  have dn : (2 * k - 1) * (2 * k - 1) * (2 * k - 1) < N := by
    generalize hj : 2 * k - 1 = j at k1 ⊢
    have hj2 : j ≤ 2 ^ 25 := by lia
    have hA : ((2 ^ 28 * (j) : Nat) : Rat) + 262144 ≤ (W : Rat) := by
      have : ((2 ^ 28 * (j) + 2 ^ 18 : Nat) : Rat) ≤ ((W : Nat) : Rat) := Rat.natCast_le_natCast.mpr k1
      push_cast at this ⊢; grind
    have c1 := cube_mono_rat hA (Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel))
    have c2 := cubic_dn ((2 ^ 28 * (j) : Nat) : Rat) Rat.natCast_nonneg
      (by have : 2 ^ 28 * (j) ≤ 2 ^ 53 := by lia
          exact_mod_cast this)
    have e : ((2 ^ 28 * (j) : Nat) : Rat) * ((2 ^ 28 * (j) : Nat) : Rat) *
        ((2 ^ 28 * (j) : Nat) : Rat) = (((j) * (j) * (j) : Nat) : Rat) * 2 ^ 84 := by
      push_cast; grind
    rw [e] at c2
    have : (1 + eta) * ((((j) * (j) * (j) : Nat) : Rat) * 2 ^ 84) < (1 + eta) * ((N : Rat) * 2 ^ 84) :=
      Std.lt_of_lt_of_le c2 (Rat.le_trans c1 hhi)
    have := Rat.lt_of_mul_lt_mul_left this (Rat.le_of_lt heta')
    have := Rat.lt_of_mul_lt_mul_right this (Rat.le_of_lt p84)
    exact Rat.natCast_lt_natCast.mp this
  obtain ⟨s1, s2⟩ := icbrt_spec N
  have a1 : 2 * k - 1 < icbrt N + 1 := lt_of_cube_lt_cube (Nat.lt_trans dn s2)
  have a2 : icbrt N < 2 * k + 1 := lt_of_cube_lt_cube (Nat.lt_of_le_of_lt s1 up)
  lia


/-- The low case: the double `W / 2^29` is just below `2^24`. -/
theorem core_low (W N : Nat) (hW2 : W < 2 ^ 53) (hN1 : 2 ^ 72 ≤ N)
    (hlo : (1 - eta) * ((N : Rat) * 2 ^ 87) ≤ (W : Rat) * W * W) :
    rne W (2 ^ 29) = 2 ^ 24 ∧ (icbrt N + 1) / 2 = 2 ^ 23 := by
  have heta : 0 < 1 - eta := by rw [eta_eq]; decide +kernel
  have hN : (2 : Rat) ^ 72 ≤ (N : Rat) := by exact_mod_cast hN1
  have hlo' : (1 - eta) * (2 ^ 72 * 2 ^ 87) ≤ (W : Rat) * W * W :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hN (by decide +kernel))
      (Rat.le_of_lt heta)) hlo
  have hW : 2 ^ 53 - 2 ^ 28 < W := by
    false_or_by_contra
    rename_i h
    have h' : (W : Rat) ≤ ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) := by exact_mod_cast (Nat.le_of_not_lt h)
    have c := cube_mono_rat h' Rat.natCast_nonneg
    have : ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) * ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) * ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) <
        (1 - eta) * (2 ^ 72 * 2 ^ 87) := by rw [eta_eq]; decide +kernel
    exact absurd (Rat.le_trans hlo' c) (Rat.not_le.mpr this)
  refine ⟨?_, ?_⟩
  · unfold rne LitConv.divRound
    simp only
    split <;> (try split) <;> (try split) <;> lia
  · have hup : N < (2 ^ 24 + 1) * (2 ^ 24 + 1) * (2 ^ 24 + 1) := by
      false_or_by_contra
      rename_i h
      have h' : (((2 ^ 24 + 1) * (2 ^ 24 + 1) * (2 ^ 24 + 1) : Nat) : Rat) ≤ (N : Rat) := by
        exact_mod_cast (Nat.le_of_not_lt h)
      have c1 : (1 - eta) * ((((2 ^ 24 + 1) * (2 ^ 24 + 1) * (2 ^ 24 + 1) : Nat) : Rat) * 2 ^ 87) ≤ (W : Rat) * W * W :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h' (by decide +kernel))
          (Rat.le_of_lt heta)) hlo
      have c2 : (W : Rat) * W * W < ((2 ^ 53 : Nat) : Rat) * ((2 ^ 53 : Nat) : Rat) * ((2 ^ 53 : Nat) : Rat) := by
        have := cube_lt_cube hW2
        have : ((W * W * W : Nat) : Rat) < ((2 ^ 53 * 2 ^ 53 * 2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr this
        rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul] at this
        exact this
      have : ((2 ^ 53 : Nat) : Rat) * ((2 ^ 53 : Nat) : Rat) * ((2 ^ 53 : Nat) : Rat) ≤
          (1 - eta) * ((((2 ^ 24 + 1) * (2 ^ 24 + 1) * (2 ^ 24 + 1) : Nat) : Rat) * 2 ^ 87) := by
        rw [eta_eq]; decide +kernel
      exact absurd (Std.lt_of_lt_of_le c2 (Rat.le_trans this c1)) (Rat.lt_irrefl)
    rw [icbrt_unique (r := 2 ^ 24) (by lia) hup]; norm_num


theorem close_sign {d r q : Rat} (h : Close d r q) (hd : d < 1) (hq : q ≠ 0) :
    (r < 0 ↔ q < 0) := by
  unfold Close at h
  rw [abs_le_iff] at h
  rcases (Rat.le_total : (0:Rat) ≤ q ∨ q ≤ 0) with hq' | hq'
  · rw [Rat.abs_of_nonneg hq'] at h
    have : 0 < q := by grind
    have := Rat.mul_lt_mul_of_pos_right hd this
    constructor <;> intro <;> grind
  · rw [Rat.abs_of_nonpos hq'] at h
    have : q < 0 := by grind
    have := Rat.mul_lt_mul_of_pos_right hd (show 0 < -q by grind)
    constructor <;> intro <;> grind


theorem decode_normal (Y : BitVec 64) (yv : Rat) (hy : F64.toRat? Y = some yv)
    (hl : (2 : Rat) ^ (-1022 : Int) < yv.abs) :
    1 ≤ Bits.bexp (f := Format.binary64) Y ∧ Bits.bexp (f := Format.binary64) Y ≤ 2046 ∧
      yv = Value.signRat (Bits.sign (f := Format.binary64) Y) *
        ((2 ^ 52 + Bits.frac (f := Format.binary64) Y : Nat) : Rat) *
        (2 : Rat) ^ ((Bits.bexp (f := Format.binary64) Y : Int) - 1075) := by
  obtain ⟨hfin, hrat⟩ := toRat_some hy
  have hne : Bits.bexp (f := Format.binary64) Y ≠ 2047 := by
    have := (Bits.isFinite_iff (f := Format.binary64) Y).mp hfin
    exact this
  have hlt := Bits.bexp_lt (f := Format.binary64) Y
  have hm := Bits.frac_lt (f := Format.binary64) Y
  have hd : decode (f := Format.binary64) Y = .finite (Bits.sign (f := Format.binary64) Y)
      (Bits.bexp (f := Format.binary64) Y) (Bits.frac (f := Format.binary64) Y) := by
    unfold decode
    have : ¬ Bits.bexp (f := Format.binary64) Y = Format.binary64.maxBExp := hne
    simp only [this, ↓reduceIte]
  rw [hd] at hrat
  generalize Bits.sign (f := Format.binary64) Y = s at *
  generalize Bits.bexp (f := Format.binary64) Y = be at *
  generalize Bits.frac (f := Format.binary64) Y = m at *
  have hm' : m < 2 ^ 52 := hm
  have hbe : be < 2048 := hlt
  simp only [Value.rat, Value.toRat?, Value.sig, Value.qexp, Option.getD_some] at hrat
  have habs : ∀ X : Rat, (Value.signRat s * X).abs = X.abs := by
    intro X; cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    rw [show (-1 : Rat) * X = -X by grind, Rat.abs_neg]
  by_cases h0 : be = 0
  · exfalso
    subst h0
    simp only [↓reduceIte] at hrat
    rw [← hrat, Rat.mul_assoc, habs, abs_mul, Rat.abs_of_nonneg Rat.natCast_nonneg,
      Rat.abs_of_nonneg (Rat.le_of_lt (X86Float.two_zpow_pos _))] at hl
    have e : ((max 0 1 : Nat) : Int) - (Format.binary64.bias : Int) - (Format.binary64.fracBits : Int) =
        -1022 + -((52 : Nat) : Int) := rfl
    rw [e, X86Float.two_zpow_add] at hl
    have hm2 : (m : Rat) < (2 : Rat) ^ ((52 : Nat) : Int) := by
      rw [X86Float.two_zpow_natCast]; exact Rat.natCast_lt_natCast.mpr hm'
    have h1 := Rat.mul_lt_mul_of_pos_right hm2 (X86Float.two_zpow_pos (-((52 : Nat) : Int)))
    rw [← X86Float.two_zpow_add, Int.add_right_neg, show (2 : Rat) ^ (0 : Int) = 1 from rfl] at h1
    have h2 := Rat.mul_lt_mul_of_pos_left h1 (X86Float.two_zpow_pos (-1022))
    rw [Rat.mul_one] at h2
    have : (m : Rat) * ((2 : Rat) ^ (-1022 : Int) * 2 ^ (-((52 : Nat) : Int))) =
        (2 : Rat) ^ (-1022 : Int) * ((m : Rat) * 2 ^ (-((52 : Nat) : Int))) := by grind
    grind
  · refine ⟨by lia, by lia, ?_⟩
    simp only [h0, ↓reduceIte] at hrat
    rw [← hrat]
    congr 2
    rw [show max be 1 = be by lia]
    show (be : Int) - ((1023 : Nat) : Int) - ((52 : Nat) : Int) = _
    lia


theorem signRat_abs (s : Bool) (X : Rat) : (Value.signRat s * X).abs = X.abs := by
  cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
  rw [show (-1 : Rat) * X = -X by grind, Rat.abs_neg]

theorem signRat_neg (s : Bool) {X : Rat} (hX : 0 < X) : (Value.signRat s * X < 0 ↔ s = true) := by
  cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul] <;> grind

theorem zp (k : Nat) : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ (k : Int) := (X86Float.two_zpow_natCast k).symm

theorem xval_eq (a : Nat) : CbrtSeed.xval a =
    (((a % 2 ^ 23 + 2 ^ 23) * 2 ^ (49 + (a / 2 ^ 23 + 23) % 3) : Nat) : Rat) *
      (2 : Rat) ^ ((3 * ((a / 2 ^ 23 + 23) / 3) : Nat) - 222 : Int) := by
  unfold CbrtSeed.xval
  rw [CbrtSeed.p2_eq, Rat.natCast_mul, zp, Rat.mul_assoc, ← X86Float.two_zpow_add,
    show 2 ^ 23 + a % 2 ^ 23 = a % 2 ^ 23 + 2 ^ 23 by lia]
  congr 2
  lia


theorem cube3 (X : Rat) (s : Bool) :
    Value.signRat s * X * (Value.signRat s * X) * (Value.signRat s * X) = Value.signRat s * (X * X * X) := by
  cases s <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem zpow_cube (k : Int) : (2 : Rat) ^ k * (2 : Rat) ^ k * (2 : Rat) ^ k = (2 : Rat) ^ (3 * k) := by
  rw [← X86Float.two_zpow_add, ← X86Float.two_zpow_add]; congr 1; lia

theorem final_bits (B : Nat) (ha1 : 2 ^ 23 ≤ B % 2 ^ 31) (ha2 : B % 2 ^ 31 < 0x7f800000)
    (Y : BitVec 64) (yv : Rat) (hy : F64.toRat? Y = some yv)
    (hc : Close eta (yv * yv * yv) (Value.signRat (decide (2 ^ 31 ≤ B)) * CbrtSeed.xval (B % 2 ^ 31)))
    (hchk : 2 ^ 19 ≤ (Y.toNat % 2 ^ 32 + 268697600) % 2 ^ 32 % 2 ^ 29) (hB : B < 2 ^ 32) :
    (F64.toF32 Y).toNat =
      mainBits (B / 2 ^ 31 * 2 ^ 31) (B % 2 ^ 31 % 2 ^ 23 + 2 ^ 23) (B % 2 ^ 31 / 2 ^ 23 + 23) := by
  unfold mainBits
  have heta1 : eta < 1 := by rw [eta_eq]; decide +kernel
  have hx0 : 0 < CbrtSeed.xval (B % 2 ^ 31) := CbrtSeed.xval_pos _
  have hxs0 : Value.signRat (decide (2 ^ 31 ≤ B)) * CbrtSeed.xval (B % 2 ^ 31) ≠ 0 := by
    intro h; have := signRat_abs (decide (2 ^ 31 ≤ B)) (CbrtSeed.xval (B % 2 ^ 31))
    rw [h, Rat.abs_of_nonneg (Rat.le_of_lt hx0)] at this; grind
  have hsg := close_sign hc heta1 hxs0
  have hlow := hc.lower
  have hupp := hc.upper
  rw [signRat_abs, Rat.abs_of_nonneg (Rat.le_of_lt hx0)] at hlow hupp
  rw [xval_eq] at hlow hupp
  rw [signRat_neg _ hx0] at hsg
  generalize hA : B % 2 ^ 31 = a at *
  generalize hN : (a % 2 ^ 23 + 2 ^ 23) * 2 ^ (49 + (a / 2 ^ 23 + 23) % 3) = N at *
  generalize hq : (a / 2 ^ 23 + 23) / 3 = q at *
  have hN1 : 2 ^ 72 ≤ N := by
    subst hN; have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 49 ≤ 49 + (a / 2 ^ 23 + 23) % 3 by lia)
    have : 2 ^ 23 * 2 ^ 49 ≤ (a % 2 ^ 23 + 2 ^ 23) * 2 ^ (49 + (a / 2 ^ 23 + 23) % 3) :=
      Nat.mul_le_mul (by lia) this
    lia
  have hN2 : N ≤ 2 ^ 75 - 2 ^ 51 := by
    subst hN
    have hk : 2 ^ (49 + (a / 2 ^ 23 + 23) % 3) ≤ 2 ^ 51 :=
      Nat.pow_le_pow_right (by decide) (by lia)
    have := Nat.mul_le_mul (show a % 2 ^ 23 + 2 ^ 23 ≤ 2 ^ 24 - 1 by lia) hk
    exact Nat.le_trans this (by decide +kernel)
  have hq1 : 8 ≤ q := by lia
  have hq2 : q ≤ 92 := by lia
  -- `y` is normal
  have hyl : (2 : Rat) ^ (-1022 : Int) < yv.abs := by
    false_or_by_contra
    rename_i h
    have h' := Rat.not_lt.mp h
    have c := cube_mono_rat h' Rat.abs_nonneg
    rw [zpow_cube, ← abs_mul, ← abs_mul] at c
    have l1 : (2 : Rat) ^ (3 * (-1022) : Int) < (2 : Rat) ^ (-127 : Int) := X86Float.two_zpow_lt_two_zpow (by lia)
    have l2 : (2 : Rat) ^ (-127 : Int) ≤ (1 - eta) * ((N : Rat) * (2 : Rat) ^ ((3 * q : Nat) - 222 : Int)) := by
      have : (2 : Rat) ^ (-127 : Int) = (1 / 2) * ((2 : Rat) ^ ((72 : Nat) : Int) * (2 : Rat) ^ ((3 * 8 : Nat) - 222 : Int)) := by
        rw [← X86Float.two_zpow_add]; decide +kernel
      rw [this]
      refine mul_le_mul' (by rw [eta_eq]; decide +kernel) (mul_le_mul' ?_ ?_ (Rat.le_of_lt (X86Float.two_zpow_pos _))
        (Rat.le_of_lt (X86Float.two_zpow_pos _))) (by decide +kernel) (Rat.mul_nonneg (Rat.le_of_lt (X86Float.two_zpow_pos _))
        (Rat.le_of_lt (X86Float.two_zpow_pos _)))
      · rw [← zp]; exact_mod_cast hN1
      · exact X86Float.two_zpow_le_two_zpow (by lia)
    have := Std.lt_of_lt_of_le (Std.lt_of_le_of_lt c l1) (Rat.le_trans l2 hlow)
    exact Rat.lt_irrefl this
  obtain ⟨hE1, hE2, hyv⟩ := decode_normal Y yv hy hyl
  have hY := Bits.toNat_eq_fields (f := Format.binary64) Y
  have hM := Bits.frac_lt (f := Format.binary64) Y
  have hFn := toF32_normal Y
  generalize Bits.sign (f := Format.binary64) Y = sy at *
  generalize Bits.bexp (f := Format.binary64) Y = Ey at *
  generalize Bits.frac (f := Format.binary64) Y = M at *
  have hM' : M < 2 ^ 52 := hM
  subst hyv
  have hW0 : (0 : Rat) < ((2 ^ 52 + M : Nat) : Rat) * (2 : Rat) ^ ((Ey : Int) - 1075) :=
    Rat.mul_pos (by exact_mod_cast (show 0 < 2 ^ 52 + M by lia)) (X86Float.two_zpow_pos _)
  rw [Rat.mul_assoc (Value.signRat sy), cube3] at hsg hlow hupp
  rw [signRat_neg _ (by have := Rat.mul_pos (Rat.mul_pos hW0 hW0) hW0; exact this)] at hsg
  rw [signRat_abs, Rat.abs_of_nonneg (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hW0 hW0) hW0))] at hlow hupp
  have hsy : sy = decide (2 ^ 31 ≤ B) := by
    revert hsg; cases sy <;> cases decide (2 ^ 31 ≤ B) <;> simp
  -- scale out `2^(3q - 222)`
  have e1 : ((2 ^ 52 + M : Nat) : Rat) * (2 : Rat) ^ ((Ey : Int) - 1075) *
      (((2 ^ 52 + M : Nat) : Rat) * (2 : Rat) ^ ((Ey : Int) - 1075)) *
      (((2 ^ 52 + M : Nat) : Rat) * (2 : Rat) ^ ((Ey : Int) - 1075)) =
      ((2 ^ 52 + M : Nat) : Rat) * ((2 ^ 52 + M : Nat) : Rat) * ((2 ^ 52 + M : Nat) : Rat) *
        (2 : Rat) ^ (3 * ((Ey : Int) - 1001 - q)) * (2 : Rat) ^ ((3 * q : Nat) - 222 : Int) := by
    rw [Rat.mul_assoc _ ((2 : Rat) ^ (3 * ((Ey : Int) - 1001 - q))), ← X86Float.two_zpow_add,
      show 3 * ((Ey : Int) - 1001 - q) + (((3 * q : Nat) : Int) - 222) = 3 * ((Ey : Int) - 1075) by lia,
      ← zpow_cube]
    grind
  rw [e1] at hlow hupp
  have hp := X86Float.two_zpow_pos (((3 * q : Nat) : Int) - 222)
  rw [← Rat.mul_assoc] at hlow hupp
  have hlo := Rat.le_of_mul_le_mul_right hlow hp
  have hhi := Rat.le_of_mul_le_mul_right hupp hp
  generalize hd : (Ey : Int) - 1001 - q = d at hlo hhi
  generalize hW : 2 ^ 52 + M = W at hlo hhi hFn
  have hW1 : 2 ^ 52 ≤ W := by lia
  have hW2 : W < 2 ^ 53 := by lia
  have hs : B / 2 ^ 31 * 2 ^ 31 = if sy = true then 2 ^ 31 else 0 := by
    rw [hsy]; by_cases h : 2 ^ 31 ≤ B <;>
      simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> lia
  have hchk' : 2 ^ 19 ≤ (W + 268697600) % 2 ^ 29 := by
    have hY' : Y.toNat = (if sy then 2 ^ 63 else 0) + Ey * 2 ^ 52 + M := hY
    rw [hY'] at hchk
    cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hchk <;> lia
  have hNr1 : (2 : Rat) ^ (72 : Int) ≤ (N : Rat) := by
    rw [show (72 : Int) = ((72 : Nat) : Int) from rfl, ← zp]; exact_mod_cast hN1
  have hNr2 : (N : Rat) ≤ ((2 ^ 75 - 2 ^ 51 : Nat) : Rat) := by exact_mod_cast hN2
  have hWr1 : (2 : Rat) ^ (156 : Int) ≤ (W : Rat) * W * W := by
    have : ((2 ^ 52 : Nat) : Rat) ≤ (W : Rat) := by exact_mod_cast hW1
    have := cube_mono_rat this Rat.natCast_nonneg
    rwa [zp, zpow_cube] at this
  have hWr2 : (W : Rat) * W * W < (2 : Rat) ^ (159 : Int) := by
    have := cube_lt_cube hW2
    have : ((W * W * W : Nat) : Rat) < ((2 ^ 53 * 2 ^ 53 * 2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr this
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, zp, zpow_cube] at this
    exact this
  have hW3 : (0 : Rat) ≤ (W : Rat) * W * W := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg
  rcases (by lia : -27 ≤ d ∨ d = -28 ∨ d = -29 ∨ d ≤ -30) with h | h | h | h
  · exfalso
    have l1 := mul_le_mul' hWr1 (X86Float.two_zpow_le_two_zpow (show (-81 : Int) ≤ 3 * d by lia))
      (Rat.le_of_lt (X86Float.two_zpow_pos _)) (Rat.le_of_lt (X86Float.two_zpow_pos _))
    rw [← X86Float.two_zpow_add] at l1
    have l2 := Rat.mul_le_mul_of_nonneg_left hNr2 (show 0 ≤ 1 + eta by rw [eta_eq]; decide +kernel)
    have l3 : (1 + eta) * ((2 ^ 75 - 2 ^ 51 : Nat) : Rat) < (2 : Rat) ^ (156 + -81 : Int) := by
      rw [eta_eq]; decide +kernel
    exact Rat.lt_irrefl (Std.lt_of_le_of_lt (Rat.le_trans l1 hhi) (Std.lt_of_le_of_lt l2 l3))
  · subst h
    have e84 : (2 : Rat) ^ (3 * (-28) : Int) * 2 ^ 84 = 1 := by
      rw [show (2 : Rat) ^ 84 = (2 : Rat) ^ ((84 : Nat) : Int) by rw [X86Float.two_zpow_natCast]; push_cast; rfl,
        ← X86Float.two_zpow_add]; rfl
    have hlo' : (1 - eta) * ((N : Rat) * 2 ^ 84) ≤ (W : Rat) * W * W := by
      have := Rat.mul_le_mul_of_nonneg_right hlo (show (0 : Rat) ≤ 2 ^ 84 by decide +kernel)
      rw [Rat.mul_assoc (_ * _), e84, Rat.mul_one] at this; grind
    have hhi' : (W : Rat) * W * W ≤ (1 + eta) * ((N : Rat) * 2 ^ 84) := by
      have := Rat.mul_le_mul_of_nonneg_right hhi (show (0 : Rat) ≤ 2 ^ 84 by decide +kernel)
      rw [Rat.mul_assoc (_ * _), e84, Rat.mul_one] at this; grind
    have hr := core_round W N hW1 hW2 hlo' hhi' hchk'
    rw [hFn (by lia) (by lia), hr, hs]
    lia
  · subst h
    have e87 : (2 : Rat) ^ (3 * (-29) : Int) * 2 ^ 87 = 1 := by
      rw [show (2 : Rat) ^ 87 = (2 : Rat) ^ ((87 : Nat) : Int) by rw [X86Float.two_zpow_natCast]; push_cast; rfl,
        ← X86Float.two_zpow_add]; rfl
    have hlo' : (1 - eta) * ((N : Rat) * 2 ^ 87) ≤ (W : Rat) * W * W := by
      have := Rat.mul_le_mul_of_nonneg_right hlo (show (0 : Rat) ≤ 2 ^ 87 by decide +kernel)
      rw [Rat.mul_assoc (_ * _), e87, Rat.mul_one] at this; grind
    obtain ⟨hr1, hr2⟩ := core_low W N hW2 hN1 hlo'
    rw [hFn (by lia) (by lia), hr1, hr2, hs]
    lia
  · exfalso
    have l1 : (W : Rat) * W * W * (2 : Rat) ^ (3 * d) ≤ (W : Rat) * W * W * (2 : Rat) ^ (-90 : Int) :=
      Rat.mul_le_mul_of_nonneg_left (X86Float.two_zpow_le_two_zpow (by lia)) hW3
    have l2 := Rat.mul_lt_mul_of_pos_right hWr2 (X86Float.two_zpow_pos (-90))
    rw [← X86Float.two_zpow_add] at l2
    have l3 := Rat.mul_le_mul_of_nonneg_left hNr1 (show 0 ≤ 1 - eta by rw [eta_eq]; decide +kernel)
    have l4 : (2 : Rat) ^ (159 + -90 : Int) < (1 - eta) * (2 : Rat) ^ (72 : Int) := by
      rw [eta_eq]; decide +kernel
    exact Rat.lt_irrefl (Std.lt_of_lt_of_le (Std.lt_of_le_of_lt hlo (Std.lt_of_le_of_lt l1 l2))
      (Rat.le_of_lt (Std.lt_of_lt_of_le l4 l3)))

end CbrtFinal

end


section
open X86Float CbrtFP CbrtPoly CbrtChain CbrtF32 CbrtImpl CbrtFinal CbrtSeed

namespace CbrtModel

/-- The value of a normal encoding, read off its fields. -/
theorem toRat_fields {f : Format} (b : Bits f) (h1 : 1 ≤ b.bexp) (h2 : b.bexp ≠ f.maxBExp) :
    Bits.toRat? b = some (Value.signRat b.sign * ((2 ^ f.fracBits + b.frac : Nat) : Rat) *
      (2 : Rat) ^ ((b.bexp : Int) - f.bias - f.fracBits)) := by
  unfold Bits.toRat? decode
  simp only [h2, ↓reduceIte, Value.toRat?, Value.sig, Value.qexp, show b.bexp ≠ 0 by lia]
  congr 3
  rw [show max b.bexp 1 = b.bexp by lia]

theorem toRat64 (n : Nat) (hn : n < 2 ^ 63) (h1 : 1 ≤ n / 2 ^ 52) (h2 : n / 2 ^ 52 ≤ 2046) :
    F64.toRat? (BitVec.ofNat 64 n) = some (pval n) ∧
    F64.toRat? (BitVec.ofNat 64 (2 ^ 63 + n)) = some (-pval n) := by
  have hb1 : Bits.bexp (f := Format.binary64) (BitVec.ofNat 64 n) = n / 2 ^ 52 := by
    show (BitVec.ofNat 64 n).toNat / 2 ^ 52 % 2 ^ 11 = _
    rw [BitVec.toNat_ofNat]; lia
  have hb2 : Bits.bexp (f := Format.binary64) (BitVec.ofNat 64 (2 ^ 63 + n)) = n / 2 ^ 52 := by
    show (BitVec.ofNat 64 (2 ^ 63 + n)).toNat / 2 ^ 52 % 2 ^ 11 = _
    rw [BitVec.toNat_ofNat]; lia
  have hf1 : Bits.frac (f := Format.binary64) (BitVec.ofNat 64 n) = n % 2 ^ 52 := by
    show (BitVec.ofNat 64 n).toNat % 2 ^ 52 = _
    rw [BitVec.toNat_ofNat]; lia
  have hf2 : Bits.frac (f := Format.binary64) (BitVec.ofNat 64 (2 ^ 63 + n)) = n % 2 ^ 52 := by
    show (BitVec.ofNat 64 (2 ^ 63 + n)).toNat % 2 ^ 52 = _
    rw [BitVec.toNat_ofNat]; lia
  have hs1 : Bits.sign (f := Format.binary64) (BitVec.ofNat 64 n) = false := by
    show ((BitVec.ofNat 64 n).toNat / 2 ^ 63 % 2 == 1) = false
    rw [BitVec.toNat_ofNat]
    rw [show n % 2 ^ 64 / 2 ^ 63 % 2 = 0 by lia]; rfl
  have hs2 : Bits.sign (f := Format.binary64) (BitVec.ofNat 64 (2 ^ 63 + n)) = true := by
    show ((BitVec.ofNat 64 (2 ^ 63 + n)).toNat / 2 ^ 63 % 2 == 1) = true
    rw [BitVec.toNat_ofNat]
    rw [show (2 ^ 63 + n) % 2 ^ 64 / 2 ^ 63 % 2 = 1 by lia]; rfl
  have e : ∀ k : Nat, ((k : Int) - (Format.binary64.bias : Int) - (Format.binary64.fracBits : Int)) =
      (k : Int) - 1075 := fun k => by show (k : Int) - ((1023 : Nat) : Int) - ((52 : Nat) : Int) = _; lia
  constructor
  · unfold F64.toRat?
    erw [toRat_fields (f := Format.binary64) _ (by rw [hb1]; lia) (by rw [hb1]; show _ ≠ 2047; lia)]
    rw [hb1, hf1, hs1, e]
    unfold pval; rw [CbrtSeed.p2_eq]
    simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]; rfl
  · unfold F64.toRat?
    erw [toRat_fields (f := Format.binary64) _ (by rw [hb2]; lia) (by rw [hb2]; show _ ≠ 2047; lia)]
    rw [hb2, hf2, hs2, e]
    unfold pval; rw [CbrtSeed.p2_eq]
    simp only [Value.signRat, ↓reduceIte]
    rw [show (2 : Nat) ^ Format.binary64.fracBits = 2 ^ 52 from rfl]
    congr 1; grind


theorem toRat32 (B : Nat) (hB : B < 2 ^ 32) (h1 : 2 ^ 23 ≤ B % 2 ^ 31) (h2 : B % 2 ^ 31 < 0x7f800000) :
    F32.toRat? (BitVec.ofNat 32 B) = some (Value.signRat (decide (2 ^ 31 ≤ B)) * xval (B % 2 ^ 31)) := by
  have hb : Bits.bexp (f := Format.binary32) (BitVec.ofNat 32 B) = B % 2 ^ 31 / 2 ^ 23 := by
    show (BitVec.ofNat 32 B).toNat / 2 ^ 23 % 2 ^ 8 = _
    rw [BitVec.toNat_ofNat]; lia
  have hf : Bits.frac (f := Format.binary32) (BitVec.ofNat 32 B) = B % 2 ^ 31 % 2 ^ 23 := by
    show (BitVec.ofNat 32 B).toNat % 2 ^ 23 = _
    rw [BitVec.toNat_ofNat]; lia
  have hs : Bits.sign (f := Format.binary32) (BitVec.ofNat 32 B) = decide (2 ^ 31 ≤ B) := by
    show ((BitVec.ofNat 32 B).toNat / 2 ^ 31 % 2 == 1) = _
    rw [BitVec.toNat_ofNat]
    by_cases h : 2 ^ 31 ≤ B
    · rw [show B % 2 ^ 32 / 2 ^ 31 % 2 = 1 by lia]; simp only [h, decide_true]; rfl
    · rw [show B % 2 ^ 32 / 2 ^ 31 % 2 = 0 by lia]; simp only [h, decide_false]; rfl
  unfold F32.toRat?
  erw [toRat_fields (f := Format.binary32) _ (by rw [hb]; lia) (by rw [hb]; show _ ≠ 255; lia)]
  rw [hb, hf, hs]
  unfold xval; rw [CbrtSeed.p2_eq]
  rw [Rat.mul_assoc]
  congr 3
  congr 1
  show ((B % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - ((127 : Nat) : Int) - ((23 : Nat) : Int) = _
  lia

theorem cvt_close {x : BitVec 32} {xv : Rat} (hx : F32.toRat? x = some xv)
    (h1 : (2 : Rat) ^ (-1000 : Int) ≤ xv.abs) (h2 : xv.abs ≤ (2 : Rat) ^ (1000 : Int)) :
    ∃ r, F64.toRat? (F32.toF64 x) = some r ∧ Close u r xv := by
  unfold F32.toRat? Bits.toRat? at hx
  unfold F32.toF64 F32.toF64With Spec.convert
  revert hx
  cases hd : decode (f := Format.binary32) x with
  | nan _ _ => simp [Value.toRat?]
  | inf _ => simp [Value.toRat?]
  | finite s be m =>
    intro hx
    simp only
    have hr : (Value.finite s be m : Value Format.binary32).rat = xv := by
      unfold Value.rat; rw [hx]; rfl
    rw [hr]
    obtain ⟨r, e, b⟩ := finite_toRat xv _ h1 h2
    exact ⟨r, e, close_round b⟩

theorem pval_rng (n : Nat) : (2 : Rat) ^ ((n / 2 ^ 52 : Nat) - 1023 : Int) ≤ pval n ∧
    pval n ≤ (2 : Rat) ^ ((n / 2 ^ 52 : Nat) - 1022 : Int) := by
  unfold pval; rw [CbrtSeed.p2_eq]
  constructor
  · rw [show ((n / 2 ^ 52 : Nat) - 1023 : Int) = ((52 : Nat) : Int) + ((n / 2 ^ 52 : Nat) - 1075) by lia,
      X86Float.two_zpow_add, X86Float.two_zpow_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia)) (Rat.le_of_lt (X86Float.two_zpow_pos _))
  · rw [show ((n / 2 ^ 52 : Nat) - 1022 : Int) = ((53 : Nat) : Int) + ((n / 2 ^ 52 : Nat) - 1075) by lia,
      X86Float.two_zpow_add, X86Float.two_zpow_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia)) (Rat.le_of_lt (X86Float.two_zpow_pos _))

theorem xval_rng (a : Nat) : (2 : Rat) ^ ((a / 2 ^ 23 : Nat) - 127 : Int) ≤ xval a ∧
    xval a ≤ (2 : Rat) ^ ((a / 2 ^ 23 : Nat) - 126 : Int) := by
  unfold xval; rw [CbrtSeed.p2_eq]
  constructor
  · rw [show ((a / 2 ^ 23 : Nat) - 127 : Int) = ((23 : Nat) : Int) + ((a / 2 ^ 23 : Nat) - 150) by lia,
      X86Float.two_zpow_add, X86Float.two_zpow_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia)) (Rat.le_of_lt (X86Float.two_zpow_pos _))
  · rw [show ((a / 2 ^ 23 : Nat) - 126 : Int) = ((24 : Nat) : Int) + ((a / 2 ^ 23 : Nat) - 150) by lia,
      X86Float.two_zpow_add, X86Float.two_zpow_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia)) (Rat.le_of_lt (X86Float.two_zpow_pos _))


/-- The seed, as computed by the integer instructions. -/
def Vb (B : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((if 2 ^ 31 ≤ B then 0xc7e1c4aa2b000000 else 0x428c6f552b000000) - B * 178956970)

theorem Vb_val (B : Nat) (hB : B < 2 ^ 32) (h1 : 2 ^ 23 ≤ B % 2 ^ 31) (h2 : B % 2 ^ 31 < 0x7f800000) :
    F64.toRat? (Vb B) = some (Value.signRat (decide (2 ^ 31 ≤ B)) * pval (VB (B % 2 ^ 31))) ∧
    979 ≤ VB (B % 2 ^ 31) / 2 ^ 52 ∧ VB (B % 2 ^ 31) / 2 ^ 52 ≤ 1064 := by
  have r1 : 979 ≤ VB (B % 2 ^ 31) / 2 ^ 52 := by unfold VB KP; lia
  have r2 : VB (B % 2 ^ 31) / 2 ^ 52 ≤ 1064 := by unfold VB KP; lia
  have r3 : VB (B % 2 ^ 31) < 2 ^ 63 := by unfold VB KP; lia
  refine ⟨?_, r1, r2⟩
  unfold Vb
  by_cases h : 2 ^ 31 ≤ B
  · simp only [h, ↓reduceIte, decide_true]
    rw [show 0xc7e1c4aa2b000000 - B * 178956970 = 2 ^ 63 + VB (B % 2 ^ 31) by unfold VB KP; lia,
      (toRat64 _ r3 (by lia) (by lia)).2]
    simp only [Value.signRat, ↓reduceIte]; congr 1; grind
  · simp only [h, ↓reduceIte, decide_false]
    rw [show 0x428c6f552b000000 - B * 178956970 = VB (B % 2 ^ 31) by unfold VB KP; lia,
      (toRat64 _ r3 (by lia) (by lia)).1]
    simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]

theorem fast_correct (B : Nat) (hB : B < 2 ^ 32) (h1 : 2 ^ 23 ≤ B % 2 ^ 31) (h2 : B % 2 ^ 31 < 0x7f800000)
    (hchk : 2 ^ 19 ≤ ((fastY (F32.toF64 (BitVec.ofNat 32 B)) (Vb B)).toNat % 2 ^ 32 + 268697600) % 2 ^ 32 % 2 ^ 29) :
    (F64.toF32 (fastY (F32.toF64 (BitVec.ofNat 32 B)) (Vb B))).toNat =
      mainBits (B / 2 ^ 31 * 2 ^ 31) (B % 2 ^ 31 % 2 ^ 23 + 2 ^ 23) (B % 2 ^ 31 / 2 ^ 23 + 23) := by
  have hx := toRat32 B hB h1 h2
  obtain ⟨xl, xh⟩ := xval_rng (B % 2 ^ 31)
  have hxr : Rng (-130) 130 (Value.signRat (decide (2 ^ 31 ≤ B)) * xval (B % 2 ^ 31)) := by
    unfold Rng; rw [signRat_abs, Rat.abs_of_nonneg (Rat.le_of_lt (xval_pos _))]
    exact ⟨Rat.le_trans (X86Float.two_zpow_le_two_zpow (by lia)) xl,
      Rat.le_trans xh (X86Float.two_zpow_le_two_zpow (by lia))⟩
  obtain ⟨Xr, hX, hXc⟩ := cvt_close hx (rng_lim hxr (by lia) (by lia)).1 (rng_lim hxr (by lia) (by lia)).2
  obtain ⟨hV, v1, v2⟩ := Vb_val B hB h1 h2
  obtain ⟨pl, ph⟩ := pval_rng (VB (B % 2 ^ 31))
  have hvr : Rng (-50) 50 (Value.signRat (decide (2 ^ 31 ≤ B)) * pval (VB (B % 2 ^ 31))) := by
    unfold Rng; rw [signRat_abs, Rat.abs_of_nonneg (Rat.le_of_lt (pval_pos _))]
    exact ⟨Rat.le_trans (X86Float.two_zpow_le_two_zpow (by lia)) pl,
      Rat.le_trans ph (X86Float.two_zpow_le_two_zpow (by lia))⟩
  obtain ⟨sl, sh⟩ := seed_range (B % 2 ^ 31) h1 h2
  have hsd : Value.signRat (decide (2 ^ 31 ≤ B)) * xval (B % 2 ^ 31) *
      (Value.signRat (decide (2 ^ 31 ≤ B)) * pval (VB (B % 2 ^ 31)) *
        (Value.signRat (decide (2 ^ 31 ≤ B)) * pval (VB (B % 2 ^ 31))) *
        (Value.signRat (decide (2 ^ 31 ≤ B)) * pval (VB (B % 2 ^ 31)))) =
      xval (B % 2 ^ 31) * pval (VB (B % 2 ^ 31)) ^ 3 := by
    cases decide (2 ^ 31 ≤ B) <;> simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte] <;> grind
  obtain ⟨y, hy, hc⟩ := chain _ _ _ _ _ hX hXc hV hvr hxr (by rw [hsd]; exact sl) (by rw [hsd]; exact sh)
  exact final_bits B h1 h2 _ y hy hc hchk hB

end CbrtModel

end

open CbrtImpl

def cbrt_prototype : Float32 → Float32 := fun x =>
  Float32.ofBits (UInt32.ofNat (cbrtBits x.toBits.toNat))

namespace CbrtImpl

theorem correct (x : Float32) : cbrt_prototype x = ieeeCbrt x := by
  have hx : Float32.ofBits (UInt32.ofNat x.toBits.toNat) = x := by
    rw [UInt32.ofNat_toNat, AsmExtern.F32.ofBits_toBits]
  have hnan := nan_bits x
  have hB := x.toBits.toNat_lt
  have hv : finiteValue x.expField x.fracField = encodingValue (x.toBits.toNat % 2 ^ 31) := by
    unfold encodingValue Float32.expField Float32.fracField; congr 1 <;> lia
  have hE : x.expField = x.toBits.toNat / 2 ^ 23 % 2 ^ 8 := rfl
  simp only [ieeeCbrt, Float32.toRat?, hv, Float32.signField, cbrt_prototype]
  generalize x.toBits.toNat = B at hx hnan hB hE ⊢
  by_cases he : x.expField = 255
  · simp only [he, ↓reduceIte]
    rw [cbrtBits_special B (by lia), hx]
  · simp only [he, ↓reduceIte]
    by_cases ha0 : B % 2 ^ 31 = 0
    · have : encodingValue (B % 2 ^ 31) = 0 := by rw [ha0]; decide
      simp only [this, Rat.neg_zero, ite_self, ↓reduceIte]
      rw [cbrtBits_special B (Or.inl ha0), hx]
    · have hw := encodingValue_pos _ ha0
      have ha2 : B % 2 ^ 31 < 0x7f800000 := by lia
      by_cases hs : 2 ^ 31 ≤ B
      · have hne : ¬ -encodingValue (B % 2 ^ 31) = 0 := by grind
        simp only [hs, decide_true, ↓reduceIte, hne]
        unfold roundNearestEvenCut
        have h0 : -encodingValue (B % 2 ^ 31) < 0 ^ 3 := by grind
        simp only [h0, ↓reduceIte]
        rw [cbrtBits_neg B hs hB ha0 ha2, pos_case _ ha0 ha2 _ _
          (fun q => by constructor <;> intro h <;> grind) (fun q => by constructor <;> intro h <;> grind)]
      · have hne : ¬ encodingValue (B % 2 ^ 31) = 0 := by grind
        simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, hne]
        unfold roundNearestEvenCut
        have h0 : ¬ encodingValue (B % 2 ^ 31) < 0 ^ 3 := by grind
        simp only [h0, ↓reduceIte]
        rw [cbrtBits_pos B (by lia), pos_case _ ha0 ha2 _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)]
end CbrtImpl
end CbrtM

end

section
-- Bridge

open AsmExtern X86Float

namespace CbrtLab

/-! ## The model against the analysis -/

theorem icbrtGo_eq (n f lo hi : Nat) : icbrtGo n f lo hi = CbrtM.CbrtImpl.icbrtGo n f lo hi := by
  induction f generalizing lo hi with
  | zero => rfl
  | succ f ih => simp only [icbrtGo, CbrtM.CbrtImpl.icbrtGo, ih]

theorem exact_eq (b : Nat) : exact b = CbrtM.CbrtImpl.cbrtBits b := by
  simp only [exact, CbrtM.CbrtImpl.cbrtBits, mainBits, CbrtM.CbrtImpl.mainBits, icbrt,
    CbrtM.CbrtImpl.icbrt, icbrtGo_eq, normSub, CbrtM.CbrtImpl.normSub]

theorem seed_eq_Vb (b : BitVec 32) : seed b = CbrtM.CbrtModel.Vb b.toNat := by
  have hb := b.isLt
  rw [seed_eq, CbrtM.CbrtModel.Vb]
  cases hm : b.msb
  · have h : ¬ 2 ^ 31 ≤ b.toNat := by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at hm; exact hm
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_right h,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by lia) (by lia)]
  · have h : 2 ^ 31 ≤ b.toNat := by
      rw [BitVec.msb_eq_decide, decide_eq_true_iff] at hm; exact hm
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left h,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by lia) (by lia)]

theorem fastY_eq (b : BitVec 32) :
    fastY b = CbrtM.CbrtChain.fastY (F32.toF64 (BitVec.ofNat 32 b.toNat)) (CbrtM.CbrtModel.Vb b.toNat) := by
  have hs := seed_eq_Vb b
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, fastY, hs]
  rfl

theorem fast_eq {b r : BitVec 32} (h : fast b = some r) :
    r = BitVec.ofNat 32 (exact b.toNat) := by
  unfold fast at h
  split at h
  · rename_i hc
    cases h
    rw [Bool.and_eq_true, inRange_eq, roundsSafely_iff, decide_eq_true_eq] at hc
    have hb := b.isLt
    have h1 : 2 ^ 23 ≤ b.toNat % 2 ^ 31 := by lia
    have h2 : b.toNat % 2 ^ 31 < 0x7f800000 := by lia
    have e := CbrtM.CbrtModel.fast_correct b.toNat hb h1 h2 (by rw [← fastY_eq]; lia)
    rw [← fastY_eq] at e
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat]
    have hr : CbrtM.CbrtImpl.cbrtBits b.toNat < 2 ^ 32 := by
      rcases CbrtM.CbrtImpl.cbrtBits_range b.toNat hb with h | h <;> lia
    rw [exact_eq, Nat.mod_eq_of_lt hr, CbrtM.CbrtImpl.cbrtBits]
    simp only []
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  · cases h

theorem cbrtBits_eq (b : BitVec 32) : cbrtBits b = BitVec.ofNat 32 (exact b.toNat) := by
  unfold cbrtBits
  cases h : fast b with
  | none => rfl
  | some r => exact fast_eq h

theorem canon_cbrtBits (b : BitVec 32) : F32.canon (cbrtBits b) = cbrtBits b := by
  rw [cbrtBits_eq, exact_eq]; exact CbrtM.CbrtImpl.canon_cbrtBits _ b.isLt

theorem cbrtBits_canon (b : BitVec 32) : cbrtBits (F32.canon b) = cbrtBits b := by
  rw [cbrtBits_eq, cbrtBits_eq, exact_eq, exact_eq, CbrtM.CbrtImpl.cbrtBits_canon]

end CbrtLab

theorem cbrt_prototype_eq (x : Float32) : cbrt_prototype x = ChallengeReal.ieeeCbrt x := by
  rw [← Challenge.ieeeCbrt_eq, ← CbrtM.CbrtImpl.correct, cbrt_prototype, CbrtLab.cbrtBits_eq,
    CbrtLab.exact_eq]
  rfl

end

section
-- Spec

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

set_option linter.concreteInstances false

namespace CbrtLab

theorem cbrt_spec' : AsmExtern.ImplementsFloat cbrt_prog "cbrt" cbrt_prototype := by
  refine ImplementsFloat.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  have hm : (Consts cbrt_prog ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R)))
      t.dmem := by
    rw [Std.ExtHashMap.sep_comm_l (Reserve _ _) (Consts _),
      Std.ExtHashMap.sep_comm_l (RetCell _ _) (Consts _)] at hmem
    exact hmem
  refine (body_spec _).apply hm ?_
  rintro k hk s' ⟨⟨hrsp, hsaved, hdf', hdm⟩, hout⟩
  have hmem' : (RetCell ra s'.regs.rsp.toBitVec ⋆ (Reserve 0 s'.regs.rsp.toBitVec ⋆
      (Consts cbrt_prog ⋆ R))) s'.dmem := by rw [hrsp, hdm]; exact hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  all_goals
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf'.trans hdf, hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · rw [← hrsp]; exact Owned.intro hmem' (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, HoldsIn,
        HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map]
      intro x hx
      subst hx
      change arg s' = _
      rw [hout, cbrt_prototype, F32.toBits_ofBits, F32.toBits_ofBits]
      change cbrtBits (arg t) = F32.canon (cbrtBits (F32.canon (arg t)))
      rw [cbrtBits_canon, canon_cbrtBits]

end CbrtLab

end

theorem cbrt_spec : AsmExtern.ImplementsFloat cbrt_prog "cbrt" cbrt_prototype := CbrtLab.cbrt_spec'
@[asm_extern cbrt_spec] def cbrt := cbrt_prototype

/-- `cbrt` is the cube root, correctly rounded to nearest `Float32` with ties to even:
* `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign, and `NaN ↦ NaN`;
* every other `x`, including negative and subnormal ones, maps to the real `y` with
  `y ^ 3 = x.toReal`, rounded to nearest, ties to even. -/
theorem cbrt_correct : ∀ x : Float32, cbrt x =
    if x.IsFinite ∧ x.toReal ≠ 0 then
      Real.toNearestFloat32
        (if 0 ≤ x.toReal then x.toReal ^ (3⁻¹ : ℝ) else -((-x.toReal) ^ (3⁻¹ : ℝ)))
    else x :=
  -- `ChallengeReal.ieeeCbrt x` unfolds to the right-hand side.
  cbrt_prototype_eq

/-- No call, and at most 1 KiB of data. -/
theorem cbrt_small : (∀ i ∈ cbrt_prog.instructions, ¬ i.isCall) ∧
    (AsmExtern.dataBytes cbrt_prog).length ≤ 1024 := by
  decide +kernel
