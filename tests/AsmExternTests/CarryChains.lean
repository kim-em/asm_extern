/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Double-word products and two carry chains, with `asm_exec`

Blocks of the capability rows (`tests/AsmExternTests/Caps.lean`) as the loops of `mul_1` and
`addmul_1` use them, proved with `asm_exec` and the lemmas of `AsmExtern.Exec` on carries and
products: the product of `mulx` (and of `mul`) as a pair of words, two carry chains through `CF`
(`adcx`) and `OF` (`adox`) that do not interfere, the folding of both flags into the carry limb,
and one limb of `addmul_1`. -/

open Kraken.X64 AsmExtern

public section

namespace AsmExternTests.CarryChains

/-! ## The product as two words -/

/-- `rcx:rax := rdi * rsi`, with `mulx`. -/
def mul128 : Program := ⸨prog|
f:
  movq %rsi, %rdx
  mulxq %rdi, %rax, %rcx
  ret⸩

theorem mul128_admits : Profile.admitsRows mul128 "f" [.bmi2] = true := by decide +kernel

/-- The high word times `2 ^ 64` plus the low word is the product, and `mulx` keeps the flags. -/
theorem mul128_blk [Kraken.WellFormedLayout mul128] :
    Block mul128 "f" [.ret] (fun _ => True)
      (fun _ s s' => s'.regs.rcx.toNat * 2 ^ 64 + s'.regs.rax.toNat =
        s.regs.rdi.toNat * s.regs.rsi.toNat ∧ s'.status = s.status) := by
  asm_exec
  subst ht₃
  exact Exec.mulx_split ht₂

/-- `rdx:rax := rdi * rsi`, with `mul`, in the baseline. -/
def mul64 : Program := ⸨prog|
f:
  movq %rdi, %rax
  mulq %rsi
  ret⸩

theorem mul64_admits : Profile.admits mul64 "f" [] = true := by decide +kernel

theorem mul64_blk [Kraken.WellFormedLayout mul64] :
    Block mul64 "f" [.ret] (fun _ => True)
      (fun _ s s' => s'.regs.rdx.toNat * 2 ^ 64 + s'.regs.rax.toNat =
        s.regs.rdi.toNat * s.regs.rsi.toNat) := by
  asm_exec
  subst ht₃ ht₁
  exact Exec.mul_split _ _

/-! ## Two carry chains

Two two-word additions, interleaved: `rdi:r8 += rsi:r9` through `CF`, and `rdx:r10 += rcx:r11`
through `OF`. Each sum is stated with its own flag alone. -/

def chains : Program := ⸨prog|
f:
  adcxq %rsi, %rdi
  adoxq %rcx, %rdx
  adcxq %r9, %r8
  adoxq %r11, %r10
  ret⸩

theorem chains_admits : Profile.admitsRows chains "f" [.adx] = true := by decide +kernel

theorem chains_blk [Kraken.WellFormedLayout chains] :
    Block chains "f" [.ret] (fun _ => True)
      (fun _ s s' =>
        s'.regs.rdi.toNat + 2 ^ 64 * s'.regs.r8.toNat + 2 ^ 128 * s'.status.cf.toNat =
          (s.regs.rdi.toNat + 2 ^ 64 * s.regs.r8.toNat) +
            (s.regs.rsi.toNat + 2 ^ 64 * s.regs.r9.toNat) + s.status.cf.toNat ∧
        s'.regs.rdx.toNat + 2 ^ 64 * s'.regs.r10.toNat + 2 ^ 128 * s'.status.of.toNat =
          (s.regs.rdx.toNat + 2 ^ 64 * s.regs.r10.toNat) +
            (s.regs.rcx.toNat + 2 ^ 64 * s.regs.r11.toNat) + s.status.of.toNat) := by
  asm_exec
  case refine_1 =>
    have h₁ := Exec.adc_carry hrdi₁
    have h₂ := Exec.adc_carry hr8₁
    simp only [UInt64.toNat_ofBitVec, UInt64.toNat_toBitVec] at *
    rw [← hcf] at h₁
    lia
  case refine_2 =>
    have h₁ := Exec.adc_carry hrdx₁
    have h₂ := Exec.adc_carry hr10₁
    simp only [UInt64.toNat_ofBitVec, UInt64.toNat_toBitVec] at *
    rw [← hof] at h₁
    lia

/-- The end of `addmul_1`: both flags folded into the carry limb `r9`, which, when the sum fits
in a word, leaves both flags clear. `asm_exec` closes it (`asm_clean` rewrites the two carries
with `Exec.adc_carry_eq`). -/
def fold : Program := ⸨prog|
f:
  movl $0, %eax
  adcxq %rax, %r9
  adoxq %rax, %r9
  ret⸩

theorem fold_admits : Profile.admitsRows fold "f" [.adx] = true := by decide +kernel

theorem fold_blk [Kraken.WellFormedLayout fold] :
    Block fold "f" [.ret]
      (fun s => s.regs.r9.toNat + s.status.cf.toNat + s.status.of.toNat < 2 ^ 64)
      (fun _ s s' => s'.regs.r9.toNat = s.regs.r9.toNat + s.status.cf.toNat + s.status.of.toNat ∧
        s'.status.cf = false ∧ s'.status.of = false) := by
  asm_exec

/-- The precondition of `fold`, from the invariant of an `addmul_1` loop at its exit after `i`
limbs: `r'` and `r` are the first `i` limbs of the result and of `r`, `x` those of `x`, and `C` is
the carry `r9 + CF + OF`. -/
example (i R R' X C : Nat) (v : UInt64) (hR : R < 2 ^ (64 * i)) (hX : X < 2 ^ (64 * i))
    (h : R' + 2 ^ (64 * i) * C = R + v.toNat * X) : C < 2 ^ 64 :=
  Exec.carry_lt_of_eq hR hX v.toNat_lt h

/-! ## One limb of `addmul_1` -/

/-- `rax := lo + r9 + CF + rdi + OF`, where `r8:rax = rsi * rdx`, with the carry out in
`r8 + CF + OF`. -/
def limb : Program := ⸨prog|
f:
  mulxq %rsi, %rax, %r8
  adcxq %r9, %rax
  adoxq %rdi, %rax
  ret⸩

theorem limb_admits : Profile.admitsRows limb "f" [.bmi2, .adx] = true := by decide +kernel

theorem limb_blk [Kraken.WellFormedLayout limb] :
    Block limb "f" [.ret] (fun _ => True)
      (fun _ s s' => s'.regs.rax.toNat + 2 ^ 64 * (s'.regs.r8.toNat + s'.status.cf.toNat +
        s'.status.of.toNat) = s.regs.rsi.toNat * s.regs.rdx.toNat + s.regs.rdi.toNat +
        (s.regs.r9.toNat + s.status.cf.toNat + s.status.of.toNat)) := by
  asm_exec
  have := Exec.addmul_limb hv hrax₁ hrax₂
  simp only [UInt64.toNat_ofBitVec, UInt64.toNat_toBitVec] at *
  lia

/-! ## One limb of `submul_1` -/

/-- `rdi := ~(~rdi + (lo + r9 + CF) + OF)`, the limb of `rdi - (lo + r9 + CF + OF)`, where
`r8:rax = rsi * rdx`, with the borrow out in `r8 + CF + OF`. -/
def sublimb : Program := ⸨prog|
f:
  mulxq %rsi, %rax, %r8
  adcxq %r9, %rax
  notq %rdi
  adoxq %rax, %rdi
  notq %rdi
  ret⸩

theorem sublimb_admits : Profile.admitsRows sublimb "f" [.bmi2, .adx] = true := by decide +kernel

theorem sublimb_blk [Kraken.WellFormedLayout sublimb] :
    Block sublimb "f" [.ret] (fun _ => True)
      (fun _ s s' => s'.regs.rdi.toNat + (s.regs.rsi.toNat * s.regs.rdx.toNat +
        (s.regs.r9.toNat + s.status.cf.toNat + s.status.of.toNat)) = s.regs.rdi.toNat +
        2 ^ 64 * (s'.regs.r8.toNat + s'.status.cf.toNat + s'.status.of.toNat)) := by
  asm_exec
  subst hrdi₁
  have := Exec.submul_limb hv hrax₁ hrdi₂
  simp only [UInt64.toNat_ofBitVec, UInt64.toNat_toBitVec] at *
  lia

/-! The lemmas and the blocks use only the standard axioms. -/

/-- info: 'AsmExtern.Exec.adc_carry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.adc_carry_eq

/-- info: 'AsmExtern.Exec.adc_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.adc_carry

/-- info: 'AsmExtern.Exec.mulx_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.mulx_split

/-- info: 'AsmExtern.Exec.mul_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.mul_split

/-- info: 'AsmExtern.Exec.mulx_hi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.mulx_hi_le

/-- info: 'AsmExtern.Exec.addmul_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.addmul_limb

/-- info: 'AsmExtern.Exec.submul_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.submul_limb

/-- info: 'AsmExtern.Exec.carry_lt_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exec.carry_lt_of_eq

/-- info: 'AsmExternTests.CarryChains.mul128_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul128_blk

/-- info: 'AsmExternTests.CarryChains.mul64_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul64_blk

/-- info: 'AsmExternTests.CarryChains.chains_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chains_blk

/-- info: 'AsmExternTests.CarryChains.fold_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fold_blk

/-- info: 'AsmExternTests.CarryChains.limb_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limb_blk

/-- info: 'AsmExternTests.CarryChains.sublimb_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sublimb_blk

end AsmExternTests.CarryChains
