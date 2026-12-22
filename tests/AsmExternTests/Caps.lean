/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # The capability rows

`mulx` (BMI2) and `adcx` and `adox` (ADX) are admitted at 64 bits, with a register or a memory
source, only with a capability set that includes their feature (`Profile.capOp`). `@[asm_extern]`
checks every routine with the empty set, so it refuses them (`tests/AsmExternTests/Subset.lean`).
`allForms` has every admitted form; the rejections below give the emitter's reasons. -/

open Kraken.X64 AsmExtern Profile

public section

namespace AsmExternTests.Caps

/-- Every form of the capability rows: register sources, an indexed load, a constant and a stack
load. -/
def allForms : Program := ⸨prog|
f:
  mulxq %rsi, %rax, %r8
  mulxq 24(%rsi,%r10), %rax, %r8
  mulxq .LT(%rip), %rcx, %r9
  mulxq -8(%rsp), %rcx, %r9
  adcxq %r9, %rax
  adcxq 24(%rsi,%r10,8), %rax
  adcxq .LT(%rip), %rax
  adoxq %rsp, %r11
  adoxq 24(%rdi,%r10), %rax
  adoxq 8(%rsp), %rax
  ret
.LT:⸩ ++ [.byteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩]

theorem allForms_admits : admits allForms "f" [.bmi2, .adx] 8 1 = true := by decide +kernel

/-- The order of the set does not matter. -/
theorem allForms_admits' : admits allForms "f" [.adx, .bmi2] 8 1 = true := by decide +kernel

/-- Without a capability, or with only one of the two, the program is outside the profile. -/
theorem allForms_needs_both :
    [[], [.bmi2], [.adx]].all (fun c => !admits allForms "f" c 8 1) = true := by decide +kernel

/-- `mulx` needs BMI2 only, and `adcx` and `adox` ADX only. -/
def mulxOnly : Program := ⸨prog| f: movq %rdi, %rdx; mulxq %rsi, %rax, %rcx; ret⸩
def adxOnly : Program := ⸨prog| f: adcxq %rsi, %rax; adoxq %rdi, %rax; ret⸩

theorem mulxOnly_admits : admits mulxOnly "f" [.bmi2] = true := by decide +kernel
theorem adxOnly_admits : admits adxOnly "f" [.adx] = true := by decide +kernel
theorem mulxOnly_needs_bmi2 : admits mulxOnly "f" [.adx] = false := by decide +kernel
theorem adxOnly_needs_adx : admits adxOnly "f" [.bmi2] = false := by decide +kernel

/-- The rows in an in-place routine: the indexed loads of `addmul_1`'s loop, with its store. -/
def inPlace : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  xorl %r10d, %r10d
  mulxq 24(%rsi,%r10), %rax, %r8
  adcxq %r9, %rax
  adoxq 24(%rdi,%r10), %rax
  movq %rax, 24(%rdi,%r10)
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem inPlace_admits :
    admitsInPlace inPlace "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = true := by
  decide +kernel

theorem inPlace_needs_caps :
    admitsInPlace inPlace "f" "asm_extern__fallback_f" .rdi [] = false := by decide +kernel

/-! ## Rejections, with every capability -/

/-- The 32-bit forms. -/
def mulx32 : Program := ⸨prog| f: mulxl %esi, %eax, %ecx; ret⸩
def adcx32 : Program := ⸨prog| f: adcxl %esi, %eax; ret⸩
def adox32 : Program := ⸨prog| f: adoxl (%rdi), %eax; ret⸩

/-- `mulx` with the same register for both halves. -/
def mulxSame : Program := ⸨prog| f: mulxq %rsi, %rax, %rax; ret⸩

/-- A write to `rsp`. -/
def mulxRsp : Program := ⸨prog| f: mulxq %rsi, %rsp, %rax; ret⸩
def adcxRsp : Program := ⸨prog| f: adcxq %rsi, %rsp; ret⸩

/-- A load below the reservation, and an 8-byte load of a 4-byte constant. -/
def belowRes : Program := ⸨prog| f: adoxq -16(%rsp), %rax; ret⸩
def pastConst : Program :=
  ⸨prog| f: mulxq .LT(%rip), %rax, %rcx; ret; .LT:⸩ ++ [.byteArray ⟨#[1, 2, 3, 4]⟩]

theorem rejected :
    [mulx32, adcx32, adox32, mulxSame, mulxRsp, adcxRsp, belowRes, pastConst].all
      (fun p => !admits p "f" [.bmi2, .adx] 8 1) = true := by decide +kernel

/-- The emitter's reasons. -/
def reason (p : Program) (caps : Caps) (stack args : Nat) : String :=
  match Emit.admitProgram p "f" caps stack args with
  | .error m => m
  | .ok _ => "admitted"

/-- info: "admitted" -/
#guard_msgs in
#eval reason allForms [.bmi2, .adx] 8 1

/-- info: "directive 1: `mulx` needs BMI2, which is not in the routine's capability set (`@[asm_extern]` admits no capability yet: nothing keeps the routine off CPUs without it)" -/
#guard_msgs in
#eval reason allForms [.adx] 8 1

/-- info: "directive 5: `adcx` needs ADX, which is not in the routine's capability set (`@[asm_extern]` admits no capability yet: nothing keeps the routine off CPUs without it)" -/
#guard_msgs in
#eval reason allForms [.bmi2] 8 1

/-- info: "directive 1: `mulx` is admitted at 64 bits only" -/
#guard_msgs in
#eval reason mulx32 [.bmi2, .adx] 0 0

/-- info: "directive 1: `adcx` is admitted at 64 bits only" -/
#guard_msgs in
#eval reason adcx32 [.bmi2, .adx] 0 0

/-- info: "directive 1: `adox` is admitted at 64 bits only" -/
#guard_msgs in
#eval reason adox32 [.bmi2, .adx] 0 0

/-- info: "directive 1: `mulx` with the same register for both halves is not admitted" -/
#guard_msgs in
#eval reason mulxSame [.bmi2, .adx] 0 0

/-- info: "directive 1: `rsp` may not be written" -/
#guard_msgs in
#eval reason mulxRsp [.bmi2, .adx] 0 0

/-- info: "directive 1: `rsp` may not be written" -/
#guard_msgs in
#eval reason adcxRsp [.bmi2, .adx] 0 0

/-- info: "directive 1: the 8-byte stack load at -16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset -16, outside the reservation [-8, 0) and the stack arguments [8, 16)" -/
#guard_msgs in
#eval reason belowRes [.bmi2, .adx] 8 1

/-- info: "directive 1: the 8-byte load at label `.LT` does not lie inside the constants" -/
#guard_msgs in
#eval reason pastConst [.bmi2, .adx] 0 0

-- `Emit.admitInstr` agrees with `Profile.instr` on every instruction of the fixtures, for each
-- capability set.
#guard [allForms, mulxOnly, adxOnly, mulx32, adcx32, adox32, mulxSame, mulxRsp, adcxRsp, belowRes,
    pastConst].all fun p => ([[], [.bmi2], [.adx], [.bmi2, .adx]] : List Caps).all fun c =>
  p.all fun
    | .instr i => (Emit.admitInstr (tail p) c 8 1 {} i).isOk == Profile.instr (tail p) c 8 1 false {} i
    | _ => true

/-! ## The emitter's text -/

/--
info: .Lasm_extern_f_0:
	mulxq	%rsi, %rax, %r8
	mulxq	24(%rsi,%r10,1), %rax, %r8
	mulxq	.Lasm_extern_f_1(%rip), %rcx, %r9
	mulxq	-8(%rsp), %rcx, %r9
	adcxq	%r9, %rax
	adcxq	24(%rsi,%r10,8), %rax
	adcxq	.Lasm_extern_f_1(%rip), %rax
	adoxq	%rsp, %r11
	adoxq	24(%rdi,%r10,1), %rax
	adoxq	8(%rsp), %rax
	ret
.Lasm_extern_f_1:
	.byte	1,2,3,4,5,6,7,8
-/
#guard_msgs in
#eval IO.print <| match Emit.emit "asm_extern_f" "f" "M" allForms "f" [.bmi2, .adx] 8 1 with
  | .ok s => "\n".intercalate (((s.splitOn "\n").drop 7).take 14) ++ "\n"
  | .error e => e

/-! ## The access rule

The first-return theorem holds for every capability set: here for a routine with a `mulx` row,
proved with `asm_exec` and admitted with `[.bmi2]`. -/

def mulLo.prototype (a b : UInt64) : UInt64 := a * b

/-- `rax` := the low half of `rdi * rsi`. -/
def mulLo : Program := ⸨prog| f: movq %rsi, %rdx; mulxq %rdi, %rax, %rcx; ret⸩

theorem mulLo.spec : Implements mulLo "f" mulLo.prototype := by
  asm_exec
  apply BitVec.eq_of_toNat_eq
  simp [mulLo.prototype]

theorem mulLo_admits : admits mulLo "f" [.bmi2] = true := by decide +kernel

example [L : Kraken.WellFormedLayout mulLo] (hal : ConstsAligned mulLo) (R : Mem 64 → Prop)
    (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr mulLo ra) (t : MachineData)
    (ht : SysV.Call 0 (Consts mulLo ⋆ (StackArgs [] t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre (UInt64 → UInt64 → UInt64) (entryArgs t)))) ra t) :=
  firstReturn mulLo_admits mulLo.spec hal R ra hra [] rfl t ht

/-- info: 'AsmExtern.Profile.stepOKA_capOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepOKA_capOp

end AsmExternTests.Caps
