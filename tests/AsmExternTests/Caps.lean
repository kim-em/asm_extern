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
checks a routine that is not in place with the empty set, so it refuses them there
(`tests/AsmExternTests/Subset.lean`). An in-place routine with a nonempty set needs the gate
(`Profile.gateOk`, `tests/AsmExternTests/Mul1.lean`).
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

theorem allForms_rows : admitsRows allForms "f" [.bmi2, .adx] 8 1 = true := by decide +kernel

/-- The order of the set does not matter. -/
theorem allForms_rows' : admitsRows allForms "f" [.adx, .bmi2] 8 1 = true := by decide +kernel

/-- Without a capability, or with only one of the two, the rows are outside the profile. -/
theorem allForms_needs_both :
    [[], [.bmi2], [.adx]].all (fun c => !admitsRows allForms "f" c 8 1) = true := by decide +kernel

/-- The routine is not in place and has no gate, so the profile does not admit it with any
capability set (mutant: `admits` without `capsSited`). -/
theorem allForms_needs_gate :
    [false, true].all (fun s => !admits allForms "f" [.bmi2, .adx] 8 1 s) = true := by
  decide +kernel

/-- `mulx` needs BMI2 only, and `adcx` and `adox` ADX only. -/
def mulxOnly : Program := ⸨prog| f: movq %rdi, %rdx; mulxq %rsi, %rax, %rcx; ret⸩
def adxOnly : Program := ⸨prog| f: adcxq %rsi, %rax; adoxq %rdi, %rax; ret⸩

theorem mulxOnly_rows : admitsRows mulxOnly "f" [.bmi2] = true := by decide +kernel
theorem adxOnly_rows : admitsRows adxOnly "f" [.adx] = true := by decide +kernel
theorem mulxOnly_needs_bmi2 : admitsRows mulxOnly "f" [.adx] = false := by decide +kernel
theorem adxOnly_needs_adx : admitsRows adxOnly "f" [.bmi2] = false := by decide +kernel

/-- The reviewer's example: `movq %rsi,%rdx; mulxq %rdi,%rax,%rcx; ret`, not in place, is outside
the profile with `[.bmi2]` (`capsSited`). -/
theorem mulxOnly_needs_gate : admits mulxOnly "f" [.bmi2] = false := by decide +kernel

/-- The rows in an in-place routine: the indexed loads of `addmul_1`'s loop, with its store, after
the gate on the flag for BMI2 and ADX (`Profile.gateOk`). -/
def inPlace : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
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

/-! ## The gate

Each program is `inPlace` with the gate changed, and most name the mutant of the check that they
kill. -/

/-- No gate: the routine would run the BMI2 and ADX rows on any CPU (mutant: `gateOk` accepts any
rest). -/
def noGate : Program := ⸨prog|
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

theorem noGate_rejected :
    admitsInPlace noGate "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- The flag for BMI2 alone, before ADX rows. `gateOk` and `gateOp` both compare the flag with
`gateFlag caps`, so each rejects it. -/
def wrongFlag : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2(%rip)
  je .Lfb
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

theorem wrongFlag_rejected :
    admitsInPlace wrongFlag "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- `jne` in place of `je`: the routine would run where the flag is 0 (mutant: `gateOk` accepts
any condition code). -/
def jneGate : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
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

theorem jneGate_rejected :
    admitsInPlace jneGate "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- The gate after the first instruction of the body (mutant: `gateOk` looks for the gate
anywhere). -/
def lateGate : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  xorl %r10d, %r10d
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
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

theorem lateGate_rejected :
    admitsInPlace lateGate "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- A label at the gate, which a jump from the body could reach, skipping the guard (mutant:
`gateOk` skips labels). -/
def labelledGate : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
.Lg:
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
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

theorem labelledGate_rejected :
    admitsInPlace labelledGate "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- The `je` to a label in the body, not to the stub (mutant: `gateOk` does not check `stubAt`). -/
def gateToBody : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Ldone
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

theorem gateToBody_rejected :
    admitsInPlace gateToBody "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- A second read of the flag in the body (mutant: `gateOk` does not check that only the gate names
the flag). -/
def flagTwice : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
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

theorem flagTwice_rejected :
    admitsInPlace flagTwice "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-- The capability set out of order has no flag (`gateFlag` is the empty label), so no gate
admits it. -/
theorem unordered_rejected :
    admitsInPlace inPlace "f" "asm_extern__fallback_f" .rdi [.adx, .bmi2] = false := by
  decide +kernel

/-- The program defines the flag (mutant: `admits` lets a program define a gate flag). -/
def definesFlag : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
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
  ret
asm_extern__cpu_bmi2_adx:⸩ ++ [.byteArray ⟨#[1]⟩]

theorem definesFlag_rejected :
    admitsInPlace definesFlag "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = false := by
  decide +kernel

/-! ## The gate read elsewhere

`admits` takes a gate read only with `stores`, which only an in-place routine uses, and only as
instruction 2, after the form of the guard and before `je` (`Profile.gateSited`). -/

/-- A routine that is not in place reads a flag (mutant: `admits` takes the gate row anywhere). -/
def gateNotInPlace : Program := ⸨prog|
f:
  cmpb $0, asm_extern__cpu_bmi2(%rip)
  movq %rdi, %rdx
  mulxq %rsi, %rax, %rcx
  ret⸩

theorem gateNotInPlace_rejected :
    [false, true].all (fun s => !admits gateNotInPlace "f" [.bmi2] 0 0 s) = true := by
  decide +kernel

/-- `inPlace` without its store, so that only the gate needs `stores` (mutant: `gateSited`
ignores `stores`). -/
def gateNoStore : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
  xorl %r10d, %r10d
  mulxq 24(%rsi,%r10), %rax, %r8
  adcxq %r9, %rax
  adoxq 24(%rdi,%r10), %rax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem gateNoStore_needs_stores :
    admitsFallback gateNoStore "f" "asm_extern__fallback_f" [.bmi2, .adx] = false ∧
      admitsFallback gateNoStore "f" "asm_extern__fallback_f" [.bmi2, .adx] 0 0 true = true ∧
      admitsInPlace gateNoStore "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] = true := by
  decide +kernel

/-- The gate at instruction 2, but instruction 0 is not of the guard's form (mutant: `gateSited`
does not check the guard). -/
def gateNoGuard : Program := ⸨prog|
f:
  cmpl $0, (%rdi)
  jne .Lfb
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfb
  xorl %r10d, %r10d
  mulxq 24(%rsi,%r10), %rax, %r8
  adcxq %r9, %rax
  adoxq 24(%rdi,%r10), %rax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem gateNoGuard_rejected :
    admitsFallback gateNoGuard "f" "asm_extern__fallback_f" [.bmi2, .adx] 0 0 true = false := by
  decide +kernel

/-- The gate read as instruction 0, in place of the guard (mutant: `gateSited` does not look at
instruction 0). -/
def gateFirst : Program := ⸨prog|
f:
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  jne .Lfb
  cmpl $1, (%rdi)
  je .Lfb
  xorl %r10d, %r10d
  mulxq 24(%rsi,%r10), %rax, %r8
  adcxq %r9, %rax
  adoxq 24(%rdi,%r10), %rax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem gateFirst_rejected :
    admitsFallback gateFirst "f" "asm_extern__fallback_f" [.bmi2, .adx] 0 0 true = false := by
  decide +kernel

/-- The emitter's reasons for these: `admitProgram` for the routine that is not in place,
`admitFallback` for the others, and for `wrongFlag`, whose gate row does not read the flag of the
capability set (`admitInPlace` reports the gate first). -/
def reason' (p : Program) (stores : Bool) : String :=
  match Emit.admitProgram p "f" [.bmi2] 0 0 stores with
  | .ok () => "admitted"
  | .error m => m

def sitedReason (p : Program) (stores : Bool) : String :=
  match Emit.admitFallback p "f" "asm_extern__fallback_f" [.bmi2, .adx] 0 0 stores with
  | .ok () => "admitted"
  | .error m => m

/--
info: ["directive 1: a gate read `cmpb $0, flag(%rip)` is allowed only as instruction 2 of an in-place routine, after the guard `cmpl $1, (%reg)` and `jne`, and before `je`",
  "directive 1: a gate read `cmpb $0, flag(%rip)` is allowed only as instruction 2 of an in-place routine, after the guard `cmpl $1, (%reg)` and `jne`, and before `je`",
  "with the jump to `asm_extern__fallback_f` retargeted to the entry label: directive 3: a gate read `cmpb $0, flag(%rip)` is allowed only as instruction 2 of an in-place routine, after the guard `cmpl $1, (%reg)` and `jne`, and before `je`",
  "admitted",
  "with the jump to `asm_extern__fallback_f` retargeted to the entry label: directive 3: a gate read `cmpb $0, flag(%rip)` is allowed only as instruction 2 of an in-place routine, after the guard `cmpl $1, (%reg)` and `jne`, and before `je`",
  "with the jump to `asm_extern__fallback_f` retargeted to the entry label: directive 1: a gate read `cmpb $0, flag(%rip)` is allowed only as instruction 2 of an in-place routine, after the guard `cmpl $1, (%reg)` and `jne`, and before `je`",
  "with the jump to `asm_extern__fallback_f` retargeted to the entry label: directive 3: `asm_extern__cpu_bmi2` is a gate flag; the gate reads `asm_extern__cpu_bmi2_adx`, the flag of the capability set in use, with `cmpb $0`"]
-/
#guard_msgs in
#eval [false, true].map (fun s => reason' gateNotInPlace s) ++
  [(gateNoStore, false), (gateNoStore, true), (gateNoGuard, true), (gateFirst, true),
    (wrongFlag, true)].map
    fun (p, s) => sitedReason p s

/-- A gate flag as the fallback symbol (mutant: `admitsFallback` takes a gate flag for `fb`). -/
def fallbackFlag : Program := ⸨prog|
f:
  jmp asm_extern__cpu_adx
  ret⸩

theorem fallbackFlag_rejected :
    admitsFallback fallbackFlag "f" "asm_extern__cpu_adx" [] = false ∧
      admitsFallback fallbackFlag "f" "asm_extern__fallback_f" [] = false := by
  decide +kernel

/-- The same program with a fallback symbol that is not a flag is admitted. -/
def fallbackPlain : Program := ⸨prog|
f:
  jmp asm_extern__fallback_f
  ret⸩

theorem fallbackPlain_admits : admitsFallback fallbackPlain "f" "asm_extern__fallback_f" [] = true := by
  decide +kernel

/-- info: "the fallback symbol `asm_extern__cpu_adx` is a gate flag" -/
#guard_msgs in
#eval match Emit.admitFallback fallbackFlag "f" "asm_extern__cpu_adx" [] with
  | .ok () => "admitted"
  | .error m => m

/-- The emitter's reason for each gate rejection. -/
def gateReason (p : Program) : String :=
  match Emit.admitInPlace p "f" "asm_extern__fallback_f" .rdi [.bmi2, .adx] with
  | .ok () => "admitted"
  | .error m => m

/--
info: ["admitted", "instruction 2 must be the gate `cmpb $0, asm_extern__cpu_bmi2_adx(%rip)` for the capabilities it uses",
  "instruction 2 must be the gate `cmpb $0, asm_extern__cpu_bmi2_adx(%rip)` for the capabilities it uses",
  "instruction 3 must be `je` to a label whose only instruction is `jmp asm_extern__fallback_f`",
  "instruction 2 must be the gate `cmpb $0, asm_extern__cpu_bmi2_adx(%rip)` for the capabilities it uses",
  "instructions 2 and 3 must be the gate `cmpb $0, asm_extern__cpu_bmi2_adx(%rip)` for the capabilities it uses, then `je` to `jmp asm_extern__fallback_f`",
  "the code at the target of instruction 3 must be `jmp asm_extern__fallback_f` alone",
  "only the gate may name the flag `asm_extern__cpu_bmi2_adx`",
  "with the jump to `asm_extern__fallback_f` retargeted to the entry label: the program defines `asm_extern__cpu_bmi2_adx`, a gate flag, which is a symbol outside the routine"]
-/
#guard_msgs in
#eval [inPlace, noGate, wrongFlag, jneGate, lateGate, labelledGate, gateToBody, flagTwice,
  definesFlag].map gateReason

-- The gate is printed with the flag as a global symbol, like the fallback symbol, declared hidden.
/--
info: # asm_extern emitter 1: `f` in module `M`. Generated; do not edit.
	.section	.text.asm_extern_f,"ax",@progbits
	.p2align	4
	.globl	asm_extern_f
	.hidden	asm_extern_f
	.type	asm_extern_f,@function
asm_extern_f:
	.hidden	asm_extern__cpu_bmi2_adx
.Lasm_extern_f_0:
	cmpl	$1, (%rdi)
	jnz	.Lasm_extern_f_1
	cmpb	$0, asm_extern__cpu_bmi2_adx(%rip)
	jz	.Lasm_extern_f_1
-/
#guard_msgs (substring := true) in
#eval match Emit.emit "asm_extern_f" "f" "M" inPlace "f" [.bmi2, .adx]
    (inPlace := some ("asm_extern__fallback_f", .rdi)) with
  | .ok s => IO.print s
  | .error m => IO.print s!"error: {m}"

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
      (fun p => !admitsRows p "f" [.bmi2, .adx] 8 1) = true := by decide +kernel

/-- The emitter's reasons. -/
def reason (p : Program) (caps : Caps) (stack args : Nat) : String :=
  match Emit.admitProgram p "f" caps stack args with
  | .error m => m
  | .ok _ => "admitted"

/-- info: "a capability is admitted only in an in-place routine whose instruction 2 is the gate `cmpb $0, asm_extern__cpu_bmi2_adx(%rip)`" -/
#guard_msgs in
#eval reason allForms [.bmi2, .adx] 8 1

/-- info: "a capability is admitted only in an in-place routine whose instruction 2 is the gate `cmpb $0, asm_extern__cpu_bmi2(%rip)`" -/
#guard_msgs in
#eval reason mulxOnly [.bmi2] 0 0

/-- info: "directive 1: `mulx` needs BMI2, which is not in the routine's capability set" -/
#guard_msgs in
#eval reason allForms [.adx] 8 1

/-- info: "directive 5: `adcx` needs ADX, which is not in the routine's capability set" -/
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

/-! ## The emitter's text

Printed without the admission check (`Emit.emitText`): outside a gated in-place routine the
emitter rejects these rows (`reason` above). -/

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
#eval IO.print <| match Emit.emitText "asm_extern_f" "f" "M" allForms [.bmi2, .adx] 8 1 none with
  | .ok s => "\n".intercalate (((s.splitOn "\n").drop 7).take 14) ++ "\n"
  | .error e => e

/-! ## The access rule

The first-return theorem holds for every capability set: here for a routine with a `mulx` row,
proved with `asm_exec`, whose rows and shape the profile admits with `[.bmi2]` (`admitsRows`; the
routine has no gate, so `admits` rejects it). -/

def mulLo.prototype (a b : UInt64) : UInt64 := a * b

/-- `rax` := the low half of `rdi * rsi`. -/
def mulLo : Program := ⸨prog| f: movq %rsi, %rdx; mulxq %rdi, %rax, %rcx; ret⸩

theorem mulLo.spec : Implements mulLo "f" mulLo.prototype := by
  asm_exec
  apply BitVec.eq_of_toNat_eq
  simp [mulLo.prototype]

theorem mulLo_rows : admitsRows mulLo "f" [.bmi2] = true := by decide +kernel

example [L : Kraken.WellFormedLayout mulLo] (hal : ConstsAligned mulLo) (R : Mem 64 → Prop)
    (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr mulLo ra) (t : MachineData)
    (ht : SysV.Call 0 (Consts mulLo ⋆ (StackArgs [] t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre (UInt64 → UInt64 → UInt64) (entryArgs t)))) ra t) :=
  firstReturn mulLo_rows mulLo.spec hal R ra hra [] rfl t ht

/-- info: 'AsmExtern.Profile.stepOKA_capOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepOKA_capOp

end AsmExternTests.Caps
