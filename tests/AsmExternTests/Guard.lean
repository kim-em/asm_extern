/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # The in-place guard

`Profile.admitsInPlace p entry fb owned` admits a routine that updates the object at `owned` in
place: instruction 0 is `cmpl $1, 0(%owned)`, instruction 1 is `jne l` where the code at `l` is
`jmp fb` alone, no jump goes to instruction 0 or 1, and no other memory operand based on `owned`
has a displacement below 8 (`Profile.guardOk`); and the rest is `admitsFallback` with stores.

Each rejected program below differs from the admitted `base` in one place, and is still admitted
by `admitsFallback … true`, so the guard alone rejects it. Each names the mutant of `guardOk` it
kills. -/

open Kraken.X64 AsmExtern AsmExtern.Profile

public section

namespace AsmExternTests.Guard

/-- `admitsFallback` with stores, as `admitsInPlace` checks it, for the entry `f` and the fallback
symbol `asm_extern__fallback_f`. -/
def fb (p : Program) : Bool := admitsFallback p "f" "asm_extern__fallback_f" [] 0 0 true

/-- `admitsInPlace` for the entry `f`, the fallback symbol `asm_extern__fallback_f` and the owned
register `rdi`. -/
def ip (p : Program) : Bool := admitsInPlace p "f" "asm_extern__fallback_f" .rdi []

/-- The admitted form: the guard, a read of the size and of the data, a store to the data, and
the stub `.Lfb: jmp asm_extern__fallback_f` before the final `ret`. -/
def base : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movq 8(%rdi), %rcx
  movq 24(%rdi), %rax
  addq %rcx, %rax
  movq %rax, 24(%rdi)
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem base_admits : ip base = true := by decide +kernel

/-- The guard is checked against the owned register: `base` is not admitted for `rsi`. -/
theorem base_other_owned : admitsInPlace base "f" "asm_extern__fallback_f" .rsi [] = false := by
  decide +kernel

/-- The stores need the store row: without it, `admitsFallback` rejects `base`. -/
theorem base_needs_stores : admitsFallback base "f" "asm_extern__fallback_f" [] = false := by
  decide +kernel

/-- The guard on `rsi` (mutant: `isGuard` ignores the base register). -/
def wrongReg : Program := ⸨prog|
f:
  cmpl $1, (%rsi)
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A 64-bit compare, which also reads `m_cs_sz`, `m_other` and `m_tag` (mutant: `isGuard`
ignores the operation width). -/
def wrongWidth : Program := ⸨prog|
f:
  cmpq $1, (%rdi)
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A byte compare, which reads only the low byte of the count (mutant: as `wrongWidth`, for a
narrower width). -/
def byteWidth : Program := ⸨prog|
f:
  cmpb $1, (%rdi)
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- `cmpl $2` (mutant: `isGuard` ignores the immediate). -/
def cmpTwo : Program := ⸨prog|
f:
  cmpl $2, (%rdi)
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- The guard at displacement 4, `m_cs_sz` and its neighbours (mutant: `isGuard` ignores the
displacement). -/
def cmpDisp : Program := ⸨prog|
f:
  cmpl $1, 4(%rdi)
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- `je` in place of `jne`: the fast path would run on a shared object (mutant: `guardOk`
ignores the condition code). -/
def je : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  je .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- An instruction before the guard (mutant: `guardOk` looks for the guard anywhere, or skips
instructions before it). -/
def notFirst : Program := ⸨prog|
f:
  movq %rdi, %rax
  cmpl $1, (%rdi)
  jne .Lfb
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- The stub does more than `jmp`: it changes an argument before the fallback (mutant: `stubAt`
accepts any code at the label that ends in the jump, or is not checked). -/
def fatStub : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  movq %rdx, %rsi
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- `jne` to a label whose code is the fast path, not the stub (mutant: `stubAt` checks only
that some label is followed by the jump, not the one `jne` names). -/
def wrongStub : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Ldone
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A second read of the count, after the guard (mutant: the `nearHeader` clause is dropped). -/
def secondRead : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movl (%rdi), %eax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A read of the count's top byte, at displacement 3 (mutant: only displacement 0 is
rejected). -/
def topByte : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movb 3(%rdi), %al
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A read at displacement 7, the last byte of the header word (mutant: the bound is 4, or
compares the end of the access instead of its displacement). -/
def disp7 : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movb 7(%rdi), %al
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A read below the object, at displacement -4, whose 8 bytes include the count (mutant: only
non-negative displacements are rejected). -/
def below : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movq -4(%rdi), %rax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A read of the count through an index register with displacement 0 (mutant: operands with an
index are skipped). -/
def indexedRead : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movb (%rdi,%rcx), %al
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A store to the count (mutant: only loads are inspected). -/
def countStore : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movl $2, (%rdi)
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A second read of the count by an integer row (`cmp`), not a `mov` (mutant: only `mov`
sources are inspected). -/
def cmpAgain : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  cmpl $1, (%rdi)
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A jump back to instruction 0 (mutant: uses of the entry label are not checked). -/
def backTo0 : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movq %rdi, %rax
  decq %rcx
  jnz f
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- A jump back to instruction 1, through a label between the guard's instructions (mutant: a
label between instructions 0 and 1 is allowed). -/
def backTo1 : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
.Lg:
  jne .Lfb
  movq %rdi, %rax
  decq %rcx
  jnz .Lg
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

/-- Each program differs from `base` in one place, is admitted by `admitsFallback` with stores,
and is rejected by the guard. -/
theorem guard_only :
    [wrongReg, wrongWidth, byteWidth, cmpTwo, cmpDisp, je, notFirst, fatStub, wrongStub,
      secondRead, topByte, disp7, below, indexedRead, countStore, cmpAgain, backTo0, backTo1].all
      (fun p => fb p && !ip p) = true := by decide +kernel

/-- Displacement 8, `m_size`, is admitted, with or without an index (mutant: the bound is above
8). `base` reads `8(%rdi)` as well. -/
def disp8 : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movq 8(%rdi,%rcx,8), %rax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem disp8_admits : ip disp8 = true := by decide +kernel

/-- `jne` straight to the fallback symbol, with no stub (mutant: `jumpsTo` accepts a `jcc`, and
`guardOk` the jump without a stub). Both checks reject it. -/
def jccExternal : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne asm_extern__fallback_f
  movq %rdi, %rax
  ret⸩

theorem jccExternal_rejected :
    fb jccExternal = false ∧ guardOk jccExternal "f" "asm_extern__fallback_f" .rdi [] = false := by
  decide +kernel

/-! ## The emitter -/

/-- `base` without its store, which the emitter refuses. -/
def emitted : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfb
  movq 8(%rdi), %rax
  movq %rdi, %rax
  jmp .Ldone
.Lfb:
  jmp asm_extern__fallback_f
.Ldone:
  ret⸩

theorem emitted_admits : ip emitted = true := by decide +kernel

def emitText (p : Program) : String :=
  match Emit.emit "asm_extern_f" "f" "M" p "f" [] (inPlace := some ("asm_extern__fallback_f", .rdi))
  with
  | .ok s => s
  | .error m => s!"error: {m}"

-- The fallback symbol is printed verbatim, and the stub's label as a local label.
/--
info: # asm_extern emitter 1: `f` in module `M`. Generated; do not edit.
	.section	.text.asm_extern_f,"ax",@progbits
	.p2align	4
	.globl	asm_extern_f
	.hidden	asm_extern_f
	.type	asm_extern_f,@function
asm_extern_f:
.Lasm_extern_f_0:
	cmpl	$1, (%rdi)
	jnz	.Lasm_extern_f_1
	movq	8(%rdi), %rax
	movq	%rdi, %rax
	jmp	.Lasm_extern_f_2
.Lasm_extern_f_1:
	jmp	asm_extern__fallback_f
.Lasm_extern_f_2:
	ret
.Lasm_extern_f_end:
	.size	asm_extern_f, .Lasm_extern_f_end-asm_extern_f
	.section	.note.GNU-stack,"",@progbits
-/
#guard_msgs (substring := true) in
#eval IO.print (emitText emitted)

-- Without `inPlace`, the fallback symbol is an undefined label.
/-- info: "the program refers to label `asm_extern__fallback_f`, which it does not define" -/
#guard_msgs in
#eval match Emit.emit "asm_extern_f" "f" "M" emitted "f" [] with
  | .ok _ => "admitted" | .error m => m

-- The emitter's reason for each guard rejection.
/--
info: ["error: instruction 0 must be the guard `cmpl $1, (%rdi)`",
  "error: instruction 1 must be `jne` to a label whose only instruction is `jmp asm_extern__fallback_f`",
  "error: the code at the target of instruction 1 must be `jmp asm_extern__fallback_f` alone",
  "error: directive 3: a memory operand based on %rdi with a displacement below 8 (only the guard may read the reference count)",
  "error: the program jumps to the entry label `f`, into the guard"]
-/
#guard_msgs in
#eval [wrongReg, je, fatStub, secondRead, backTo0].map emitText

-- The emitter prints the store of `base`, `movq %rax, 24(%rdi)`, which only an in-place routine
-- may have.
/--
info: "# asm_extern emitter 1: `f` in module `M`. Generated; do not edit.\n\t.section\t.text.asm_extern_f,\"ax\",@progbits\n\t.p2align\t4\n\t.globl\tasm_extern_f\n\t.hidden\tasm_extern_f\n\t.type\tasm_extern_f,@function\nasm_extern_f:\n.Lasm_extern_f_0:\n\tcmpl\t$1, (%rdi)\n\tjnz\t.Lasm_extern_f_1\n\tmovq\t8(%rdi), %rcx\n\tmovq\t24(%rdi), %rax\n\taddq\t%rcx, %rax\n\tmovq\t%rax, 24(%rdi)\n\tmovq\t%rdi, %rax\n\tjmp\t.Lasm_extern_f_2\n.Lasm_extern_f_1:\n\tjmp\tasm_extern__fallback_f\n.Lasm_extern_f_2:\n\tret\n.Lasm_extern_f_end:\n\t.size\tasm_extern_f, .Lasm_extern_f_end-asm_extern_f\n\t.section\t.note.GNU-stack,\"\",@progbits\n\t.section\t.note.gnu.property,\"a\",@note\n\t.p2align\t3\n\t.long\t4\n\t.long\t16\n\t.long\t5\n\t.asciz\t\"GNU\"\n\t.long\t0xc0000002\n\t.long\t4\n\t.long\t2\n\t.p2align\t3\n"
-/
#guard_msgs in
#eval emitText base

end AsmExternTests.Guard
