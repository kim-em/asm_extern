/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public meta import AsmExtern.Emit

/-! # The emitter's output, pinned (`docs/soundness.md` §9.1) -/

open AsmExtern.Emit

namespace AsmExternTests.Emit

meta def display (r : Except String String) : IO Unit :=
  match r with
  | .ok s => IO.print s
  | .error e => IO.println s!"error: {e}"

meta def double : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  addq $-5, %rax
  jne double
  jmp l1
l1:
  movq $81985529216486895, %rcx
  movq $-1, %rdx
  imulq $7, %rsi, %rax
  shrdw %cl, %si, %ax
  leaq -8(,%rsi,8), %rax
  leaq 1234, %rax
  ret
.Lfunc_end0:⸩

/--
info: # asm_extern emitter 2: `double` in module `Demo.Double`. Generated; do not edit.
	.section	.text.asm_extern_double,"ax",@progbits
	.p2align	4
	.globl	asm_extern_double
	.hidden	asm_extern_double
	.type	asm_extern_double,@function
asm_extern_double:
.Lasm_extern_double_0:
	leaq	(%rdi,%rdi,1), %rax
	addq	$-5, %rax
	jnz	.Lasm_extern_double_0
	jmp	.Lasm_extern_double_1
.Lasm_extern_double_1:
	movabsq	$81985529216486895, %rcx
	movq	$-1, %rdx
	imulq	$7, %rsi, %rax
	shrdw	%cl, %si, %ax
	leaq	-8(,%rsi,8), %rax
	leaq	1234, %rax
	ret
.Lasm_extern_double_2:
.Lasm_extern_double_end:
	.size	asm_extern_double, .Lasm_extern_double_end-asm_extern_double
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a",@note
	.p2align	3
	.long	4
	.long	16
	.long	5
	.asciz	"GNU"
	.long	0xc0000002
	.long	4
	.long	2
	.p2align	3
-/
#guard_msgs in
#eval display (emit "asm_extern_double" "double" "Demo.Double" double "double")

/-- A label named like an outside symbol becomes a local `.L` label. -/
meta def memcpyLabel : Program := ⸨prog|
f:
  jmp memcpy
memcpy:
  ret⸩

/--
info: # asm_extern emitter 2: `f` in module `M`. Generated; do not edit.
	.section	.text.asm_extern_f,"ax",@progbits
	.p2align	4
	.globl	asm_extern_f
	.hidden	asm_extern_f
	.type	asm_extern_f,@function
asm_extern_f:
.Lasm_extern_f_0:
	jmp	.Lasm_extern_f_1
.Lasm_extern_f_1:
	ret
.Lasm_extern_f_end:
	.size	asm_extern_f, .Lasm_extern_f_end-asm_extern_f
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a",@note
	.p2align	3
	.long	4
	.long	16
	.long	5
	.asciz	"GNU"
	.long	0xc0000002
	.long	4
	.long	2
	.p2align	3
-/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" memcpyLabel "f")

-- Names in the header cannot end the comment line.
/--
info: # asm_extern emitter 2: `a?.section evil` in module `M`. Generated; do not edit.
-/
#guard_msgs in
#eval display ((emit "asm_extern_f" "a\n.section evil" "M" memcpyLabel "f").map
  fun s => (s.splitOn "\n").head! ++ "\n")

/-- info: error: `asm_extern f` is not a valid symbol name -/
#guard_msgs in
#eval display (emit "asm_extern f" "f" "M" memcpyLabel "f")

/-- info: error: directive 1: `xchg` is outside the integer profile (its encoding does not determine its operand order) -/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" ⸨prog| f: xchgq %rax, %rcx; ret⸩ "f")

/--
info: error: directive 2: alignment directives are not allowed inside a routine: GNU as may emit any number of padding bytes for them
-/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" ⸨prog| f: nop; .align 16; ret⸩ "f")

/-- info: error: directive 1: immediate 300 does not fit in 8 bits -/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" ⸨prog| f: addb $300, %al; ret⸩ "f")

/-- info: error: directive 1: shift count 64 is 0 after masking -/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" ⸨prog| f: shlq $64, %rax; ret⸩ "f")

/-- info: error: directive 1: `%ah`, `%bh`, `%ch` and `%dh` are not supported -/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" ⸨prog| f: movb %ah, %al; ret⸩ "f")

/-- info: error: directive 1: `popcnt` is not in the x86-64-v1 baseline -/
#guard_msgs in
#eval display (emit "asm_extern_f" "f" "M" ⸨prog| f: popcntq %rdi, %rax; ret⸩ "f")

/-- Indexed loads and `lea` of a data label (`docs/floats.md` §6.2). -/
meta def table : Program := ⸨prog|
f:
  leaq T(%rip), %r10
  movl 12(%r10,%rcx,4), %r8d
  movq -8(%rax), %rax
  mulsd 128(%r10,%r9,8), %xmm5
  movss (%r10), %xmm0
  ret
T:⸩ ++ ([.byteArray ⟨#[0, 0, 128, 63]⟩] : Program)

/--
info: .Lasm_extern_f_0:
	leaq	.Lasm_extern_f_1(%rip), %r10
	movl	12(%r10,%rcx,4), %r8d
	movq	-8(%rax), %rax
	mulsd	128(%r10,%r9,8), %xmm5
	movss	(%r10), %xmm0
	ret
.Lasm_extern_f_1:
	.byte	0,0,128,63
.Lasm_extern_f_end:
-/
#guard_msgs in
#eval display ((emit "asm_extern_f" "f" "M" table "f").map
  fun s => "\n".intercalate (((s.splitOn "\n").drop 7).take 10) ++ "\n")

end AsmExternTests.Emit
