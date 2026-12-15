# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# A routine in the style of clang's output: alignment, symbol and type directives before the entry
# label, call-frame directives, a trailing label, `.size`, `.ident` and the stack note.
	.text
	.file	"ident.c"
	.globl	f
	.p2align	4
	.type	f,@function
f:
	.cfi_startproc
	movq	%rdi, %rax
	ret
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
	.cfi_endproc
	.ident	"clang version 15.0.7"
	.section	".note.GNU-stack","",@progbits
