# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
	.globl	f; .byte 0x90
f:
	movq	%rdi, %rax
	ret
