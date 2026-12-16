# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Every data directive and literal form that include_asm reads, in a constant pool after the code.
f:
	movq	%rdi, %rax
	ret
	.section	.rodata
	.align 8
	.type	.Lt, @object
	.size	.Lt, 27
.Lt:
	.byte	1, -1, 0x7f, 010, 0b11, 255, -128
	.short	-2
	.value	0x1234
	.long	-2147483648
	.long	4294967295
	.quad	0x8000000000000000
.Ls:
	.ascii	"a\tb\"\\\001\x41#;"
	.asciz	"x"
	.string	""
	.zero	3
	.balign	4, 0xcc
	.p2align 4
.Lu:
	.quad	-1
