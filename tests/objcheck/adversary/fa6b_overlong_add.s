# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Regression fixture: a crafted object the checker once accepted. It must be rejected.
	.section	.text.asm_extern_t,"ax",@progbits
	.p2align	4
	.globl	asm_extern_t
	.hidden	asm_extern_t
	.type	asm_extern_t,@function
asm_extern_t:
.Lasm_extern_t_0:
	.byte 0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x48,0x01,0xf8
	ret
.Lasm_extern_t_end:
	.size	asm_extern_t, .Lasm_extern_t_end-asm_extern_t
	.section	.note.GNU-stack,"",@progbits
