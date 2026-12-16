# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
f:
	movq	%rdi, %rax
	ret
	.section	.data,"aw",@progbits
.LC:
	.quad	1
