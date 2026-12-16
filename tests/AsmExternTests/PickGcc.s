	.file	"Pick.c"
	.text
	.p2align 4
	.globl	pick
	.type	pick, @function
pick:
.LFB0:
	.cfi_startproc
	andl	$1, %edi
	movsd	.LC0(%rip), %xmm0
	jne	.L1
	movsd	.LC1(%rip), %xmm0
.L1:
	ret
	.cfi_endproc
.LFE0:
	.size	pick, .-pick
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC0:
	.long	0
	.long	1073217536
	.align 8
.LC1:
	.long	0
	.long	1070596096
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
