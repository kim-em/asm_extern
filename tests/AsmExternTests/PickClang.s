	.text
	.file	"Pick.c"
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	3                               # -- Begin function pick
.LCPI0_0:
	.quad	0x3ff8000000000000              # double 1.5
	.quad	0x3fd0000000000000              # double 0.25
	.text
	.globl	pick
	.p2align	4, 0x90
	.type	pick,@function
pick:                                   # @pick
	.cfi_startproc
# %bb.0:
	xorl	%eax, %eax
	testb	$1, %dil
	sete	%al
	leaq	.LCPI0_0(%rip), %rcx
	movsd	(%rcx,%rax,8), %xmm0            # xmm0 = mem[0],zero
	retq
.Lfunc_end0:
	.size	pick, .Lfunc_end0-pick
	.cfi_endproc
                                        # -- End function
	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
