	.text
	.file	"mismatch16.c"
	.globl	mismatch16                      # -- Begin function mismatch16
	.p2align	4, 0x90
	.type	mismatch16,@function
mismatch16:                             # @mismatch16
# %bb.0:
	movq	8(%rdi), %rcx
	movq	8(%rsi), %rax
	cmpq	%rax, %rcx
	cmovbq	%rcx, %rax
	andq	$-16, %rax
	je	.LBB0_1
# %bb.2:
	xorl	%ecx, %ecx
.LBB0_3:                                # =>This Inner Loop Header: Depth=1
	movdqu	24(%rdi,%rcx), %xmm0
	movdqu	24(%rsi,%rcx), %xmm1
	pcmpeqb	%xmm0, %xmm1
	pmovmskb	%xmm1, %edx
	cmpw	$-1, %dx
	jne	.LBB0_5
# %bb.4:                                #   in Loop: Header=BB0_3 Depth=1
	addq	$16, %rcx
	cmpq	%rax, %rcx
	jb	.LBB0_3
# %bb.6:
	retq
.LBB0_1:
	xorl	%eax, %eax
	retq
.LBB0_5:
	notl	%edx
	bsfw	%dx, %ax
	movzwl	%ax, %eax
	orq	%rax, %rcx
	movq	%rcx, %rax
	retq
.Lfunc_end0:
	.size	mismatch16, .Lfunc_end0-mismatch16
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
