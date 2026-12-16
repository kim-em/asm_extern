	.text
	.file	"Det3.c"
	.globl	det3                            # -- Begin function det3
	.p2align	4, 0x90
	.type	det3,@function
det3:                                   # @det3
# %bb.0:
	pushq	%r14
	pushq	%rbx
	movq	24(%rsp), %r10
	movq	32(%rsp), %rax
	movq	40(%rsp), %r11
	movq	%r11, %r14
	imulq	%r8, %r14
	movq	%rax, %rbx
	imulq	%r9, %rbx
	subq	%rbx, %r14
	imulq	%rdi, %r14
	imulq	%rcx, %r11
	imulq	%r10, %r9
	subq	%r11, %r9
	imulq	%rsi, %r9
	imulq	%rcx, %rax
	imulq	%r8, %r10
	subq	%r10, %rax
	imulq	%rdx, %rax
	addq	%r14, %rax
	addq	%r9, %rax
	popq	%rbx
	popq	%r14
	retq
.Lfunc_end0:
	.size	det3, .Lfunc_end0-det3
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
