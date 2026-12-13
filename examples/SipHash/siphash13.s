	.text
	.file	"siphash13.c"
	.globl	siphash13                       # -- Begin function siphash13
	.p2align	4, 0x90
	.type	siphash13,@function
siphash13:                              # @siphash13
# %bb.0:
	movabsq	$8317987319222330741, %r8       # imm = 0x736F6D6570736575
	xorq	%rdi, %r8
	movabsq	$7237128888997146477, %rax      # imm = 0x646F72616E646F6D
	xorq	%rsi, %rax
	movabsq	$7816392313619706465, %rcx      # imm = 0x6C7967656E657261
	xorq	%rdi, %rcx
	xorq	%rdx, %rsi
	addq	%rax, %r8
	rolq	$13, %rax
	movabsq	$8387220255154660723, %rdi      # imm = 0x7465646279746573
	xorq	%r8, %rax
	rolq	$32, %r8
	xorq	%rsi, %rdi
	addq	%rdi, %rcx
	rolq	$16, %rdi
	xorq	%rcx, %rdi
	addq	%rdi, %r8
	rolq	$21, %rdi
	xorq	%r8, %rdi
	addq	%rax, %rcx
	rolq	$17, %rax
	xorq	%rcx, %rax
	rolq	$32, %rcx
	xorq	%rdx, %r8
	movabsq	$576460752303423488, %rsi       # imm = 0x800000000000000
	addq	%rax, %r8
	rolq	$13, %rax
	movq	%rdi, %rdx
	xorq	%r8, %rax
	rolq	$32, %r8
	xorq	%rsi, %rdx
	addq	%rdx, %rcx
	shrdq	$48, %rdi, %rdx
	xorq	%rcx, %rdx
	addq	%rdx, %r8
	rolq	$21, %rdx
	addq	%rax, %rcx
	rolq	$17, %rax
	xorq	%r8, %rdx
	xorq	%rcx, %rax
	rolq	$32, %rcx
	xorq	%rsi, %r8
	addq	%rax, %r8
	rolq	$13, %rax
	xorq	%r8, %rax
	rolq	$32, %r8
	xorq	$255, %rcx
	addq	%rdx, %rcx
	rolq	$16, %rdx
	xorq	%rcx, %rdx
	addq	%rdx, %r8
	rolq	$21, %rdx
	addq	%rax, %rcx
	rolq	$17, %rax
	xorq	%rcx, %rax
	rolq	$32, %rcx
	xorq	%r8, %rdx
	addq	%rax, %r8
	rolq	$13, %rax
	xorq	%r8, %rax
	rolq	$32, %r8
	addq	%rdx, %rcx
	rolq	$16, %rdx
	xorq	%rcx, %rdx
	addq	%rdx, %r8
	rolq	$21, %rdx
	addq	%rax, %rcx
	rolq	$17, %rax
	xorq	%rcx, %rax
	rolq	$32, %rcx
	xorq	%r8, %rdx
	addq	%rax, %r8
	rolq	$13, %rax
	addq	%rdx, %rcx
	rolq	$16, %rdx
	xorq	%rcx, %rdx
	rolq	$21, %rdx
	xorq	%r8, %rax
	addq	%rax, %rcx
	rolq	$17, %rax
	movq	%rcx, %rsi
	rolq	$32, %rsi
	xorq	%rcx, %rax
	xorq	%rdx, %rax
	xorq	%rsi, %rax
	retq
.Lfunc_end0:
	.size	siphash13, .Lfunc_end0-siphash13
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
