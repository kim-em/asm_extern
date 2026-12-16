	.text
	.file	"is_elf64.c"
	.globl	is_elf64                        # -- Begin function is_elf64
	.p2align	4, 0x90
	.type	is_elf64,@function
is_elf64:                               # @is_elf64
# %bb.0:
	cmpq	$20, 8(%rdi)
	jb	.LBB0_1
# %bb.2:
	cmpl	$1179403647, 24(%rdi)           # imm = 0x464C457F
	jne	.LBB0_1
# %bb.3:
	cmpb	$2, 28(%rdi)
	jne	.LBB0_1
# %bb.4:
	cmpb	$1, 29(%rdi)
	sete	%cl
	cmpw	$62, 42(%rdi)
	sete	%al
	andb	%cl, %al
                                        # kill: def $al killed $al killed $eax
	retq
.LBB0_1:
	xorl	%eax, %eax
                                        # kill: def $al killed $al killed $eax
	retq
.Lfunc_end0:
	.size	is_elf64, .Lfunc_end0-is_elf64
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
