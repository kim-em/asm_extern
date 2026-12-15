# asm_extern emitter 1: `double` in module `Demo.Double`. Generated; do not edit.
	.section	.text.asm_extern_double,"ax",@progbits
	.p2align	4
	.globl	asm_extern_double
	.hidden	asm_extern_double
	.type	asm_extern_double,@function
asm_extern_double:
.Lasm_extern_double_0:
	leaq	(%rdi,%rdi,1), %rax
	addq	$-4, %rax
	ret
.Lasm_extern_double_end:
	.size	asm_extern_double, .Lasm_extern_double_end-asm_extern_double
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a",@note
	.p2align	3
	.long	4
	.long	16
	.long	5
	.asciz	"GNU"
	.long	0xc0000002
	.long	4
	.long	2
	.p2align	3
