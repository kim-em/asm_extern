# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The integer rows with a memory source (`adc` and `sbb` included) at every width, with high
# registers (REX.R, REX.X, REX.B), a constant at `.LT(%rip)`, the reservation, a stack argument,
# indexed and 32-bit displacements, and the 8-bit (`83`, `6b`) and full immediates (`81`, `69`).
# The object-check tests read this file through Kraken's parser (`include_asm`), as the literal,
# and directly, as the body of a hand-written routine followed by 16 bytes at `.LT`.
.Lf:
  movq %rdi, -8(%rsp)
  addb (%rdi), %al
  addb 3(%r10), %r9b
  subw 2(%rdi), %cx
  andl 4(%r10,%r11,4), %r12d
  orq -8(%rsp), %r8
  xorq .LT(%rip), %r11
  xorl .LT(%rip), %eax
  addq 8(%rsp), %rax
  subq 128(%rdi,%rcx,8), %r15
  adcq (%rdi), %rax
  adcb 3(%r10), %r9b
  adcl 8(%rsp), %r13d
  sbbw 2(%rdi), %cx
  sbbl 4(%r10,%r11,4), %r12d
  sbbq .LT(%rip), %r14
  cmpq (%rdi), %rax
  cmpw 6(%r13), %r14w
  cmpl %eax, (%rdi)
  cmpq %r9, 8(%r12)
  cmpb $2, 28(%rdi)
  cmpb %sil, (%rdx)
  cmpw $62, 42(%rdi)
  cmpw $1000, 42(%rdi)
  cmpl $1179403647, 24(%rdi)
  cmpq $-1, 8(%rsp)
  cmpq $100000, .LT(%rip)
  testq %rax, (%rdi)
  testb $1, 16(%rsp)
  testw %r8w, 2(%r9,%rax,2)
  testl $65536, .LT(%rip)
  imulw (%rdi), %ax
  imull 4(%rdi), %r9d
  imulq 8(%rsp), %rax
  imulq .LT(%rip), %r10
  imulq $7, 8(%rsp), %r10
  imulw $3, (%rdi), %cx
  imull $100000, 4(%r10,%r11,4), %r13d
  ret
.LT:
