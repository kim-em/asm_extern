# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Every integer instruction form of the profile, at several widths. The object-check tests read
# this file twice: through Kraken's parser (`include_asm`), as the literal, and directly, as the
# body of a hand-written routine. Labels are `.L` labels, so the object has no other symbol.
.Lf:
  leaq (%rdi,%rdi), %rax
  leaq 8(%rdi,%rsi,4), %rax
  leal -8(,%rsi,8), %eax
  leaq 16(%rdi), %rax
  leaq 1234, %rax
  leaq (%rbp), %r9
  leaq (%rsp), %rax
  leaq (%r12,%r13,2), %r14
  leaq -2147483648(%rax), %rax
  leaq 2147483647(%rax,%rbx,8), %rax
  addq $-5, %rax
  jne .Lf
  jmp .Ll1
.Ll1:
  movabsq $81985529216486895, %rcx
  movabsq $-81985529216486895, %rcx
  movq $2147483648, %rax
  movq $-1, %rdx
  movq $0, %rax
  jrcxz .Ll1
  movl $4294967295, %edx
  movb $255, %r8b
  movw $-1, %r9w
  movb $-1, %sil
  movq %rsp, %rax
  movl %esi, %r11d
  imulq $7, %rsi, %rax
  imulw $-7, %si, %ax
  imull $100000, %esi, %eax
  imull %esi, %eax
  imulq %rsi
  imulb %cl
  shlq %cl, %rax
  shrq $3, %rax
  shlq $1, %rax
  sarw $1, %ax
  rorl $1, %eax
  rolb $7, %al
  rclb $1, %al
  rcrq $63, %rdx
  shldq $3, %rsi, %rax
  shrdw %cl, %si, %ax
  shldl $31, %esi, %eax
  shll %cl, %eax
  sarl %cl, %r9d
  rorl %cl, %eax
  rcrl %cl, %edx
  shrdl %cl, %esi, %eax
  cmovneq %rsi, %rax
  cmovow %si, %ax
  cmovbl %edi, %r10d
  sete %al
  setnp %r10b
  seta %dil
  movzbl %al, %eax
  movzwq %ax, %rax
  movzbw %al, %ax
  movsbq %dil, %rax
  movswl %di, %eax
  movsbw %dil, %ax
  movsbl %r11b, %r11d
  movzbq %r15b, %r15
  movswq %r8w, %r8
  bswapl %eax
  bswapq %r15
  bsfw %r9w, %ax
  bsfl %eax, %r10d
  bsfq %r15, %rdi
  bsrw %ax, %r11w
  bsrl %r8d, %ecx
  bsrq %rsp, %r12
  testb $-128, %al
  testq %rax, %rax
  testw $-1, %r14w
  cmpq %rsi, %rdi
  cmpl $-1, %edi
  cmpb $127, %dil
  cmpq $-2147483648, %rax
  notq %rax
  negl %eax
  incw %ax
  decb %al
  mulb %cl
  mulq %rsi
  divq %rcx
  idivl %ecx
  idivw %r9w
  adcq $1, %rax
  sbbb %al, %al
  andw $255, %ax
  orl $-2147483648, %eax
  xorq %rax, %rax
  subl $2147483647, %r12d
  cld
  nop
  jo .Ll2
  jno .Ll2
  jb .Ll2
  jae .Ll2
  je .Ll2
  jne .Ll2
  jbe .Ll2
  ja .Ll2
  js .Ll2
  jns .Ll2
  jp .Ll2
  jnp .Ll2
  jl .Ll2
  jge .Ll2
  jle .Ll2
  jg .Ll2
.Ll2:
  ret
