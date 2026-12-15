# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
  .text
  .globl umax
umax:
  movq %rdi, %rax
  cmpq %rsi, %rax
  cmovbq %rsi, %rax
  ret
