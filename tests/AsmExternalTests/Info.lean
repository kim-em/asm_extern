/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal
import AsmExternalTests.Max
import AsmExternalTests.Objects

/-! # `#asm_extern_info`

The manifests of routines of other modules, which are in their private parts (read from the
`.olean.private` files), without the build level, which depends on what was built:
`tests/info/run.sh` checks it after the image check. -/

namespace AsmExternalTests.Info

set_option asm_extern.info.buildLevel false

/--
info: asm_extern: AsmExternalTests.Max.umax
  module:      AsmExternalTests.Max
  symbol:      asm_extern_AsmExternalTests_Max_umax
  profile:     int-v1 (ISA baseline x86-64-v1)
  signature:   UInt64 → UInt64 → UInt64
  C prototype: uint64_t asm_extern_AsmExternalTests_Max_umax(uint64_t, uint64_t);
  stack:       0 bytes, 0 stack argument words
  entry:       umax
  prototype:   AsmExternalTests.Max.umax.prototype
  spec:        AsmExternalTests.Max.umax.spec
  certificate: AsmExternalTests.Max.umax._asm_verified
  input:       Max.S (read by AsmExternalTests.Max), SHA-256 d930c31b2ec99e350ffc283456260412e228d2fd7ce12a60fa8c753b552ad842
  source:      SHA-256 9b9a667fb4b62b7c1daeeb09487692c2b35f8b462e92c50b6f90541d275ee65c

# asm_extern emitter 2: `AsmExternalTests.Max.umax` in module `AsmExternalTests.Max`. Generated; do not edit.
	.section	.text.asm_extern_AsmExternalTests_Max_umax,"ax",@progbits
	.p2align	4
	.globl	asm_extern_AsmExternalTests_Max_umax
	.hidden	asm_extern_AsmExternalTests_Max_umax
	.type	asm_extern_AsmExternalTests_Max_umax,@function
asm_extern_AsmExternalTests_Max_umax:
.Lasm_extern_AsmExternalTests_Max_umax_0:
	movq	%rdi, %rax
	cmpq	%rsi, %rax
	cmovcq	%rsi, %rax
	ret
.Lasm_extern_AsmExternalTests_Max_umax_end:
	.size	asm_extern_AsmExternalTests_Max_umax, .Lasm_extern_AsmExternalTests_Max_umax_end-asm_extern_AsmExternalTests_Max_umax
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
-/
#guard_msgs in
#asm_extern_info AsmExternalTests.Max.umax

/--
info: asm_extern: AsmExternalTests.Objects.sizeSum
  module:      AsmExternalTests.Objects
  symbol:      asm_extern_AsmExternalTests_Objects_sizeSum
  profile:     float-v1 (ISA baseline x86-64-v1)
  signature:   @& ByteArray → @& ByteArray → UInt64
  C prototype: uint64_t asm_extern_AsmExternalTests_Objects_sizeSum(lean_object*, lean_object*);
  stack:       0 bytes, 0 stack argument words
  entry:       sizeSum
  prototype:   AsmExternalTests.Objects.sizeSum_prototype
  spec:        AsmExternalTests.Objects.sizeSum_spec
  certificate: AsmExternalTests.Objects.sizeSum._asm_verified
  inputs:      none
  source:      SHA-256 0dabc119ab3cc43a5c022abb29b756cddfb256848e42f1e6bdb2734adcf1de69

# asm_extern emitter 2: `AsmExternalTests.Objects.sizeSum` in module `AsmExternalTests.Objects`. Generated; do not edit.
	.section	.text.asm_extern_AsmExternalTests_Objects_sizeSum,"ax",@progbits
	.p2align	4
	.globl	asm_extern_AsmExternalTests_Objects_sizeSum
	.hidden	asm_extern_AsmExternalTests_Objects_sizeSum
	.type	asm_extern_AsmExternalTests_Objects_sizeSum,@function
asm_extern_AsmExternalTests_Objects_sizeSum:
.Lasm_extern_AsmExternalTests_Objects_sizeSum_0:
	movq	8(%rdi), %rax
	movq	8(%rsi), %rcx
	addq	%rcx, %rax
	ret
.Lasm_extern_AsmExternalTests_Objects_sizeSum_end:
	.size	asm_extern_AsmExternalTests_Objects_sizeSum, .Lasm_extern_AsmExternalTests_Objects_sizeSum_end-asm_extern_AsmExternalTests_Objects_sizeSum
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
-/
#guard_msgs in
#asm_extern_info AsmExternalTests.Objects.sizeSum

/--
error: #asm_extern_info: `AsmExternalTests.Max.umax.prototype` has no manifest: it is not an `@[asm_extern]` declaration
-/
#guard_msgs in
#asm_extern_info AsmExternalTests.Max.umax.prototype

end AsmExternalTests.Info
