/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern
import AsmExternTests.Max
import AsmExternTests.Objects
import AsmExternTests.InPlace

/-! # `#asm_extern_info`

The manifests of routines of other modules, which are in their private parts (read from the
`.olean.private` files), without the build level, which depends on what was built:
`tests/info/run.sh` checks it after the image check. -/

namespace AsmExternTests.Info

set_option asm_extern.info.buildLevel false

/--
info: asm_extern: AsmExternTests.Max.umax
  module:      AsmExternTests.Max
  symbol:      asm_extern_AsmExternTests_Max_umax
  ISA:         x86-64-v1, capabilities: none
  signature:   UInt64 → UInt64 → UInt64
  C prototype: uint64_t asm_extern_AsmExternTests_Max_umax(uint64_t, uint64_t);
  stack:       0 bytes, 0 stack argument words
  entry:       umax
  prototype:   AsmExternTests.Max.umax.prototype
  spec:        AsmExternTests.Max.umax.spec
  certificate: AsmExternTests.Max.umax._asm_verified
  input:       Max.S (read by AsmExternTests.Max), SHA-256 d930c31b2ec99e350ffc283456260412e228d2fd7ce12a60fa8c753b552ad842
  source:      SHA-256 e8b10791eb87842b3481ca4a835c47a512af31df239248f48baa9b6856c625ce

# asm_extern emitter 1: `AsmExternTests.Max.umax` in module `AsmExternTests.Max`. Generated; do not edit.
	.section	.text.asm_extern_AsmExternTests_Max_umax,"ax",@progbits
	.p2align	4
	.globl	asm_extern_AsmExternTests_Max_umax
	.hidden	asm_extern_AsmExternTests_Max_umax
	.type	asm_extern_AsmExternTests_Max_umax,@function
asm_extern_AsmExternTests_Max_umax:
.Lasm_extern_AsmExternTests_Max_umax_0:
	movq	%rdi, %rax
	cmpq	%rsi, %rax
	cmovcq	%rsi, %rax
	ret
.Lasm_extern_AsmExternTests_Max_umax_end:
	.size	asm_extern_AsmExternTests_Max_umax, .Lasm_extern_AsmExternTests_Max_umax_end-asm_extern_AsmExternTests_Max_umax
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
#asm_extern_info AsmExternTests.Max.umax

/--
info: asm_extern: AsmExternTests.Objects.sizeSum
  module:      AsmExternTests.Objects
  symbol:      asm_extern_AsmExternTests_Objects_sizeSum
  ISA:         x86-64-v1, capabilities: none
  signature:   @& ByteArray → @& ByteArray → UInt64
  C prototype: uint64_t asm_extern_AsmExternTests_Objects_sizeSum(lean_object*, lean_object*);
  stack:       0 bytes, 0 stack argument words
  entry:       sizeSum
  prototype:   AsmExternTests.Objects.sizeSum.prototype
  spec:        AsmExternTests.Objects.sizeSum.spec
  certificate: AsmExternTests.Objects.sizeSum._asm_verified
  inputs:      none
  source:      SHA-256 202cca2d084d62c9f4c36f0a5e41b27bd96963a10cd00ebd9d6cfe8b2af40f3b

# asm_extern emitter 1: `AsmExternTests.Objects.sizeSum` in module `AsmExternTests.Objects`. Generated; do not edit.
	.section	.text.asm_extern_AsmExternTests_Objects_sizeSum,"ax",@progbits
	.p2align	4
	.globl	asm_extern_AsmExternTests_Objects_sizeSum
	.hidden	asm_extern_AsmExternTests_Objects_sizeSum
	.type	asm_extern_AsmExternTests_Objects_sizeSum,@function
asm_extern_AsmExternTests_Objects_sizeSum:
.Lasm_extern_AsmExternTests_Objects_sizeSum_0:
	movq	8(%rdi), %rax
	movq	8(%rsi), %rcx
	addq	%rcx, %rax
	ret
.Lasm_extern_AsmExternTests_Objects_sizeSum_end:
	.size	asm_extern_AsmExternTests_Objects_sizeSum, .Lasm_extern_AsmExternTests_Objects_sizeSum_end-asm_extern_AsmExternTests_Objects_sizeSum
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
#asm_extern_info AsmExternTests.Objects.sizeSum

-- An in-place routine: its owned argument and its fallback.
/--
info: asm_extern: AsmExternTests.InPlace.zeroFirst
  module:      AsmExternTests.InPlace
  symbol:      asm_extern_AsmExternTests_InPlace_zeroFirst
  ISA:         x86-64-v1, capabilities: none
  signature:   ByteArray → ByteArray
  C prototype: lean_object* asm_extern_AsmExternTests_InPlace_zeroFirst(lean_object*);
  stack:       0 bytes, 0 stack argument words
  entry:       zeroFirst
  prototype:   AsmExternTests.InPlace.zeroFirst.proto
  spec:        AsmExternTests.InPlace.zf_implements
  certificate: AsmExternTests.InPlace.zeroFirst._asm_verified
  in place:    may update the owned `ByteArray` in `rdi` in place, only when its count is 1
  fallback:    asm_extern__fallback_AsmExternTests_InPlace_zeroFirst, exported by AsmExternTests.InPlace.zeroFirst._asm_fallback
  inputs:      none
  source:      SHA-256 13f3a4d130299607fc52d2a2122cd77d649effc73de7129412c660697ad2f6cd

# asm_extern emitter 1: `AsmExternTests.InPlace.zeroFirst` in module `AsmExternTests.InPlace`. Generated; do not edit.
	.section	.text.asm_extern_AsmExternTests_InPlace_zeroFirst,"ax",@progbits
	.p2align	4
	.globl	asm_extern_AsmExternTests_InPlace_zeroFirst
	.hidden	asm_extern_AsmExternTests_InPlace_zeroFirst
	.type	asm_extern_AsmExternTests_InPlace_zeroFirst,@function
asm_extern_AsmExternTests_InPlace_zeroFirst:
.Lasm_extern_AsmExternTests_InPlace_zeroFirst_0:
	cmpl	$1, (%rdi)
	jnz	.Lasm_extern_AsmExternTests_InPlace_zeroFirst_1
	cmpq	$0, 8(%rdi)
	jz	.Lasm_extern_AsmExternTests_InPlace_zeroFirst_2
	movb	$0, 24(%rdi)
	jmp	.Lasm_extern_AsmExternTests_InPlace_zeroFirst_2
.Lasm_extern_AsmExternTests_InPlace_zeroFirst_1:
	jmp	asm_extern__fallback_AsmExternTests_InPlace_zeroFirst
.Lasm_extern_AsmExternTests_InPlace_zeroFirst_2:
	movq	%rdi, %rax
	ret
.Lasm_extern_AsmExternTests_InPlace_zeroFirst_end:
	.size	asm_extern_AsmExternTests_InPlace_zeroFirst, .Lasm_extern_AsmExternTests_InPlace_zeroFirst_end-asm_extern_AsmExternTests_InPlace_zeroFirst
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
#asm_extern_info AsmExternTests.InPlace.zeroFirst

/--
error: #asm_extern_info: `AsmExternTests.Max.umax.prototype` has no manifest: it is not an `@[asm_extern]` declaration
-/
#guard_msgs in
#asm_extern_info AsmExternTests.Max.umax.prototype

end AsmExternTests.Info
