/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import AsmExternal

/-! # The integer profile, through the attribute

Each rejected program below runs `movq %rdi, %rax; ret` from its entry, so it has a clean proof that
it implements the identity, and reaches the subset check (`docs/soundness.md`, §6 and §13). The
offending directive comes after the first `ret`, where no execution reaches it: the subset is a
syntactic restriction on the whole literal, not only on the code a proof visits. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Subset

def id_prototype (x : UInt64) : UInt64 := x

/-- Proves `Implements p "f" id_prototype` for a program whose entry `f` runs
`movq %rdi, %rax; ret`. -/
macro "id_proof" : tactic => `(tactic| (
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, id_prototype]))

/-! ## Accepted -/

def idProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩

theorem id_spec : Implements idProg "f" id_prototype := by id_proof

@[asm_extern id_spec] def ident := id_prototype

/-- A trailing label after the last `ret`, as clang emits (`.Lfunc_end0`). -/
def clangProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
.Lfunc_end0:⸩

theorem clang_spec : Implements clangProg "f" id_prototype := by id_proof

@[asm_extern clang_spec] def clangIdent := id_prototype

/-- Labels named like macros that the C preprocessor predefines (`linux`, `unix`). The emitter
prints every label as `.L<sym>_<k>`, and the facet runs `as` without a preprocessor, so neither
name can turn into a number. `Main` runs it. -/
def cppProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  jmp unix
linux:
  ret
unix:
  jmp linux
  ret⸩

theorem cpp_spec : Implements cppProg "f" id_prototype := by id_proof

@[asm_extern cpp_spec] def cppIdent := id_prototype

/-- Fixture 5: a program computed by structural recursion (`n` padding `nop`s after the `ret`). -/
def pad : Nat → Program
  | 0 => [.instr (.regular .W64 .W64 .ret)]
  | n + 1 => .instr (.regular .W64 .W64 (.nop 1)) :: pad n

def computedProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩ ++ pad 3

theorem computed_spec : Implements computedProg "f" id_prototype := by id_proof

@[asm_extern computed_spec] def computedIdent := id_prototype

-- The certificate is about the literal, not about `computedProg`.
/--
info: AsmExternalTests.Subset.computedIdent._asm_verified :
  Certified
    (⸨prog|
      f:
      movq %rdi, %rax
      ret
      nop
      nop
      nop
      ret⸩)
    "f" computedIdent 0
-/
#guard_msgs in
#check computedIdent._asm_verified

-- Every accepted declaration's certificate yields a run of the model.
example (ra : Int64) := Certified.exists_run ident._asm_verified ra
example (ra : Int64) := Certified.exists_run clangIdent._asm_verified ra
example (ra : Int64) := Certified.exists_run computedIdent._asm_verified ra

/--
info: 'AsmExternalTests.Subset.computedIdent._asm_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms computedIdent._asm_verified

/-! ## Rejected: programs with no well-formed layout, or that are not closed -/

/-- Fixture 2a: a duplicated label. There is no well-formed layout, so `Implements` holds for
every function. -/
def dupProg : Program := ⸨prog|
f:
f:
  ret⸩

def plus7 (x : UInt64) : UInt64 := x + 7

theorem dup_spec : Implements dupProg "f" plus7 :=
  Implements.intro (spec := by intro L _ _; exact absurd L.unique_labels (by decide))

/--
error: asm_extern: the program has no well-formed layout: label `f` is defined more than once
-/
#guard_msgs in
@[asm_extern dup_spec] def dupIdent := plus7

/-- Fixture 2b: a jump to a label the program does not define. -/
def openProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jmp memcpy
  ret⸩

theorem open_spec : Implements openProg "f" id_prototype := by id_proof

/-- error: asm_extern: the program refers to label `memcpy`, which it does not define -/
#guard_msgs in
@[asm_extern open_spec] def openIdent := id_prototype

/-! ## Rejected: labels that are not assembler identifiers -/

/-- Label injection. The label before `ret` contains a line break, so printing it verbatim would
put an extra `incq %rax` into the assembler source: in the model this routine is the identity, but
the printed source would return `x + 1`. -/
def injectProg : Program :=
  [.label "f", .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64))))),
   .label "g:\n\tincq %rax\nh", .instr (.regular .W64 .W64 .ret)]

theorem inject_spec : Implements injectProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 2: the label "g:\n\tincq %rax\nh" is not an assembler identifier (`[A-Za-z_][A-Za-z0-9_]*` or `.L[A-Za-z0-9_]+`)
-/
#guard_msgs in
@[asm_extern inject_spec] def injectIdent := id_prototype

/-- The same, for the entry label (which is also printed in `.set`). -/
def injectEntryProg : Program :=
  [.label "f;nop", .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64))))),
   .instr (.regular .W64 .W64 .ret)]

theorem injectEntry_spec : Implements injectEntryProg "f;nop" id_prototype := by id_proof

/--
error: asm_extern: directive 0: the label "f;nop" is not an assembler identifier (`[A-Za-z_][A-Za-z0-9_]*` or `.L[A-Za-z0-9_]+`)
-/
#guard_msgs in
@[asm_extern injectEntry_spec] def injectEntryIdent := id_prototype

-- The subset itself rejects them, in the kernel.
example : IntProfile.admits injectProg "f" = false := by decide +kernel
example : IntProfile.admits injectEntryProg "f;nop" = false := by decide +kernel
example : IntProfile.labelOk ".LBB0_1" = true := by decide +kernel
example : IntProfile.labelOk "_f9" = true := by decide +kernel
example : IntProfile.labelOk "." = false := by decide +kernel
example : IntProfile.labelOk ".L" = false := by decide +kernel
example : IntProfile.labelOk "1" = false := by decide +kernel
example : IntProfile.labelOk ".text" = false := by decide +kernel
example : IntProfile.labelOk "f$" = false := by decide +kernel

/-! ## Rejected: control flow -/

/-- The entry label must be the first directive. -/
def entryProg : Program := ⸨prog|
g:
  ret
f:
  movq %rdi, %rax
  ret⸩

theorem entry_spec : Implements entryProg "f" id_prototype := by id_proof

/-- error: asm_extern: the entry label `f` must be the first directive of the program -/
#guard_msgs in
@[asm_extern entry_spec] def entryIdent := id_prototype

/-- The last instruction must be `ret`. -/
def lastProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  nop⸩

theorem last_spec : Implements lastProg "f" id_prototype := by id_proof

/-- error: asm_extern: the program must end in `ret` -/
#guard_msgs in
@[asm_extern last_spec] def lastIdent := id_prototype

/-- A jump to a label after the last instruction falls off the end of the routine. -/
def fallProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jne .Lend
  ret
.Lend:⸩

theorem fall_spec : Implements fallProg "f" id_prototype := by id_proof

/--
error: asm_extern: label `.Lend` follows the last instruction, so jumping to it falls off the end of the routine
-/
#guard_msgs in
@[asm_extern fall_spec] def fallIdent := id_prototype

/-- Data directives. -/
def dataProg : Program := idProg ++ [.byteArray ⟨#[1, 2]⟩, .instr (.regular .W64 .W64 .ret)]

theorem data_spec : Implements dataProg "f" id_prototype := by id_proof

/-- error: asm_extern: data directives are not supported in the integer profile -/
#guard_msgs in
@[asm_extern data_spec] def dataIdent := id_prototype

def wordProg : Program := idProg ++ [.word 8 (.int64 0), .instr (.regular .W64 .W64 .ret)]

theorem word_spec : Implements wordProg "f" id_prototype := by id_proof

/-- error: asm_extern: data directives are not supported in the integer profile -/
#guard_msgs in
@[asm_extern word_spec] def wordIdent := id_prototype

/-! ## Rejected: instructions and operands -/

-- A memory operand.
def memProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movq (%rdi), %rax
  ret⸩

theorem mem_spec : Implements memProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`movq (%rdi), %rax`) is outside the integer profile: memory operands are not allowed (the only memory access is the final `ret`)
-/
#guard_msgs in
@[asm_extern mem_spec] def memId := id_prototype

-- `push` and `pop` access memory and move `rsp`.
def pushProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  pushq %rdi
  ret⸩

theorem push_spec : Implements pushProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`pushq %rdi`) is outside the integer profile: `pushq` accesses memory and moves `rsp`
-/
#guard_msgs in
@[asm_extern push_spec] def pushId := id_prototype

def popProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  popq %rax
  ret⸩

theorem pop_spec : Implements popProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`popq %rax`) is outside the integer profile: `popq` accesses memory and moves `rsp`
-/
#guard_msgs in
@[asm_extern pop_spec] def popId := id_prototype

-- No calls: routines are leaf routines.
def callProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  call f
  ret⸩

theorem call_spec : Implements callProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`call f`) is outside the integer profile: `call` is not supported: routines must be leaf routines
-/
#guard_msgs in
@[asm_extern call_spec] def callId := id_prototype

-- No indirect jumps.
def jmpRegProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jmp %rax
  ret⸩

theorem jmpReg_spec : Implements jmpRegProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`jmp %rax`) is outside the integer profile: indirect jumps are not supported (only `jmp label`)
-/
#guard_msgs in
@[asm_extern jmpReg_spec] def jmpRegId := id_prototype

-- String instructions access memory.
def movsProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movsq
  ret⸩

theorem movs_spec : Implements movsProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`movsq`) is outside the integer profile: string instructions access memory
-/
#guard_msgs in
@[asm_extern movs_spec] def movsId := id_prototype

def stosProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  rep stosb
  ret⸩

theorem stos_spec : Implements stosProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`rep stosb`) is outside the integer profile: string instructions access memory
-/
#guard_msgs in
@[asm_extern stos_spec] def stosId := id_prototype

-- `prefetch` has a memory operand.
def prefetchProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  prefetcht0 (%rdi)
  ret⸩

theorem prefetch_spec : Implements prefetchProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`prefetcht0 (%rdi)`) is outside the integer profile: `prefetch` has a memory operand
-/
#guard_msgs in
@[asm_extern prefetch_spec] def prefetchId := id_prototype

-- `xchg` is outside `int-v1`.
def xchgProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  xchgq %rax, %rcx
  ret⸩

theorem xchg_spec : Implements xchgProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`xchgq %rax, %rcx`) is outside the integer profile: `xchg` is not supported in the integer profile
-/
#guard_msgs in
@[asm_extern xchg_spec] def xchgId := id_prototype

-- `rsp` may be read, but not written.
def rspWriteProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addq $8, %rsp
  ret⸩

theorem rspWrite_spec : Implements rspWriteProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`addq $8, %rsp`) is outside the integer profile: `rsp` may not be written
-/
#guard_msgs in
@[asm_extern rspWrite_spec] def rspWriteId := id_prototype

-- A `%cl` count at 32 bits may be zero, and is admitted: both manuals have the destination written
-- (and zero-extended) at a zero count, as Kraken does (Q16, `AsmExternal.Access.Rows`). Every
-- family that takes a count is admitted at 32 bits with `%cl`.
def shlCl32Prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  shll %cl, %eax
  shrl %cl, %eax
  sarl %cl, %eax
  roll %cl, %eax
  rorl %cl, %eax
  rcll %cl, %eax
  rcrl %cl, %eax
  shldl %cl, %esi, %eax
  shrdl %cl, %esi, %eax
  ret⸩

theorem shlCl32_spec : Implements shlCl32Prog "f" id_prototype := by id_proof

#guard_msgs in
@[asm_extern shlCl32_spec] def shlCl32Id := id_prototype

-- `btc` is rejected: the AMD APM leaves ZF undefined after it, while Kraken keeps ZF.
def btcProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  btcq $5, %rax
  ret⸩

theorem btc_spec : Implements btcProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`btcq $5, %rax`) is outside the integer profile: `btc` is not supported in the integer profile (the AMD APM leaves ZF undefined after it, but Kraken keeps ZF)
-/
#guard_msgs in
@[asm_extern btc_spec] def btcId := id_prototype

-- The register-index form is rejected too.
def btcRegProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  btcw %si, %ax
  ret⸩

theorem btcReg_spec : Implements btcRegProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`btcw %si, %ax`) is outside the integer profile: `btc` is not supported in the integer profile (the AMD APM leaves ZF undefined after it, but Kraken keeps ZF)
-/
#guard_msgs in
@[asm_extern btcReg_spec] def btcRegId := id_prototype

-- An immediate count whose masked value is zero.
def shlMaskedProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  shlq $64, %rax
  ret⸩

theorem shlMasked_spec : Implements shlMaskedProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`shlq $64, %rax`) is outside the integer profile: shift count 64 is 0 after masking
-/
#guard_msgs in
@[asm_extern shlMasked_spec] def shlMaskedId := id_prototype

-- Instructions outside x86-64-v1.
def popcntProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  popcntq %rdi, %rax
  ret⸩

theorem popcnt_spec : Implements popcntProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`popcnt %rdi, %rax`) is outside the integer profile: `popcnt` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern popcnt_spec] def popcntId := id_prototype

def tzcntProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  tzcntq %rdi, %rax
  ret⸩

theorem tzcnt_spec : Implements tzcntProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`tzcnt %rdi, %rax`) is outside the integer profile: `tzcnt` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern tzcnt_spec] def tzcntId := id_prototype

def lzcntProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  lzcntq %rdi, %rax
  ret⸩

theorem lzcnt_spec : Implements lzcntProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`lzcnt %rdi, %rax`) is outside the integer profile: `lzcnt` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern lzcnt_spec] def lzcntId := id_prototype

def shlxProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  shlxq %rcx, %rdi, %rax
  ret⸩

theorem shlx_spec : Implements shlxProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`shlx %rcx, %rdi, %rax`) is outside the integer profile: `shlx` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern shlx_spec] def shlxId := id_prototype

def adcxProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  adcxq %rdi, %rax
  ret⸩

theorem adcx_spec : Implements adcxProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`adcx %rdi, %rax`) is outside the integer profile: `adcx` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern adcx_spec] def adcxId := id_prototype

-- `bsf`/`bsr` leave the destination of a zero input undefined in the SDM.
def bsfProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  bsfq %rdi, %rax
  ret⸩

theorem bsf_spec : Implements bsfProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`bsf %rdi, %rax`) is outside the integer profile: `bsf` is not supported (its result for a zero input is undefined in the SDM, but defined in Kraken)
-/
#guard_msgs in
@[asm_extern bsf_spec] def bsfId := id_prototype

-- Vector instructions.
def avxProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movups %xmm1, %xmm0
  ret⸩

theorem avx_spec : Implements avxProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`movups %xmm1, %xmm0`) is outside the integer profile: vector instructions are not in the integer profile
-/
#guard_msgs in
@[asm_extern avx_spec] def avxId := id_prototype

-- High-byte registers.
def highProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movb %ah, %al
  ret⸩

theorem high_spec : Implements highProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`movb %ah, %al`) is outside the integer profile: `%ah`, `%bh`, `%ch` and `%dh` are not supported
-/
#guard_msgs in
@[asm_extern high_spec] def highId := id_prototype

-- An immediate that does not fit its operand width.
def immRangeProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addb $300, %al
  ret⸩

theorem immRange_spec : Implements immRangeProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`addb $300, %al`) is outside the integer profile: immediate 300 does not fit in 8 bits
-/
#guard_msgs in
@[asm_extern immRange_spec] def immRangeId := id_prototype

-- Fixture 3a: an alignment directive inside the routine.
def alignProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  .align 16
  ret⸩

theorem align_spec : Implements alignProg "f" id_prototype := by id_proof

/--
error: asm_extern: alignment directives are not allowed inside a routine (directive 3, `.align 16`): GNU as may emit any number of padding bytes for them
-/
#guard_msgs in
@[asm_extern align_spec] def alignId := id_prototype

-- `std` would set the direction flag.
def stdProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  std
  ret⸩

theorem std_spec : Implements stdProg "f" id_prototype := by id_proof

/--
error: asm_extern: directive 3 (`std`) is outside the integer profile: `std` is not supported (the direction flag stays clear)
-/
#guard_msgs in
@[asm_extern std_spec] def stdId := id_prototype

end AsmExternalTests.Subset
