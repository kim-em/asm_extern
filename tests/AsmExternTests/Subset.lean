/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import AsmExtern

/-! # The profile, through the attribute

Each rejected program below runs `movq %rdi, %rax; ret` from its entry, so it has a clean proof that
it implements the identity, and reaches the subset check. The
offending directive comes after the first `ret`, where no execution reaches it: the subset is a
syntactic restriction on the whole literal, not only on the code a proof visits. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Subset

def id.prototype (x : UInt64) : UInt64 := x

/-- Proves `Implements p "f" id.prototype` for a program whose entry `f` runs
`movq %rdi, %rax; ret`, whatever follows (so also for a program outside the profile, which
`asm_exec` does not start on). -/
macro "id_proof" : tactic => `(tactic| (
  refine Implements.introConsts (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, id.prototype]))

/-! ## Accepted -/

def idProg : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩

theorem ident.spec : Implements idProg "f" id.prototype := by id_proof

@[asm_extern ident.spec] def ident := id.prototype

/-- A trailing label after the last `ret`, as clang emits (`.Lfunc_end0`). -/
def clangIdent.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
.Lfunc_end0:⸩

theorem clangIdent.spec : Implements clangIdent.prog "f" id.prototype := by id_proof

@[asm_extern clangIdent.spec] def clangIdent := id.prototype

/-- Labels named like macros that the C preprocessor predefines (`linux`, `unix`). The emitter
prints every label as `.L<sym>_<k>`, and the facet runs `as` without a preprocessor, so neither
name can turn into a number. `Main` runs it. -/
def cppIdent.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  jmp unix
linux:
  ret
unix:
  jmp linux
  ret⸩

theorem cppIdent.spec : Implements cppIdent.prog "f" id.prototype := by id_proof

@[asm_extern cppIdent.spec] def cppIdent := id.prototype

/-- Fixture 5: a program computed by structural recursion (`n` padding `nop`s after the `ret`). -/
def pad : Nat → Program
  | 0 => [.instr (.regular .W64 .W64 .ret)]
  | n + 1 => .instr (.regular .W64 .W64 (.nop 1)) :: pad n

def computedIdent.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret⸩ ++ pad 3

theorem computedIdent.spec : Implements computedIdent.prog "f" id.prototype := by id_proof

@[asm_extern computedIdent.spec] def computedIdent := id.prototype

-- The certificate is about the literal, not about `computedIdent.prog`.
/--
info: AsmExternTests.Subset.computedIdent._asm_verified :
  Certified
    (⸨prog|
      f:
      movq %rdi, %rax
      ret
      nop
      nop
      nop
      ret⸩)
    "f" computedIdent 0 0
-/
#guard_msgs in
#check computedIdent._asm_verified

-- Every accepted declaration's certificate yields a run of the model.
example (ra : Int64) := Certified.exists_run ident._asm_verified ra
example (ra : Int64) := Certified.exists_run clangIdent._asm_verified ra
example (ra : Int64) := Certified.exists_run computedIdent._asm_verified ra

/--
info: 'AsmExternTests.Subset.computedIdent._asm_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms computedIdent._asm_verified

/-! ## Rejected: programs with no well-formed layout, or that are not closed -/

/-- Fixture 2a: a duplicated label. There is no well-formed layout, so `Implements` holds for
every function. -/
def dupIdent.prog : Program := ⸨prog|
f:
f:
  ret⸩

def plus7 (x : UInt64) : UInt64 := x + 7

theorem dupIdent.spec : Implements dupIdent.prog "f" plus7 :=
  Implements.intro (spec := by intro L _ _; exact absurd L.unique_labels (by decide))

/--
error: asm_extern: the program is outside the profile: label `f` is defined more than once
-/
#guard_msgs in
@[asm_extern dupIdent.spec] def dupIdent := plus7

/-- Fixture 2b: a jump to a label the program does not define. -/
def openIdent.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jmp memcpy
  ret⸩

theorem openIdent.spec : Implements openIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: the program refers to label `memcpy`, which it does not define
-/
#guard_msgs in
@[asm_extern openIdent.spec] def openIdent := id.prototype

/-! ## Rejected: labels that are not assembler identifiers -/

/-- Label injection. The label before `ret` contains a line break, so printing it verbatim would
put an extra `incq %rax` into the assembler source: in the model this routine is the identity, but
the printed source would return `x + 1`. -/
def injectIdent.prog : Program :=
  [.label "f", .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64))))),
   .label "g:\n\tincq %rax\nh", .instr (.regular .W64 .W64 .ret)]

theorem injectIdent.spec : Implements injectIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: label `g:??incq %rax?h` is not of the form [A-Za-z_][A-Za-z0-9_]* or .L[A-Za-z0-9_]+
-/
#guard_msgs in
@[asm_extern injectIdent.spec] def injectIdent := id.prototype

/-- The same, for the entry label (which is also printed in `.set`). -/
def injectEntryIdent.prog : Program :=
  [.label "f;nop", .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64))))),
   .instr (.regular .W64 .W64 .ret)]

theorem injectEntryIdent.spec : Implements injectEntryIdent.prog "f;nop" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: label `f;nop` is not of the form [A-Za-z_][A-Za-z0-9_]* or .L[A-Za-z0-9_]+
-/
#guard_msgs in
@[asm_extern injectEntryIdent.spec] def injectEntryIdent := id.prototype

-- The subset itself rejects them, in the kernel.
example : Profile.admits injectIdent.prog "f" [] = false := by decide +kernel
example : Profile.admits injectEntryIdent.prog "f;nop" [] = false := by decide +kernel
example : Profile.labelOk ".LBB0_1" = true := by decide +kernel
example : Profile.labelOk "_f9" = true := by decide +kernel
example : Profile.labelOk "." = false := by decide +kernel
example : Profile.labelOk ".L" = false := by decide +kernel
example : Profile.labelOk "1" = false := by decide +kernel
example : Profile.labelOk ".text" = false := by decide +kernel
example : Profile.labelOk "f$" = false := by decide +kernel

/-! ## Rejected: control flow -/

/-- The entry label must be the first directive. -/
def entryIdent.prog : Program := ⸨prog|
g:
  ret
f:
  movq %rdi, %rax
  ret⸩

theorem entryIdent.spec : Implements entryIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: the entry label `f` must be the first directive of the program
-/
#guard_msgs in
@[asm_extern entryIdent.spec] def entryIdent := id.prototype

/-- The last instruction must be `ret`. -/
def lastIdent.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  nop⸩

theorem lastIdent.spec : Implements lastIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: the program must end in `ret`
-/
#guard_msgs in
@[asm_extern lastIdent.spec] def lastIdent := id.prototype

/-- A jump to a label after the last instruction falls off the end of the routine. -/
def fallIdent.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jne .Lend
  ret
.Lend:⸩

theorem fallIdent.spec : Implements fallIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: label `.Lend` follows the last instruction, so jumping to it falls off the end of the routine
-/
#guard_msgs in
@[asm_extern fallIdent.spec] def fallIdent := id.prototype

/-- Data directives. -/
def dataIdent.prog : Program := idProg ++ ([.byteArray ⟨#[1, 2]⟩, .instr (.regular .W64 .W64 .ret)] : Program)

theorem dataIdent.spec : Implements dataIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: data must follow the last instruction (the routine's constants)
-/
#guard_msgs in
@[asm_extern dataIdent.spec] def dataIdent := id.prototype

def wordIdent.prog : Program := idProg ++ [.word 8 (.int64 0), .instr (.regular .W64 .W64 .ret)]

theorem wordIdent.spec : Implements wordIdent.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `word` directives are not supported (constants are `byteArray` data after the last instruction)
-/
#guard_msgs in
@[asm_extern wordIdent.spec] def wordIdent := id.prototype

/-! ## Rejected: instructions and operands -/

-- A store outside the stack reservation.
def memId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movq %rax, (%rdi)
  ret⸩

theorem memId.spec : Implements memId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: memory destinations are not allowed
-/
#guard_msgs in
@[asm_extern memId.spec] def memId := id.prototype

-- `push` and `pop` move `rsp`: with no stack budget, `push` has no room, and `pop` would move `rsp`
-- above the entry `rsp`.
def pushId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  pushq %rdi
  ret⸩

theorem pushId.spec : Implements pushId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `rsp` moves to 8 bytes below the entry `rsp`, past the stack budget of 0 bytes
-/
#guard_msgs in
@[asm_extern pushId.spec] def pushId := id.prototype

def popId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  popq %rax
  ret⸩

theorem popId.spec : Implements popId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `rsp` moves 8 bytes above the entry `rsp`
-/
#guard_msgs in
@[asm_extern popId.spec] def popId := id.prototype

-- No calls: routines are leaf routines.
def callId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  call f
  ret⸩

theorem callId.spec : Implements callId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `call` is not allowed (leaf routines only)
-/
#guard_msgs in
@[asm_extern callId.spec] def callId := id.prototype

-- No indirect jumps.
def jmpRegId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  jmp %rax
  ret⸩

theorem jmpRegId.spec : Implements jmpRegId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: indirect jumps are not allowed
-/
#guard_msgs in
@[asm_extern jmpRegId.spec] def jmpRegId := id.prototype

-- String instructions access memory.
def movsId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movsq
  ret⸩

theorem movsId.spec : Implements movsId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `movs` accesses memory
-/
#guard_msgs in
@[asm_extern movsId.spec] def movsId := id.prototype

def stosId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  rep stosb
  ret⸩

theorem stosId.spec : Implements stosId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `stos` accesses memory
-/
#guard_msgs in
@[asm_extern stosId.spec] def stosId := id.prototype

-- `prefetch` has a memory operand.
def prefetchId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  prefetcht0 (%rdi)
  ret⸩

theorem prefetchId.spec : Implements prefetchId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `prefetch` accesses memory
-/
#guard_msgs in
@[asm_extern prefetchId.spec] def prefetchId := id.prototype

-- `xchg` is not supported.
def xchgId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  xchgq %rax, %rcx
  ret⸩

theorem xchgId.spec : Implements xchgId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `xchg` is not supported (its encoding does not determine its operand order)
-/
#guard_msgs in
@[asm_extern xchgId.spec] def xchgId := id.prototype

-- `rsp` may be read, and moved only by `push`, `pop`, and `sub` and `add` of an immediate.
def rspWriteId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movq %rdi, %rsp
  ret⸩

theorem rspWriteId.spec : Implements rspWriteId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `rsp` may not be written
-/
#guard_msgs in
@[asm_extern rspWriteId.spec] def rspWriteId := id.prototype

-- A `%cl` count at 32 bits may be zero, and is admitted: both manuals have the destination written
-- (and zero-extended) at a zero count, as Kraken does (Q16, `AsmExtern.Access.Rows`). Every
-- family that takes a count is admitted at 32 bits with `%cl`.
def shlCl32Id.prog : Program := ⸨prog|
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

theorem shlCl32Id.spec : Implements shlCl32Id.prog "f" id.prototype := by id_proof

#guard_msgs in
@[asm_extern shlCl32Id.spec] def shlCl32Id := id.prototype

-- `btc` is rejected: the AMD APM leaves ZF undefined after it, while Kraken keeps ZF.
def btcId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  btcq $5, %rax
  ret⸩

theorem btcId.spec : Implements btcId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `btc` is not supported (the AMD APM leaves ZF undefined after it, but Kraken keeps ZF)
-/
#guard_msgs in
@[asm_extern btcId.spec] def btcId := id.prototype

-- The register-index form is rejected too.
def btcRegId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  btcw %si, %ax
  ret⸩

theorem btcRegId.spec : Implements btcRegId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `btc` is not supported (the AMD APM leaves ZF undefined after it, but Kraken keeps ZF)
-/
#guard_msgs in
@[asm_extern btcRegId.spec] def btcRegId := id.prototype

-- An immediate count whose masked value is zero.
def shlMaskedId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  shlq $64, %rax
  ret⸩

theorem shlMaskedId.spec : Implements shlMaskedId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: shift count 64 is 0 after masking
-/
#guard_msgs in
@[asm_extern shlMaskedId.spec] def shlMaskedId := id.prototype

-- Instructions outside x86-64-v1.
def popcntId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  popcntq %rdi, %rax
  ret⸩

theorem popcntId.spec : Implements popcntId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `popcnt` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern popcntId.spec] def popcntId := id.prototype

def tzcntId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  tzcntq %rdi, %rax
  ret⸩

theorem tzcntId.spec : Implements tzcntId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `tzcnt` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern tzcntId.spec] def tzcntId := id.prototype

def lzcntId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  lzcntq %rdi, %rax
  ret⸩

theorem lzcntId.spec : Implements lzcntId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `lzcnt` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern lzcntId.spec] def lzcntId := id.prototype

def shlxId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  shlxq %rcx, %rdi, %rax
  ret⸩

theorem shlxId.spec : Implements shlxId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `shlx` is not in the x86-64-v1 baseline
-/
#guard_msgs in
@[asm_extern shlxId.spec] def shlxId := id.prototype

-- The capability rows (`mulx`, `adcx`, `adox`) are admitted only with a capability set that
-- includes their feature, and the attribute checks with none (`tests/AsmExternTests/Caps.lean`).
def adcxId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  adcxq %rdi, %rax
  ret⸩

theorem adcxId.spec : Implements adcxId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `adcx` needs ADX, which is not in the routine's capability set (`@[asm_extern]` admits no capability yet: nothing keeps the routine off CPUs without it)
-/
#guard_msgs in
@[asm_extern adcxId.spec] def adcxId := id.prototype

def mulxId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  mulxq %rdi, %rax, %rcx
  ret⸩

theorem mulxId.spec : Implements mulxId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `mulx` needs BMI2, which is not in the routine's capability set (`@[asm_extern]` admits no capability yet: nothing keeps the routine off CPUs without it)
-/
#guard_msgs in
@[asm_extern mulxId.spec] def mulxId := id.prototype

-- `bsf` and `bsr` take a register source and a writable register destination.
def bsfMemId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  bsfq (%rdi), %rax
  ret⸩

theorem bsfMemId.spec : Implements bsfMemId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: memory operands are not allowed
-/
#guard_msgs in
@[asm_extern bsfMemId.spec] def bsfMemId := id.prototype

def bsrRspId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  bsrq %rdi, %rsp
  ret⸩

theorem bsrRspId.spec : Implements bsrRspId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `rsp` may not be written
-/
#guard_msgs in
@[asm_extern bsrRspId.spec] def bsrRspId := id.prototype

-- Vector instructions.
def avxId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movups %xmm1, %xmm0
  ret⸩

theorem avxId.spec : Implements avxId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `movups` is outside the profile (only the SSE/SSE2 scalar and bitwise rows, `movdqu`, `movdqa`, `pcmpeqb` and `pmovmskb` are admitted)
-/
#guard_msgs in
@[asm_extern avxId.spec] def avxId := id.prototype

-- High-byte registers.
def highId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  movb %ah, %al
  ret⸩

theorem highId.spec : Implements highId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `%ah`, `%bh`, `%ch` and `%dh` are not supported
-/
#guard_msgs in
@[asm_extern highId.spec] def highId := id.prototype

-- An immediate that does not fit its operand width.
def immRangeId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  addb $300, %al
  ret⸩

theorem immRangeId.spec : Implements immRangeId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: immediate 300 does not fit in 8 bits
-/
#guard_msgs in
@[asm_extern immRangeId.spec] def immRangeId := id.prototype

-- Fixture 3a: an alignment directive inside the routine.
def alignId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  .align 16
  ret⸩

theorem alignId.spec : Implements alignId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: alignment directives are not allowed inside a routine: GNU as may emit any number of padding bytes for them
-/
#guard_msgs in
@[asm_extern alignId.spec] def alignId := id.prototype

-- `std` would set the direction flag.
def stdId.prog : Program := ⸨prog|
f:
  movq %rdi, %rax
  ret
  std
  ret⸩

theorem stdId.spec : Implements stdId.prog "f" id.prototype := by id_proof

/--
error: asm_extern: the program is outside the profile: directive 3: `std` is not allowed
-/
#guard_msgs in
@[asm_extern stdId.spec] def stdId := id.prototype

end AsmExternTests.Subset
