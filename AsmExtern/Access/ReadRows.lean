/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Wide
public import AsmExtern.Access.Rows

/-!
# The float access rule, row by row

One `StepOKA` lemma per admitted row of `Profile` that is not an integer row: the SSE/SSE2
rows of `sseOp`, the integer load `mov` (`movLoad`), the integer rows with a memory source
(`aluLoad`) and `lea` of a tail label (`dataLabel`), each under exactly the operand premises that
the profile imposes. Each says: in a state whose memory holds the constants, if every successful
outcome of the instruction satisfies `Q`, then the instruction issues no write and no `nonmem`
effect, reads only what `ReadOK` allows (a constant `L(%rip)` reads constant bytes,
`load_const_eq`; an indexed address reads bytes of data memory, `load_inMem`), keeps `rsp` and data
memory, and continues at `next`. None of these rows transfers control, so `StepOKA` has no `jmp`
premise: in particular, the label of a constant operand or of a `lea` is never a successor.

## Citations (verified)

The integer rows that read data (`mov` and `lea`) are cited in `AsmExtern.Access.Rows`. The table
below covers the SSE/SSE2 rows of `sseOp`, and was checked, row by row, against these editions:

- **SDM**: the edition of `AsmExtern.Access.Rows` (325462-093US, September 2026), with the printed
  page numbers ("2B 4-24" is Volume 2B, page 4-24; "Vol. 1 4-17" is Volume 1, page 4-17).
- **APM 4**: AMD64 Architecture Programmer's Manual, Volume 4: 128-Bit, 256-Bit, and 512-Bit Media
  Instructions, publication 26568, revision 3.27, July 2026. Page numbers are the printed ones.
- **APM 1**: the edition of `AsmExtern.Access.Rows` (24592, revision 3.25, May 2026).

As for the integer table, the proofs in this file do not depend on it: it documents the
trusted-base row "the ISA documentation agrees with Kraken for the admitted rows". Kraken's model
of each row is `AvxOperation.interp` in `Kraken/X64/Semantics.lean` (at the pinned commit), with
the helpers it calls (`MachineData.movScalar`, `MachineData.sseScalar` and the `FloatWidth`
operations), and the "Kraken" column gives their lines. The values are hardwarefloat's (the package
`hardwarefloat` that Kraken requires): Kraken calls `X86Float.F32` and `X86Float.F64`
(`X86Float/API.lean`), which are defined as the specification in `X86Float/Spec/Ops.lean`. There
`add`, `sub`, `mul`, `div`, `sqrt`, `convert`, `ofInt` and `cvtt` are defined as IEEEFloat's
generic operations at `x86Policy` (`IEEEFloat.Spec.add x86Policy …` and the rest): their case
splits are in `IEEEFloat/Spec/Generic.lean`, the x86 choices (NaN propagation and conversion,
tininess after rounding, the denormal flag, no flushing, the integer indefinite value of an
invalid conversion to integer) are the fields of `x86Policy` in `X86Float/Policy.lean`, and a
finite result is rounded by the policy's `finite` in `IEEEFloat/Policy.lean`. `min`, `max` and
`Cmp.rflags` are defined in `X86Float/Spec/Ops.lean` itself, and `cmp`, `finite` and `toInt?` in
`IEEEFloat/Spec/Basic.lean`. The "hardwarefloat" column gives lines of `X86Float/Spec/Ops.lean`
(O), `IEEEFloat/Spec/Generic.lean` (G), `X86Float/Policy.lean` (P), `IEEEFloat/Policy.lean` (IP)
and `IEEEFloat/Spec/Basic.lean` (B).

What holds for every row:
- *Environment.* Kraken computes in the default environment: round to nearest even, all
  exceptions masked, no FTZ, no DAZ. That is assumption B14 of the call profile, and the results
  below are the manuals' results in that environment (masked responses: SDM Vol. 1 Table 11-1,
  11-14 to 11-15; APM 1 Table 4-15, pp. 226-227). Rounding to nearest even (SDM Vol. 1 §4.8.4,
  4-18 to 4-19; APM 1 Table 4-8, p. 130), division of a nonzero finite value by zero giving the
  signed infinity (SDM Vol. 1 §4.9.1.3, 4-22; APM 1 Table 4-15, p. 227) and overflow giving the
  signed infinity (SDM Vol. 1 §4.9.1.4, 4-22; APM 1 Table 4-15, p. 227) are hardwarefloat's
  `roundBits` and the infinity cases of each operation. The status flags of MXCSR are not modelled,
  and the guarantee says nothing about them.
- *Upper bits.* A legacy SSE instruction leaves bits 128 and up of the destination's ZMM register
  alone (SDM Vol. 1 §14.1.1, 14-1, and each entry's "128-bit Legacy SSE version" paragraph and
  pseudocode, `DEST[MAXVL-1:…] (Unmodified)`; APM 1 §4.2.1, "Handling of Upper Octword", p. 115,
  and each APM 4 entry's legacy paragraph). Kraken writes an xmm register with
  `MachineData.setAvxLegacyReg` (325-326), that is `RegZmms.setLegacy` (186-189), which replaces
  the low 128 bits of the 512-bit register (`BitVec.replaceLow`, 36-37). The last column says which
  of the low 128 bits each row writes.
- *RFLAGS.* Of these rows only `ucomis*` and `comis*` write RFLAGS (SDM Vol. 1 Table A-2, A-2,
  lists no other of them, and the MOVD/MOVQ and MOVQ entries say "Flags Affected: None"; APM 1
  §4.2.4, p. 118, and the APM 4 entries). Kraken changes `status` only in those rows, and never
  `df`.
- *NaNs.* For `add`, `sub`, `mul`, `div` and `sqrt` with a NaN operand, the result is the first NaN
  operand, in the order destination then source, quieted by setting the most significant fraction
  bit; an invalid operation without a NaN operand gives the default NaN (sign 1, quiet bit, zero
  payload: `0xffc00000`, `0xfff8000000000000`) (SDM Vol. 1 §4.8.3.5 and Table 4-8, 4-17, §4.8.3.7
  and Table 4-3, 4-5, and Table 11-1; APM 1 Table 4-5, p. 128, "Value of operand 1" for two NaNs,
  and Table 4-7, p. 130). hardwarefloat: `NaN.propagate` and `NaN.invalid`
  (`X86Float/Spec/NaN.lean`, 58-64), applied first by each operation.
- *Memory operands.* A memory source of an `ss` row is 4 bytes and of an `sd` row 8 bytes, as
  Kraken reads it (`AvxRegOrMem.interpScalar`, 858-862; `MachineData.movScalar`, 843-853); `movd`
  and `movq` from memory read 4 and 8 bytes. These scalar forms are in the SDM's exception classes 3
  and 5 (2A Table 2-15, 2-23; Tables 2-20 and 2-22, 2-28 and 2-30), which impose no alignment: an
  unaligned access raises `#AC` only with alignment checking on, which B15 rules out; the APM 4
  exception tables say the same. `#GP`, `#SS` and `#PF` are out of scope as in the integer table:
  the access rule shows that each read lies in the constants or the stack, which B6 and B16 make
  readable.

| Row | SDM | APM 4 | Kraken | hardwarefloat | What the entries fix, for the admitted forms |
|---|---|---|---|---|---|
| `movss`, `movsd` | MOVSS 2B 4-117 to 4-119; MOVSD 2B 4-104 to 4-106 | MOVSS pp. 342-344; MOVSD pp. 332-335 | 843-853, 1016 | — | register to register: bits 31:0 (63:0) replaced, bits 127:32 (127:64) kept. From memory: the 4 (8) bytes zero-extended to 128 bits. To memory (a stack slot): bits 31:0 (63:0) stored, 4 (8) bytes |
| `movaps`, `movapd` | MOVAPS 2B 4-41 to 4-44; MOVAPD 2B 4-37 to 4-40 | MOVAPS pp. 284-286; MOVAPD pp. 281-283 | 257-266, 316, 932-934 | — | into a register, from a register or a 16-byte constant: bits 127:0 copied. A memory operand must be 16-byte aligned or the instruction raises `#GP` (SDM 2B 4-37 and 4-41; class 1, 2A Table 2-18, 2-26; APM 4 pp. 283 and 286; APM 1 §4.3.2, pp. 120-121, which also says MOVAPS and MOVAPD fault whatever MXCSR.MM is). Kraken checks the alignment (`MachineData.loadAvx` with `checkAlign`), and the profile admits only a constant at an offset that is a multiple of 16 (`alignedConstOk`), which is aligned in every layout the statement quantifies over (`ConstsAligned`) |
| `movq` (xmm to xmm) | MOVQ 2B 4-99 to 4-101 | MOVQ pp. 330-331 | 1015 | — | bits 63:0 copied, bits 127:64 cleared (SDM description and pseudocode, 2B 4-99 to 4-100; APM 4 p. 330, "zero-extended to 128 bits") |
| `movd`, `movq` (into xmm) | MOVD/MOVQ 2B 4-54 to 4-57 | MOVD pp. 287-289; MOVQ pp. 330-331 | 1013 | — | the 32 or 64 bits, from a register or memory, zero-extended to 128 bits (2B 4-55 to 4-56) |
| `movd`, `movq` (out of xmm) | MOVD/MOVQ 2B 4-54 to 4-57 | MOVD pp. 287-289; MOVQ pp. 330-331 | 1014 | — | bits 31:0 or 63:0 into the register; a 32-bit destination is zero-extended to 64 bits, as in the integer table |
| `addss`, `subss`, `mulss`, `divss`, and the `sd` forms | ADDSS 2A 3-24 to 3-25; ADDSD 2A 3-22 to 3-23; SUBSS 2B 4-695 to 4-696; SUBSD 2B 4-693 to 4-694; MULSS 2B 4-150 to 4-151; MULSD 2B 4-148 to 4-149; DIVSS 2A 3-275 to 3-276; DIVSD 2A 3-273 to 3-274 | ADDSS pp. 35-38; ADDSD pp. 31-34; SUBSS pp. 789-790; SUBSD pp. 787-788; MULSS pp. 365-367; MULSD pp. 362-364; DIVSS pp. 161-163; DIVSD pp. 158-160 | 867-872, 881-888, 1018-1021 | O 62-76; G 95-154; P 45-60 | `DEST := DEST op SRC` in bits 31:0 (63:0), the destination being the first operand; bits 127:32 (127:64) kept. Default NaN for `∞ - ∞` (`add` of opposite infinities, `sub` of like ones), `0 × ∞`, `0 / 0` and `∞ / ∞` (SDM Vol. 1 Table 11-1; APM 1 Table 4-12, p. 221) |
| `sqrtss`, `sqrtsd` | SQRTSS 2B 4-669 to 4-670; SQRTSD 2B 4-667 to 4-668 | SQRTSS pp. 776-778; SQRTSD pp. 773-775 | 889-890, 1022 | O 77-79; G 85-91, 156-169; P 45-60 | the square root of the source in bits 31:0 (63:0) (the destination's old low bits are not read), bits 127:32 (127:64) kept. `√±0 = ±0`, `√+∞ = +∞`; a nonzero negative source or `-∞` gives the default NaN (SDM Vol. 1 Table 11-1; APM 1 Table 4-12, p. 221; APM 4 p. 776); a NaN source is returned quieted |
| `minss`, `maxss`, `minsd`, `maxsd` | MINSS 2B 4-24 to 4-25; MAXSS 2B 4-13 to 4-14; MINSD 2B 4-22 to 4-23; MAXSD 2B 4-11 to 4-12 | MINSS pp. 278-280; MAXSS pp. 264-266; MINSD pp. 275-277; MAXSD pp. 261-263 | 891-894, 1023-1024 | B 110-122; O 125-135 | `MIN(SRC1, SRC2)` is `SRC1` if `SRC1 < SRC2` and `SRC2` otherwise (`>` for `MAX`), with `SRC1` the destination: so when both are zeros of either sign, or either is a NaN, the source operand is returned, unchanged, a signalling NaN included (SDM description and pseudocode, 2B 4-24 to 4-25 and so on; APM 4 p. 278 and so on, "the second source operand is written to the destination"; SDM Vol. 1 Table 11-1, APM 1 Table 4-15, p. 226). Bits 127:32 (127:64) kept |
| `cvtss2sd` | CVTSS2SD 2A 3-240 to 3-241 | CVTSS2SD pp. 134-136 | 895-897, 1025 | O 139-143; G 196-209; P 45-60 | exact. A NaN keeps its sign, its fraction gets 29 zero bits appended, and its quiet bit is set (SDM Vol. 1 Table D-11, D-8; see the note below for the APM). Bits 127:64 kept |
| `cvtsd2ss` | CVTSD2SS 2A 3-234 to 3-235 | CVTSD2SS pp. 124-126 | 895-897, 1025 | O 139-143; G 196-209; P 45-60 | rounded to nearest even, overflowing to the signed infinity. A NaN keeps its sign, loses the 29 low fraction bits, and has its quiet bit set (SDM Vol. 1 Table D-12, D-8; see the note below for the APM). Bits 127:32 kept |
| `ucomiss`, `comiss`, `ucomisd`, `comisd` | UCOMISS 2B 4-735 to 4-736; COMISS 2A 3-201 to 3-202; UCOMISD 2B 4-733 to 4-734; COMISD 2A 3-199 to 3-200 | UCOMISS pp. 793-794; COMISS pp. 100-102; UCOMISD pp. 791-792; COMISD pp. 97-99 | 874-876, 898-900, 1026-1028 | B 110-122; O 20-26 | ZF, PF, CF := 111 if unordered (either operand a NaN), 000 if the first operand is greater, 001 if less, 100 if equal (`-0 = +0`); OF, SF, AF := 0; no register written. The `u` and plain forms differ only in which NaNs raise invalid, an MXCSR status flag |
| `cvtsi2ss`, `cvtsi2sd` | CVTSI2SS 2A 3-238 to 3-239; CVTSI2SD 2A 3-236 to 3-237 | CVTSI2SS pp. 131-133; CVTSI2SD pp. 127-130 | 901-904, 910-915, 1029-1030 | O 145-147; G 229-230; IP 214-217 | the signed 32-bit register, or with REX.W the 64-bit one, converted, rounded to nearest even (exact for `cvtsi2sd` from 32 bits). Bits 31:0 (63:0) written, bits 127:32 (127:64) kept |
| `cvttss2si`, `cvttsd2si` | CVTTSS2SI 2A 3-255 to 3-256; CVTTSD2SI 2A 3-253 to 3-254 | CVTTSS2SI pp. 149-151; CVTTSD2SI pp. 146-148 | 905-908, 917-922, 1031-1032 | O 149-153; G 79, 232-240; B 124-133; P 59 | truncation toward zero into the 32-bit register, or with REX.W the 64-bit one; a NaN, an infinity, or a truncated value outside the signed range of the destination gives the integer indefinite `0x80000000` or `0x8000000000000000` (SDM entries; SDM Vol. 1 Table 11-1, 11-15, for the NaN and infinity cases; APM 4 pp. 146 and 149; APM 1 Table 4-15, p. 227). `cvttss2si` reads 4 bytes at both widths. A 32-bit destination is zero-extended to 64 bits |

**Note: the NaN encodings of `cvtss2sd` and `cvtsd2ss`.** The SDM fixes them bit for bit (Vol. 1
Tables D-11 and D-12, D-8), and Kraken follows it. The APM says only that a QNaN source gives "the
value of the QNaN" and an SNaN source that value converted to a QNaN by setting the most
significant fraction bit (APM 1 Table 4-5, p. 128; Table 4-15, p. 226; §4.7.2.1, p. 190; APM 4
pp. 124 and 134), and does not say how the fraction is carried between the two formats. This is
read as the same sign and fraction, aligned at the most significant bit, which is the SDM's
encoding, so the row is kept. The AMD side of the row rests on this reading, which is tested: the
raw-NaN harness (`tests/floats/rawnan.c`) runs both instructions (`AsmExternTests.FloatConvert`)
on NaNs of both signs, quiet and signalling, with payloads in the top, bottom and dropped fraction
bits, and checks the results bit for bit against Tables D-11 and D-12 on the machine that runs it.

**Errata in the manuals that affect no row.**
- The SDM's MINSS entry sends its legacy form to the Type 2 exception class (2B 4-25), whose
  `#GP` row requires 16-byte alignment of a legacy SSE memory operand (2A Table 2-19, 2-27), while
  Table 2-15 (2A 2-23) lists MINSS in class 3, with MINSD, MAXSS and MAXSD, whose entries say so.
  The APM's MINSS entry has no alignment `#GP` (p. 279). Kraken, with no alignment check, agrees
  with Table 2-15 and the APM.
- The APM's CVTTSS2SI encoding table gives the REX.W form as `CVTTSS2SI reg64, xmm1/mem64`
  (p. 150), while its description (p. 149), its EVEX rows and the SDM (2A 3-255) read a 32-bit
  memory operand. Kraken reads 4 bytes.
- The APM's SUBSD description says the first operand is subtracted from the second (p. 787); its
  encoding table, and the SDM (2B 4-693), say `xmm1 - xmm2/mem64`, which is Kraken's order. The
  APM's legacy ADDSS, ADDSD, MULSS, MULSD and SUBSD paragraphs call the memory operand 128-bit;
  their encoding tables say `mem32` or `mem64`.

The packed SSE2 rows below were checked against the same editions of the SDM and APM 4. The Kraken
column gives the lines of `AvxOperation.interp` in
`Kraken/X64/Semantics.lean` (at the pinned commit), and of the helpers in `Semantics.lean` and
`SIMD.lean`. In each entry the legacy SSE form leaves bits 255:128 of the destination's ymm or zmm
register unchanged, which Kraken's `setAvxLegacy` models.

| Row | SDM | APM 4 | Kraken | What the entries fix, for the admitted forms |
|---|---|---|---|---|
| `movdqu` | MOVDQU, 2B 4-64 to 4-71 | MOVDQU pp. 297-301 | 951; `MachineData.loadAvx` 257-266 | 16 bytes from an xmm register or memory, with no alignment requirement; no flags |
| `movdqa` | MOVDQA, 2B 4-59 to 4-63 | MOVDQA pp. 293-296 | 952-954 | 16 bytes from an xmm register or from a 16-byte aligned constant: a memory operand that is not 16-byte aligned faults (`#GP`), which Kraken models (`gp_unaligned`); no flags |
| `pcmpeqb` | PCMPEQB, 2B 4-245 to 4-250 | PCMPEQB pp. 439-441 | 996-999; `BitVec.cmpeqBytes` in `SIMD.lean` 151-152 | a source in an xmm register or a 16-byte aligned constant (Kraken checks the alignment of a memory source, as the SDM's Type 4 exceptions require of the legacy form): each byte of the destination is FFh if it equals the source's byte and 00h otherwise; no flags |
| `pmovmskb` | PMOVMSKB, 2B 4-350 to 4-351 | PMOVMSKB pp. 561-562 | 1001; `BitVec.byteMask` in `SIMD.lean` 155-156 | a 32-bit destination only: bit `i` is the most significant bit of byte `i` of the source, bits 31:16 are zero (SDM pseudocode `r32[31:16] := ZERO_FILL`; APM 4: "a zero-extended mask"), and in 64-bit mode bits 63:32 are cleared as for every 32-bit result; no flags |
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile

/-- The read-rule form of a row that never jumps and does not write: in a state
meeting `Env` (the constants of the tail `t` at `base`, `rsp` the entry `rsp` `r`, and the
reservation of `S` bytes and the `K` stack argument words in memory), if the instruction's tree
satisfies `Effects.All Q`, and each call of `next` with `rsp` and data memory unchanged that
satisfies `Effects.All Q` is `SafeR P`, then so is the instruction's tree. `G` is the side
condition under which indexed reads are allowed (the program has one), required only of an
instruction that reads through an indexed address. -/
def StepOKA [Labels] (t : Program) (base : BitVec 64) (G : Prop) (r : BitVec 64) (S K : Nat)
    (f : Frame) (i : Instr) : Prop :=
  ConstsOK t base → (instrIndexed i = true → G) →
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P Q : MachineState → Prop),
    Env t base r S K f s →
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (next s')) →
    (i.interp s p next jmp).All Q →
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (i.interp s p next jmp)

/-- The form of a stack store in frame `f`: in a state whose `rsp` is `r - f.depth` (`r` the entry
`rsp`) and whose memory holds the stack, if each call of `next` with `rsp` unchanged and memory
changed only inside the reservation (`Keep`) is `SafeA P` (for any read rule `ok`, writes inside
the reservation above `r - writeLo f`), then so is the instruction's tree. -/
def StepOKW [Labels] (r : BitVec 64) (S K : Nat) (f : Frame) (i : Instr) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (ok : Std.Rco Kraken.AddressBound → Prop)
    (P Q : MachineState → Prop),
    S ≤ maxStack → s.regs.rsp.toBitVec = r - .ofNat 64 f.depth → HasStack r S K s.dmem →
    (∀ s', s'.regs.rsp = s.regs.rsp → Keep r S s.dmem s'.dmem → (next s').All Q →
      SafeA ok (InResAbove r S (writeLo f)) P (next s')) →
    (i.interp s p next jmp).All Q →
    SafeA ok (InResAbove r S (writeLo f)) P (i.interp s p next jmp)

/-- The closed tree of a `StepOKA` instruction: only `ReadOKS` reads, and every successful leaf
satisfies `Q`, keeps `rsp` and data memory, and is at the next instruction. -/
theorem StepOKA.safe_tree [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {S K : Nat} {f : Frame} {i : Instr}
    (h : StepOKA t base G r S K f i) (hC : ConstsOK t base) (hG : instrIndexed i = true → G)
    (s : MachineData) (p : Std.Rco Int64) (hs : Env t base r S K f s)
    (Q : MachineState → Prop) (hall : (Profile.tree i s p).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f)
      (fun st => Q st ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧ st.pc = p.upper)
      (Profile.tree i s p) :=
  h hC hG s p _ _ _ Q hs (fun _ h1 h2 hq => ⟨hq, h1, h2, rfl⟩) hall

/-- The closed tree of a `StepOKW` instruction: writes only inside the reservation, and every
successful leaf satisfies `Q`, keeps `rsp`, changes memory only inside the reservation, and is at
the next instruction. -/
theorem StepOKW.safe_tree [Labels] {r : BitVec 64} {S K : Nat} {f : Frame} {i : Instr}
    (h : StepOKW r S K f i) (ok : Std.Rco Kraken.AddressBound → Prop) (hS : S ≤ maxStack)
    (s : MachineData) (p : Std.Rco Int64) (hr : s.regs.rsp.toBitVec = r - .ofNat 64 f.depth)
    (hs : HasStack r S K s.dmem) (Q : MachineState → Prop)
    (hall : (Profile.tree i s p).All Q) :
    SafeA ok (InResAbove r S (writeLo f))
      (fun st => Q st ∧ st.data.regs.rsp = s.regs.rsp ∧ Keep r S s.dmem st.data.dmem ∧
        st.pc = p.upper)
      (Profile.tree i s p) :=
  h s p _ _ ok _ Q hS hr hs (fun _ h1 h2 hq => ⟨hq, h1, h2, rfl⟩) hall

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64} {S K : Nat}
  {f : Frame}

/-- The source of a scalar row: an xmm register, a constant or an indexed load. -/
theorem interpScalar_ok (hC : ConstsOK t base) {fw : FloatWidth} {src : AvxRegOrMem .W128}
    (hsrc : xsrc t S K f fw.toWidth.bytes src = true) (hG : xIdx src = true → G) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64)
    (ret : fw.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src fw s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@AvxRegOrMem.interpScalar _ ⟨.W64⟩ src fw s p ret) := by
  cases src with
  | avx r => exact hret _ hall
  | mem a => exact memOkS_load hC hsrc hG s hs p ret P Q hret hall

/-- A general-purpose source: a readable register, a constant or an indexed load. -/
theorem gsrcC_ok (hC : ConstsOK t base) {w : Width} {src : RegOrMem w}
    (hsrc : gsrcC t S K f src = true) (hG : gIdx src = true → G) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _ hall
  | mem a => exact memOkS_load hC hsrc hG s hs p ret P Q hret hall

/-- A general-purpose source: a readable register. -/
theorem gsrc_ok {w : Width} {src : RegOrMem w} (hsrc : gsrc src = true) (s : MachineData)
    (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (@RegOrMem.interp w _ ⟨.W64⟩ src s p ret) := by
  cases src with
  | reg r => exact hret _ hall
  | mem a => simp [gsrc] at hsrc

end

/-! ### The rows -/

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64} {S K : Nat}
  {f : Frame}

/-- A scalar-arithmetic row (`sseScalar`), or a comparison (`interpScalar`): the source is read
once, then `next`. -/
local macro "scalar_row" : tactic => `(tactic| (
  intro hC hG s p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, MachineData.sseScalar, safeR_exec,
    Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok hC (by assumption) hG s hs p _ P Q
    (fun _ h => hn _ rfl rfl h) hall))

theorem stepOKA_adds {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.adds fw d s)) := by scalar_row

theorem stepOKA_subs {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.subs fw d s)) := by scalar_row

theorem stepOKA_muls {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.muls fw d s)) := by scalar_row

theorem stepOKA_divs {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.divs fw d s)) := by scalar_row

theorem stepOKA_sqrts {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.sqrts fw d s)) := by scalar_row

theorem stepOKA_mins {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.mins fw d s)) := by scalar_row

theorem stepOKA_maxs {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.maxs fw d s)) := by scalar_row

theorem stepOKA_cvts2s {fw d s} (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvts2s fw d s)) := by scalar_row

theorem stepOKA_ucomis {fw a b} (h : xsrc t S K f fw.toWidth.bytes b = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.ucomis fw a b)) := by scalar_row

theorem stepOKA_comis {fw a b} (h : xsrc t S K f fw.toWidth.bytes b = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.comis fw a b)) := by scalar_row

theorem stepOKA_cvtts2si {fw n d s} (hd : Profile.wr d = true)
    (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvtts2si fw n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact interpScalar_ok hC h hG s0 hs p _ P Q (fun _ =>
    hn _ (Profile.setReg_rsp _ _ hd _) rfl) hall

/-- `movss`/`movsd` into an xmm register, from an xmm register, a constant or an indexed load. -/
theorem movScalar_ok (hC : ConstsOK t base) {fw : FloatWidth} {d : AvxDst .W128}
    {src : AvxRegOrMem .W128} (hd : xdst d = true) (hsrc : xsrc t S K f fw.toWidth.bytes src = true)
    (hG : xIdx src = true → G) (s : MachineData) (hs : Env t base r S K f s)
    (p : Std.Rco Int64) (next : MachineData → Effects) (P Q : MachineState → Prop)
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (next s'))
    (hall : (@MachineData.movScalar _ ⟨.W64⟩ s fw d src p next).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@MachineData.movScalar _ ⟨.W64⟩ s fw d src p next) := by
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases src with
    | avx r => exact hn _ rfl rfl hall
    | mem a =>
      simp only [MachineData.movScalar] at hall ⊢
      exact memOkS_load hC hsrc hG s hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

theorem stepOKA_movScalar {fw d s} (hd : xdst d = true)
    (h : xsrc t S K f fw.toWidth.bytes s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movScalar fw d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_ok hC hd h hG s0 hs p next P Q hn hall

/-- An aligned 16-byte source (`xsrcA`) of `movaps`, `movapd`, `movdqa` or `pcmpeqb`: an xmm
register, or a 16-byte constant at an offset that is a multiple of 16. The load checks the
alignment of its address: a misaligned one faults (`gp_unaligned`, which ends the run), and an
aligned one is one read of `[L, L + 16)`, inside the constants, with the state unchanged. -/
theorem alignedSrc_ok (hC : ConstsOK t base) {src : AvxRegOrMem .W128}
    (hsrc : xsrcA t 16 src = true) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64) (k : BitVec 128 → MachineData → Effects)
    (P Q : MachineState → Prop)
    (hk : ∀ v, (k v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (k v s))
    (hall : (@AvxRegOrMem.interp _ _ ⟨.W64⟩ src s p k true).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@AvxRegOrMem.interp _ _ ⟨.W64⟩ src s p k true) := by
  cases src with
  | avx r =>
    simp only [AvxRegOrMem.interp] at hall ⊢
    exact hk _ hall
  | mem a =>
    simp only [xsrcA, alignedConstOk] at hsrc
    split at hsrc
    · rename_i l
      split at hsrc
      · rename_i o ho
        have hk' : o + 16 ≤ dataSize t := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc; exact hsrc.1
        have haddr : ((@AddrExpr.interp _ ⟨.W64⟩
            ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩
            s.regs p).zeroExtend 64 : BitVec 64) = base + .ofNat 64 o := by
          rw [← hC.1 l o ho]
          simp only [AddrExpr.interp, ConstExpr.interp!, Width.bits, BitVec.setWidth_eq,
            Int.add_zero]
          rw [BitVec.ofInt_add, ofInt_toInt64, ofInt_toInt64, Int64.toBitVec_sub,
            BitVec.add_comm]
          exact BitVec.sub_add_cancel ..
        simp only [AvxRegOrMem.interp, MachineData.loadAvx, AvxWidth.bytes, haddr] at hall ⊢
        split
        · trivial
        · rename_i hal
          simp only [hal, Bool.false_eq_true, ↓reduceIte] at hall
          obtain ⟨R, hR⟩ := hasConsts_sub hs.consts hC.2 o 16 hk'
          rw [Mem.loadInt_sep _ _ 16 R _ hR (by simp [dataSize] at hk' ⊢; lia) (by decide)]
            at hall ⊢
          rw [Kraken.Effects.All_require_read_access] at hall
          refine safeR_require_access_of _ _ (fun sp hsp => .inl (.inl fun x h1 h2 => ?_)) _
            (hk _ hall)
          obtain ⟨i, hi, rfl⟩ := hsp x h1 h2
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)] at hi
          have hb := base.isLt
          have hn := hC.2
          refine ⟨o + i, by lia, ?_⟩
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
      · simp at hsrc
    · simp at hsrc

/-- `movaps`/`movapd`/`movdqa` into an xmm register, from an aligned source (`alignedSrc_ok`). -/
theorem movAligned_ok (hC : ConstsOK t base) {d : AvxDst .W128} {src : AvxRegOrMem .W128}
    (hd : xdst d = true) (hsrc : xsrcA t 16 src = true) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64) (next : MachineData → Effects)
    (P Q : MachineState → Prop)
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → (next s').All Q →
      SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (next s'))
    (hall : (@AvxRegOrMem.interp _ _ ⟨.W64⟩ src s p
      (fun val s => @MachineData.setAvxLegacy _ _ ⟨.W64⟩ s d val p next true) true).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@AvxRegOrMem.interp _ _ ⟨.W64⟩ src s p
        (fun val s => @MachineData.setAvxLegacy _ _ ⟨.W64⟩ s d val p next true) true) := by
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    exact alignedSrc_ok hC hsrc s hs p _ P Q (fun _ h => by
      simp only [MachineData.setAvxLegacy] at h ⊢; exact hn _ rfl rfl h) hall

theorem stepOKA_movaps {d s} (hd : xdst d = true) (h : xsrcA t 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movaps d s)) := by
  intro hC _ s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movAligned_ok hC hd h s0 hs p next P Q hn hall

theorem stepOKA_movapd {d s} (hd : xdst d = true) (h : xsrcA t 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movapd d s)) := by
  intro hC _ s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movAligned_ok hC hd h s0 hs p next P Q hn hall

/-- `movdqu` into an xmm register, from an xmm register or a 16-byte constant, indexed or stack
load (no alignment check). -/
theorem stepOKA_movdqu {d s} (hd : xdst d = true) (h : xsrc t S K f 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movdqu d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
    cases s with
    | avx x =>
      simp only [AvxRegOrMem.interp, MachineData.setAvxLegacy] at hall ⊢
      exact hn _ rfl rfl hall
    | mem a =>
      exact memOkS_loadAvx hC h hG s0 hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-- `movdqa` into an xmm register, from an aligned source (`movAligned_ok`). -/
theorem stepOKA_movdqa {d s} (hd : xdst d = true) (h : xsrcA t 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movdqa d s)) := by
  intro hC _ s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact movAligned_ok hC hd h s0 hs p next P Q hn hall

/-- `pcmpeqb` into an xmm register, with an aligned source (`alignedSrc_ok`). -/
theorem stepOKA_pcmpeqb {d s} (hd : xdst d = true) (h : xsrcA t 16 s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.pcmpeqb d s)) := by
  intro hC _ s0 p next jmp P Q hs hn hall
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
    exact alignedSrc_ok hC h s0 hs p _ P Q (fun _ h => by
      simp only [AvxRegOrMem.interp, MachineData.setAvxLegacy] at h ⊢; exact hn _ rfl rfl h) hall

/-- `pmovmskb` from an xmm register into a writable general-purpose register. -/
theorem stepOKA_pmovmskb {n d s} (hd : Profile.wr d = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.pmovmskb n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ (Profile.setReg_rsp _ _ hd _) rfl hall

/-- The SSE bitwise rows (`andps`, `andnps`, `orps`, `xorps` and the `pd` forms) between xmm
registers: no memory, so no alignment check. -/
theorem stepOKA_bitwise {o : AvxOperation .W128} {d s}
    (ho : o = .andps d s ∨ o = .andpd d s ∨ o = .andnps d s ∨ o = .andnpd d s ∨ o = .orps d s ∨
      o = .orpd d s ∨ o = .xorps d s ∨ o = .xorpd d s)
    (hd : xdst d = true) (hs : xdst s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 o) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  cases d with
  | mem a => simp [xdst] at hd
  | avx d =>
    cases s with
    | mem a => simp [xdst] at hs
    | avx r =>
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
          safeR_exec, Kraken.Effects.All] at hall ⊢
        exact hn _ rfl rfl hall

theorem stepOKA_movq {d s} : StepOKA t base G r S K f (.avx .W64 .W128 (.movq d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ rfl rfl hall

/-- `movd`/`movq` into an xmm register, from a general-purpose register or a constant. -/
theorem stepOKA_movIn {n d s} (h : gsrcC t S K f s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movIn n d s)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrcC_ok hC h hG s0 hs p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-- `movd`/`movq` from an xmm register into a writable general-purpose register. -/
theorem stepOKA_movOut {n d s} (hd : gdst d = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.movOut n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  cases d with
  | mem a => simp [gdst] at hd
  | reg r =>
    simp only [Instr.interp, AvxOperation.interp, MachineData.set, safeR_exec,
      Kraken.Effects.All] at hall ⊢
    exact hn _ (Profile.setReg_rsp _ _ hd _) rfl hall

theorem stepOKA_cvtsi2s {fw n d s} (h : gsrc s = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 (.cvtsi2s fw n d s)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, AvxOperation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrc_ok h s0 p _ P Q (fun _ h => hn _ rfl rfl h) hall

/-! ### The integer rows that read data -/

/-- `mov` of any width into a writable register from a constant, an indexed or a stack load. -/
theorem stepOKA_movLoad {w d a} (h : movLoad t S K f w d a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.mov d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [movLoad, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hd, hm⟩ := h
  have hm : memOkS t S K f w.bytes a = true := by
    rcases hm with hm | hm <;> simp [memOkS, hm]
  cases d with
  | mem _ => simp [gdst] at hd
  | reg q =>
    simp only [Instr.interp, Operation.interp, Operand.interp, safeR_exec,
      Kraken.Effects.All] at hall ⊢
    exact memOkS_load hC hm hG s0 hs p _ P Q
      (fun _ h => hn _ (Profile.setReg_rsp _ _ hd _) rfl h) hall

set_option hygiene false in
/-- The step after the load of an integer row with a memory source: a register write and the
flags (some of them `undefined` choices), then `next` with `rsp` and data memory unchanged. -/
local macro "alu_tail" : tactic => `(tactic| (
  first
    | exact hn _ (Profile.setReg_rsp _ _ hq _) rfl hx
    | exact hn _ rfl rfl hx
    | (intro v; exact hn _ (Profile.setReg_rsp _ _ hq _) rfl (hx v))
    | (intro v; exact hn _ rfl rfl (hx v))
    | (intro v1 v2 v3 v4; exact hn _ (Profile.setReg_rsp _ _ hq _) rfl (hx v1 v2 v3 v4))))

theorem regOrMem_interp_reg {w} (q : Reg w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @RegOrMem.interp w _ ⟨.W64⟩ (.reg q) s p ret = ret (s.regs.get q) s := rfl

set_option hygiene false in
/-- The load of an integer row with a memory source, then `alu_tail`. -/
local macro "alu_row" : tactic => `(tactic| (
  simp only [Instr.interp, Operation.interp, Operand.interp, regOrMem_interp_reg, safeR_exec,
    Kraken.Effects.All] at hall ⊢
  exact memOkS_load hC hm (fun hx => hG (by simp [instrIndexed, oIdx, gIdx, hx])) s0 hs p _ P Q
    (fun _ hx => by alu_tail) hall))

/-! The rows of `aluLoad`, one theorem each, so that each load and its tail is elaborated
on its own. -/

/-- `add`, `adc`, `sub`, `sbb`, `and`, `or` or `xor` of a writable register and a memory
source. -/
theorem stepOKA_aluLoad_add {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.add d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

theorem stepOKA_aluLoad_adc {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.adc d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

theorem stepOKA_aluLoad_sbb {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.sbb d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

theorem stepOKA_aluLoad_sub {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.sub d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

theorem stepOKA_aluLoad_and {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.and d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

theorem stepOKA_aluLoad_or {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.or d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

theorem stepOKA_aluLoad_xor {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.xor d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

/-- `cmp` of a register with memory. -/
theorem stepOKA_aluLoad_cmpReg {w q a} (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.cmp (.reg q) (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  alu_row

/-- `cmp` of memory with a register or an immediate. -/
theorem stepOKA_aluLoad_cmpMem {w a b} (hm : memOkS t S K f w.bytes a = true)
    (hb : regImm b = true) :
    StepOKA t base G r S K f (.regular .W64 w (.cmp (.mem a) b)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match b, hb with
  | .regOrMem (.reg q), _ => alu_row
  | .imm c, _ => alu_row

/-- The gate row `cmpb $0, flag(%rip)` (`gateInstr`), with `flag` a gate flag: one read of a byte
of data memory, allowed as a read of the entry memory (`instrIndexed`), then the flags and `next`
with `rsp` and data memory unchanged. -/
theorem stepOKA_gate {l : Kraken.Label} (hl : isGateFlag l = true) :
    StepOKA t base G r S K f (gateInstr l) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [gateInstr, Instr.interp, Operation.interp, Operand.interp, safeR_exec,
    Kraken.Effects.All, RegOrMem.interp] at hall ⊢
  exact load_inMem
    (fun sp h => .inl (.inr ⟨hG (by simp [gateInstr, instrIndexed, gateMem, hl]), h⟩))
    (fun _ hx => by alu_tail) hall

/-- `test` of memory with a register or an immediate. -/
theorem stepOKA_aluLoad_testMem {w a b} (hm : memOkS t S K f w.bytes a = true)
    (hb : regImm b = true) :
    StepOKA t base G r S K f (.regular .W64 w (.test (.mem a) b)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match b, hb with
  | .regOrMem (.reg q), _ => alu_row
  | .imm c, _ => alu_row

/-- `imul` of a writable register by memory. -/
theorem stepOKA_aluLoad_imul {w d a} (hd : gdst d = true) (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.imul none d (.regOrMem (.mem a)))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

/-- `imul` of memory by an immediate into a writable register. -/
theorem stepOKA_aluLoad_imulImm {w d a c} (hd : gdst d = true)
    (hm : memOkS t S K f w.bytes a = true) :
    StepOKA t base G r S K f (.regular .W64 w (.imul (some d) (.mem a) (.imm c))) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  match d, hd with
  | .reg q, hq => alu_row

/-- An integer row with a memory source (`aluLoad`): one load from a constant, an indexed address
or a stack slot, then a register write and the flags, and `next`. -/
theorem stepOKA_aluLoad {w} {o : Operation w} (h : aluLoad t S K f o = true) :
    StepOKA t base G r S K f (.regular .W64 w o) := by
  unfold aluLoad at h
  split at h
  -- `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`: a writable register, and the source.
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_add hd hm
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_adc hd hm
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_sub hd hm
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_sbb hd hm
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_and hd hm
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_or hd hm
  · obtain ⟨hd, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_xor hd hm
  -- `cmp` of a register with memory.
  · obtain ⟨-, hm⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_cmpReg hm
  -- `cmp` and `test` of memory with a register or an immediate.
  · obtain ⟨hm, hb⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_cmpMem hm hb
  · obtain ⟨hm, hb⟩ := Bool.and_eq_true _ _ ▸ h; exact stepOKA_aluLoad_testMem hm hb
  -- `imul` by memory, and `imul` of memory by an immediate.
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, hd⟩, hm⟩ := h
    exact stepOKA_aluLoad_imul hd hm
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, hd⟩, hm⟩, -⟩ := h
    exact stepOKA_aluLoad_imulImm hd hm
  · cases h

/-! The rows of `capOp`: a register source, or one load from a constant, an indexed address or a
stack slot, then register writes (and one flag for `adcx` and `adox`), and `next`. -/

/-- `mulx` into two writable registers. -/
theorem stepOKA_mulx {w hi lo m} (hhi : Profile.wr hi = true) (hlo : Profile.wr lo = true)
    (hm : gsrcC t S K f m = true) :
    StepOKA t base G r S K f (.regular .W64 w (.mulx hi lo m)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, Operation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrcC_ok hC hm (fun hx => hG (by simp [instrIndexed, hx])) s0 hs p _ P Q
    (fun _ hx => hn _ (by rw [Profile.setReg_rsp _ _ hhi, Profile.setReg_rsp _ _ hlo]) rfl hx)
    hall

/-- `adcx` into a writable register. -/
theorem stepOKA_adcx {w d m} (hd : Profile.wr d = true) (hm : gsrcC t S K f m = true) :
    StepOKA t base G r S K f (.regular .W64 w (.adcx d m)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, Operation.interp, Reg.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrcC_ok hC hm (fun hx => hG (by simp [instrIndexed, hx])) s0 hs p _ P Q
    (fun _ hx => hn _ (Profile.rsp_set d hd _ _) rfl hx) hall

/-- `adox` into a writable register. -/
theorem stepOKA_adox {w d m} (hd : Profile.wr d = true) (hm : gsrcC t S K f m = true) :
    StepOKA t base G r S K f (.regular .W64 w (.adox d m)) := by
  intro hC hG s0 p next jmp P Q hs hn hall
  simp only [Instr.interp, Operation.interp, Reg.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact gsrcC_ok hC hm (fun hx => hG (by simp [instrIndexed, hx])) s0 hs p _ P Q
    (fun _ hx => hn _ (Profile.rsp_set d hd _ _) rfl hx) hall

/-- A row of the capability set (`capOp`). -/
theorem stepOKA_capOp {C : Caps} {w} {o : Operation w} (h : capOp t C S K f o = true) :
    StepOKA t base G r S K f (.regular .W64 w o) := by
  unfold capOp at h
  cases o <;> simp only [Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  case mulx hi lo m => exact stepOKA_mulx h.2.1.1.1.2 h.2.1.1.2 h.2.2
  case adcx d m => exact stepOKA_adcx h.2.1.2 h.2.2
  case adox d m => exact stepOKA_adox h.2.1.2 h.2.2

/-- A store of `w` bytes into the reservation: the span lies in `InRes`, and the continuation
sees memory changed only inside the reservation. -/
theorem stackStore_ok {w : Width} {a : AddrExpr} (hw : stackWrite S f w.bytes a = true)
    (s0 : MachineData) (v : w.type) (p : Std.Rco Int64) (next : MachineData → Effects)
    (ok : Std.Rco Kraken.AddressBound → Prop) (P Q : MachineState → Prop) (hS : S ≤ maxStack)
    (hr : s0.regs.rsp.toBitVec = r - .ofNat 64 f.depth) (hs : HasStack r S K s0.dmem)
    (hn : ∀ s', s'.regs.rsp = s0.regs.rsp → Keep r S s0.dmem s'.dmem → (next s').All Q →
      SafeA ok (InResAbove r S (writeLo f)) P (next s'))
    (hall : (@MachineData.set w _ ⟨.W64⟩ s0 (.mem a) v p next).All Q) :
    SafeA ok (InResAbove r S (writeLo f)) P (@MachineData.set w _ ⟨.W64⟩ s0 (.mem a) v p next) := by
  obtain ⟨addr, m', he, hk, hsp⟩ := stack_store (K := K) hS hw s0 hr hs v p next
  rw [he] at hall ⊢
  rw [Kraken.Effects.All_require_write_access] at hall
  refine safeA_require_write_of _ _ (fun sp h => hsp sp ?_) _ (hn _ rfl hk hall)
  intro x h1 h2
  obtain ⟨i, hi, hx⟩ := h x h1 h2
  exact ⟨i, by rw [width_bytes_toNat] at hi; exact hi, hx⟩

/-- `mov %reg, disp(%rsp)` and `mov $imm, disp(%rsp)`: a store of a general-purpose register or an
immediate into the reservation. -/
theorem stepOKW_movStore {w : Width} {a : AddrExpr} {src : Operand w}
    (h : movStore S f w a src = true) :
    StepOKW r S K f (.regular .W64 w (.mov (.mem a) src)) := by
  intro s0 p next jmp ok P Q hS hr hs hn hall
  simp only [movStore, Bool.and_eq_true] at h
  obtain ⟨hw, hsrc⟩ := h
  match src, hsrc with
  | .regOrMem (.reg q), _ =>
    simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, safeA_exec,
      Kraken.Effects.All] at hall ⊢
    exact stackStore_ok hw s0 _ p next ok P Q hS hr hs hn hall
  | .imm c, _ =>
    simp only [Instr.interp, Operation.interp, Operand.interp, safeA_exec,
      Kraken.Effects.All] at hall ⊢
    exact stackStore_ok hw s0 _ p next ok P Q hS hr hs hn hall

/-- `movss`/`movsd %xmm, disp(%rsp)`: a store of the low 4 or 8 bytes of an xmm register into
the reservation. -/
theorem movScalar_store_ok {fw : FloatWidth} {d : AvxDst .W128} {src : AvxRegOrMem .W128}
    (h : xstore S f fw.toWidth.bytes d src = true) (s0 : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (ok : Std.Rco Kraken.AddressBound → Prop)
    (P Q : MachineState → Prop) (hS : S ≤ maxStack) (hr : s0.regs.rsp.toBitVec = r - .ofNat 64 f.depth)
    (hs : HasStack r S K s0.dmem)
    (hn : ∀ s', s'.regs.rsp = s0.regs.rsp → Keep r S s0.dmem s'.dmem → (next s').All Q →
      SafeA ok (InResAbove r S (writeLo f)) P (next s'))
    (hall : (@MachineData.movScalar _ ⟨.W64⟩ s0 fw d src p next).All Q) :
    SafeA ok (InResAbove r S (writeLo f)) P
      (@MachineData.movScalar _ ⟨.W64⟩ s0 fw d src p next) := by
  cases d with
  | avx _ => cases src <;> simp [xstore] at h
  | mem a =>
    cases src with
    | mem _ => simp [xstore] at h
    | avx x =>
      simp only [xstore, Bool.and_eq_true] at h
      simp only [MachineData.movScalar] at hall ⊢
      exact stackStore_ok h.1 s0 _ p next ok P Q hS hr hs hn hall

theorem stepOKW_movScalar {fw d s} (h : xstore S f fw.toWidth.bytes d s = true) :
    StepOKW r S K f (.avx .W64 .W128 (.movScalar fw d s)) := by
  intro s0 p next jmp ok P Q hS hr hs hn hall
  simp only [Instr.interp, AvxOperation.interp, safeA_exec, Kraken.Effects.All] at hall ⊢
  exact movScalar_store_ok h s0 p next ok P Q hS hr hs hn hall

/-- `lea L(%rip), %reg`: computes an address, accesses nothing, and continues. -/
theorem stepOKA_lea {w} {d : Reg w} {a : AddrExpr} (hd : Profile.wr d = true) :
    StepOKA t base G r S K f (.regular .W64 w (.lea d a)) := by
  intro _ _ s0 p next jmp P Q _ hn hall
  simp only [Instr.interp, Operation.interp, safeR_exec, Kraken.Effects.All] at hall ⊢
  exact hn _ (Profile.setReg_rsp _ _ hd _) rfl hall

/-! ### The dispatcher for the SSE rows -/

/-- Every admitted SSE row satisfies its `StepOKA` lemma, or, for a store, its `StepOKW`
lemma. -/
theorem sseOp_stepOKA {o : AvxOperation .W128} (h : sseOp t S K f o = true) :
    StepOKA t base G r S K f (.avx .W64 .W128 o) ∨ StepOKW r S K f (.avx .W64 .W128 o) := by
  cases o with
  | movScalar fw d s =>
    simp only [sseOp, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .inl (stepOKA_movScalar h.1 h.2)) (fun h => .inr (stepOKW_movScalar h))
  | movaps d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movaps h.1 h.2)
  | movapd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movapd h.1 h.2)
  | movdqa d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movdqa h.1 h.2)
  | pcmpeqb d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_pcmpeqb h.1 h.2)
  | movdqu d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movdqu h.1 h.2)
  | pmovmskb n d s =>
    simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_pmovmskb h.1.2)
  | andps d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | andpd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | andnps d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | andnpd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | orps d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | orpd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | xorps d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | xorpd d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_bitwise (by simp) h.1 h.2)
  | movq d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movq)
  | movIn n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movIn h.2)
  | movOut n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_movOut h.1.2)
  | cvtsi2s fw n d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvtsi2s h.2)
  | cvtts2si fw n d s =>
    simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvtts2si h.1.2 h.2)
  | adds fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_adds h.2)
  | subs fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_subs h.2)
  | muls fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_muls h.2)
  | divs fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_divs h.2)
  | sqrts fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_sqrts h.2)
  | mins fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_mins h.2)
  | maxs fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_maxs h.2)
  | cvts2s fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_cvts2s h.2)
  | ucomis fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_ucomis h.2)
  | comis fw d s => simp only [sseOp, Bool.and_eq_true] at h; exact .inl (stepOKA_comis h.2)
  | _ => simp [sseOp] at h

end

end AsmExtern.Profile
