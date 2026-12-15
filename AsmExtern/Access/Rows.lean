/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Defs

/-!
# The access rule, row by row

One `StepOK` lemma per admitted non-`ret` integer row (`Profile.intInstr`), under exactly the
operand premises that `Profile.admits` imposes. Each says: the instruction issues no data
request, keeps `rsp` and data memory, and continues at `next` or at a label it names. `ret` is
treated separately (`AsmExtern.Access.Ret`).

## Citations (verified)

The table below and the Q16 paragraph were checked, row by row, against these editions:

- **SDM**: Intel 64 and IA-32 Architectures Software Developer's Manual, Combined Volumes 1, 2A-2D,
  3A-3D and 4, order number 325462-093US, September 2026. Page numbers are the printed ones
  ("2B 4-605" is Volume 2B, page 4-605).
- **APM 3**: AMD64 Architecture Programmer's Manual, Volume 3: General-Purpose and System
  Instructions, publication 24594, revision 3.39, October 2026. Page numbers are the printed ones.
  Table F-1 ("Instruction Effects on RFLAGS", pp. 685-688) and Table B-1 ("Operations and Operands
  in 64-Bit Mode", pp. 588-612) are cited as F-1 and B-1.
- **APM 1**: AMD64 Architecture Programmer's Manual, Volume 1: Application Programming,
  publication 24592, revision 3.25, May 2026.

The proofs in this file do not depend on the table: it documents the trusted-base row "the ISA
documentation agrees with Kraken for the admitted rows" (manual, "What you trust"). Kraken's model
of each row is in `Kraken/X64/Semantics.lean` (at the pinned commit), in `Operation.interp`; the
"Kraken" column gives its lines.

Every admitted form has register operands only, so the memory forms' behaviour and their faults
(`#GP`, `#SS`, `#PF`, `#AC`) are out of scope; in each entry the operand-encoding table marks the
`r/m` operand, and with a register there the instruction issues no data request (the `ret` slot
read is the only one, `AsmExtern.Access.Ret`). In 64-bit mode a 32-bit result is zero-extended
into the 64-bit register, and 8- and 16-bit results leave the other bits alone (SDM Vol. 1
§3.4.1.1, p. 3-13; APM 1 §3.1.2.3, p. 29, and §3.4.5, p. 74; APM 3 §B.1, p. 587, and B-1);
Kraken's `Reg64s.set` (`Semantics.lean:96-101`) models that rule for every row. Both manuals
sign-extend an instruction's immediate to the operand size (each arithmetic entry's description;
APM 3 §B.1), which agrees with Kraken's truncation of the literal's integer to the operand width
(`Operand.interp`, `Semantics.lean:360-365`) for every value `immFits` admits. Where the manuals
leave a result undefined, or disagree (one defines it, the other does not), Kraken must make it
nondeterministic (`undefined`); a row where Kraken picks a value that a manual leaves undefined is
a disagreement, and is removed from the profile.

| Row | SDM | APM 3 | Kraken | What the entries fix, for the admitted forms |
|---|---|---|---|---|
| `mov` | MOV, 2B 4-28 to 4-31 | MOV p. 240; B-1 p. 600 | 453 | no flags. `REX.W C7 /0 id` sign-extends its imm32 to 64 bits; `REX.W B8+r io` (`movabsq`) loads all 64 bits (2B 4-28; B-1) |
| `movsx`, `movzx` | MOVSX/MOVSXD 2B 4-120; MOVZX 2B 4-130 | MOVSX p. 261; MOVZX p. 263 | 454-455 | no flags; sign or zero extension of an 8- or 16-bit source |
| `setcc` | SETcc, 2B 4-623 to 4-625 | SETcc p. 336 | 481-482 | no flags; writes 1 or 0 to the byte register |
| `cmovcc` | CMOVcc, 2A 3-157 to 3-160 | CMOVcc p. 158; B-1 p. 592 | 483-486 | no flags. At 32 bits the upper half of the destination is cleared even when the condition is false (SDM pseudocode, 2A 3-159; APM 3 p. 158 and B-1), which Kraken models by writing `s.regs.get dst` back; at 16 bits a false condition leaves the register alone |
| `lea` | LEA, 2A 3-547 to 3-549 | LEA p. 218 | 488 | no memory access, no flags. Operand size 32 with address size 64: the 64-bit address is computed and its lower 32 bits stored (2A 3-547, Table 1-52; APM 3 p. 218: truncated to the register size) |
| `add`, `adc` | ADD 2A 3-14; ADC 2A 3-9 | ADD p. 89; ADC p. 85; F-1 | 489-507 | OF, SF, ZF, AF, CF, PF set according to the result |
| `inc`, `dec` | INC 2A 3-457; DEC 2A 3-262 | INC p. 190; DEC p. 178; F-1 | 520-535 | CF unaffected; OF, SF, ZF, AF, PF set according to the result |
| `neg` | NEG, 2B 4-158 | NEG p. 270 | 536-543 | CF = (operand ≠ 0); OF, SF, ZF, AF, PF set according to the result |
| `sub`, `sbb` | SUB 2B 4-685; SBB 2B 4-613 | SUB p. 356; SBB p. 332; F-1 | 544-562 | OF, SF, ZF, AF, PF, CF set according to the result |
| `cmp` | CMP, 2A 3-161 to 3-162 | CMP p. 162 | 563-571 | flags as `sub`, no destination written |
| `mul` | MUL, 2B 4-140 to 4-141 | MUL p. 264; F-1 | 572-581 | implicit `al`/`ax`/`eax`/`rax`; writes `ax`, `dx:ax`, `edx:eax` or `rdx:rax`. CF = OF = (upper half ≠ 0); SF, ZF, AF, PF undefined (nondeterministic in Kraken) |
| `imul1` | IMUL (one operand), 2A 3-451 to 3-453 | IMUL p. 186; F-1 | 591-605 | as `mul`, signed; CF = OF = (the sign extension of the lower half differs from the product); SF, ZF, AF, PF undefined |
| `imul` | IMUL (two and three operands), 2A 3-451 to 3-453 | IMUL p. 186; F-1 | 606-614 | truncated product in the destination; CF = OF = (truncation changed the signed value); SF, ZF, AF, PF undefined |
| `div`, `idiv` | DIV 2A 3-264 to 3-266; IDIV 2A 3-448 to 3-450 | DIV p. 180; IDIV p. 184; F-1 | 615-637 | dividend `ax`/`dx:ax`/`edx:eax`/`rdx:rax`; quotient in `al`/`ax`/`eax`/`rax`, remainder in `ah`/`dx`/`edx`/`rdx`; quotients truncated toward zero, the `idiv` remainder has the sign of the dividend. `#DE` for a zero divisor or a quotient outside the destination's range (Kraken's `divide_error`); CF, OF, SF, ZF, AF, PF undefined; DF not mentioned, so unaffected |
| `test` | TEST, 2B 4-721 to 4-722 | TEST p. 360; F-1 | 638-644 | OF = CF = 0; SF, ZF, PF set according to the result; AF undefined |
| `and`, `or`, `xor` | AND 2A 3-60; OR 2B 4-163; XOR 2D 6-40 | AND p. 93; OR p. 274; XOR p. 373; F-1 | 645-651 | as `test`, with the result written |
| `not` | NOT, 2B 4-161 | NOT p. 273 | 652-655 | no flags |
| `shl`, `shr`, `sar` | SAL/SAR/SHL/SHR, 2B 4-603 to 4-607 | SAL/SHL p. 325; SAR p. 328; SHR p. 344; F-1 | 656-683 | count masked to 5 bits (6 at 64 bits). A masked count of 0 affects no flags. CF is the last bit shifted out, undefined for `shl`/`shr` when the count is at least the width (SDM 2B 4-606; APM 3 defines it, so Kraken's nondeterminism covers both); for `sar` it is the last bit out at every count. OF defined only for a count of 1 (`shl`: MSB of the result xor CF; `shr`: MSB of the operand; `sar`: 0); AF undefined for a nonzero count. The pseudocode assigns the destination on every path (Q16) |
| `shld`, `shrd` | SHLD 2B 4-640 to 4-642; SHRD 2B 4-643 to 4-645 | SHLD p. 340; SHRD p. 346; F-1 | 684-710 | count masked as above; a count of 0 affects no flags; a count greater than the operand size (only possible at 16 bits) leaves the result undefined (both manuals) and the flags undefined (SDM), both nondeterministic in Kraken. CF is the last bit shifted out; OF, for a count of 1, is set if the sign changed; AF undefined for a nonzero count |
| `rol`, `ror`, `rcl`, `rcr` | RCL/RCR/ROL/ROR, 2B 4-533 to 4-537 | RCL p. 302; RCR p. 304; ROL p. 318; ROR p. 320; F-1 | 711-742 | count masked as above, then taken modulo 9 (8 bits) or 17 (16 bits) for `rcl`/`rcr` (the rotation is through the 9- or 17-bit value with CF) and modulo the width for `rol`/`ror`. Only CF and OF are affected, and neither for a masked count of 0. OF is defined only for a masked count of 1: for left rotates, MSB of the result xor CF; for right rotates, the xor of the two most significant bits of the result |
| `bswap` | BSWAP, 2A 3-111 | BSWAP p. 125 | 743-753 | 32 and 64 bits only (both manuals leave the 16-bit result undefined); no flags |
| `bsf`, `bsr` | BSF 2A 3-107 to 3-108; BSR 2A 3-109 to 3-110 | BSF p. 123; BSR p. 124; B-1 pp. 589-590; F-1 | 768-778; `MachineData.bitScan` 439-446 | 16, 32 and 64 bits. For a nonzero source the index of the lowest (`bsf`) or highest (`bsr`) set bit is written, zero-extended at 32 bits (B-1). For a zero source both manuals leave the destination unchanged, but at 32 bits some older processors clear its upper half (SDM, footnote 1 of both entries), so Kraken keeps the lower half and makes the upper half nondeterministic, kept or cleared. ZF = (source = 0). The SDM sets PF from the parity of the source and clears CF, OF, SF and AF, which on some older processors are unmodified (footnote 2); the APM leaves all five undefined; Kraken makes them nondeterministic |
| `jcc` | Jcc, 2A 3-499 to 3-503 | Jcc p. 203 | 825-828 | no flags; branches on the condition; in 64-bit mode the displacement is sign-extended and added to RIP of the next instruction |
| `jrcxz` | Jcc (`E3 cb JRCXZ rel8`, 2A 3-499) | JrCXZ p. 207 | 829-833 | tests `rcx` at the 64-bit address size; no flags; rel8 only |
| `jmp` | JMP (relative), 2A 3-504 to 3-512 | JMP (Near) p. 208 | 834-836 | no flags (the SDM's exception, a task switch, needs a far jump) |
| `ret` | RET (near), 2B 4-569 to 4-581 | RET (Near) pp. 311-312 | 841-844 | pops 8 bytes at `rsp` into RIP (2B 4-570; APM 3 p. 311); no flags. Exceptions: `#GP(0)` for a non-canonical target, `#SS(0)` for a non-canonical stack address, `#PF` (2B 4-581; APM 3 p. 312), `#AC` (both tables; ruled out by B1, which makes the entry `rsp`, and so the 8-byte slot, 8-byte aligned, `rsp` being unchanged before the first `ret`), and under CET `#CP` (the shadow-stack entry is assumption B13 of the call profile). Kraken models none of these: the slot read is the access rule's one permitted request, and B5 says the slot is readable |
| `cld` | CLD, 2A 3-141 | CLD p. 149 | 845 | clears DF only |
| `nop` | NOP (one-byte `90`), 2B 4-160 | NOP p. 272 | 847 | no effect |

**Removed: `btc`** (BTC, SDM 2A 3-114 to 3-115; APM 3 pp. 128-129 and F-1 p. 685; Kraken
784-799). The SDM says ZF is unaffected; the APM's flag table for BTC, and Table F-1, mark ZF
undefined. Kraken keeps ZF (`zf := s.status.zf`), so a proof could rely on a value that AMD
processors need not produce. No operand restriction avoids it, so the profile rejects `btc`
(fixtures in `tests/AsmExternTests/Subset.lean`, `Access.lean` and `ObjCheck.lean`). The
register forms issue no data request, and `stepOK_btc` below stays for when Kraken makes ZF
nondeterministic and the row returns. Everything else in the old row agrees with both manuals:
with a register bit base, the bit offset is taken modulo 16, 32 or 64; CF is the selected bit; OF,
SF, AF, PF are undefined.

**Q16 (32-bit shifts and rotates by a possibly-zero count). Settled in Kraken's favour.** The
question is whether a 32-bit shift or rotate whose masked count is 0 writes its destination, and
so clears the upper 32 bits, as Kraken's zero-count path does (`s.set dst a p next`).
- SDM: the destination write and the flags are stated separately. Each entry's **Flags Affected**
  text says a count of 0 leaves the flags alone (SAL/SAR/SHL/SHR 2B 4-606; RCL/RCR/ROL/ROR
  2B 4-537; SHLD 2B 4-641; SHRD 2B 4-644). (The rotate pseudocode itself reaches `OF is
  undefined` at a count of 0, so it is the Flags Affected text, not the pseudocode, that fixes the
  flags there.) The pseudocode of all four entries ends with an unconditional `DEST := tempDEST`
  (2B 4-606; 2B 4-535 and 4-536; 2B 4-641; 2B 4-644), which writes the destination at every count.
  With Vol. 1 §3.4.1.1 ("32-bit operands generate a 32-bit result, zero-extended"), the 32-bit
  destination is written, zero-extended, for every count.
- APM: each entry's count-0 exception concerns only the flags ("If the shift count is 0, no flags
  are modified", pp. 325, 328, 340, 344, 346; "When the rotate count is 0, no flags are affected",
  pp. 302, 304, 318, 320). Table B-1 lists every one of the nine instructions as "Zero-extends 32-bit
  register results to 64 bits" (pp. 605-609), with no count exception, and the general rule of
  §B.1 (p. 587) and APM 1 §3.1.2.3 (p. 29) applies to every 32-bit operation with a register
  destination. Where the APM does mean an instruction to leave its destination alone, its entry
  says so (BSF and BSR with a zero source, `CMOVcc`'s explicit note that it clears the upper half
  "even if the condition is false"); the shift and rotate entries have no such statement.

So `count` admits `%cl` at 32 bits. One CPU (AMD Zen 4) was earlier observed to clear the upper
half for all nine families at `%cl = 0` and `32`, consistent with this reading. Immediate counts
whose masked value is 0 (for example `shll $32, %eax`) stay rejected. This is a restriction of the
profile, not a claim about the instruction: under the same reading they write the destination too,
so at 32 bits they clear the upper half of the register. The `StepOK` lemmas below need no premise on the count: the access rule holds for every
count, and only the destination value was in question.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile

/-! ### Operand premises -/

theorem rsp_set {w} (r : Reg w) (h : wr r = true) (regs : Reg64s) (v : w.type) :
    (regs.set r v).rsp = regs.rsp := by
  cases r with
  | low r w => cases r <;> cases w <;> simp_all [wr, Reg64s.set, Reg64s.set64]
  | _ => simp [wr] at h

theorem setReg_rsp (s : MachineData) {w} (r : Reg w) (h : wr r = true) (v : w.type) :
    (s.setReg r v).regs.rsp = s.regs.rsp :=
  rsp_set r h _ _

theorem setReg_rax_rsp (s : MachineData) {w} (v : w.type) :
    (s.setReg (.low .rax w) v).regs.rsp = s.regs.rsp :=
  rsp_set _ rfl _ _

theorem setReg_rdx_rsp (s : MachineData) {w} (v : w.type) :
    (s.setReg (.low .rdx w) v).regs.rsp = s.regs.rsp :=
  rsp_set _ rfl _ _

theorem setReg_dmem (s : MachineData) {w} (r : Reg w) (v : w.type) :
    (s.setReg r v).dmem = s.dmem := rfl

theorem of_rmWr {w} {rm : RegOrMem w} (h : rmWr rm = true) :
    ∃ r, rm = .reg r ∧ wr r = true := by
  cases rm <;> simp_all [rmWr]

theorem of_rmRd {w} {rm : RegOrMem w} (h : rmRd rm = true) : ∃ r, rm = .reg r := by
  cases rm <;> simp_all [rmRd]

/-- A source operand without a memory access: a register or an immediate. -/
def NoMem {w} (o : Operand w) : Prop := (∃ r, o = .regOrMem (.reg r)) ∨ ∃ c, o = .imm c

theorem of_src {w} {o : Operand w} (h : src o = true) : NoMem o := by
  cases o with
  | regOrMem m => cases m <;> simp_all [src, rmRd, NoMem]
  | imm c => exact .inr ⟨c, rfl⟩

/-- A continuation call with a new status and the registers of `s1`. -/
theorem safe_next_status {P : MachineState → Prop} {s : MachineData}
    {next : MachineData → Effects}
    (hn : ∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → Safe P (next s'))
    (s1 : MachineData) (h1 : s1.regs.rsp = s.regs.rsp) (h2 : s1.dmem = s.dmem)
    (st : StatusFlags) : Safe P (next { s1 with status := st }) :=
  hn _ h1 h2

/-! ### Data movement -/

/-- `mov`, register destination, register or immediate source. This includes the full-width
64-bit immediate (`movabsq`), which `admits` accepts through its first `mov` clause. -/
theorem stepOK_mov [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : NoMem o) : StepOK (.regular .W64 w (.mov d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_movzx [Labels] {w w'} (d : RegOrMem w) (m : RegOrMem w') (hd : rmWr d = true)
    (hm : rmRd m = true) : StepOK (.regular .W64 w (.movzx d m)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  obtain ⟨r', rfl⟩ := of_rmRd hm
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr]

theorem stepOK_movsx [Labels] {w w'} (d : RegOrMem w) (m : RegOrMem w') (hd : rmWr d = true)
    (hm : rmRd m = true) : StepOK (.regular .W64 w (.movsx d m)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  obtain ⟨r', rfl⟩ := of_rmRd hm
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr]

theorem stepOK_setcc [Labels] {w} (cc : CondCode) (d : RegOrMem w) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.setcc cc d)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, MachineData.set, MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_cmovcc [Labels] {w} (cc : CondCode) (d : Reg w) (m : RegOrMem w)
    (hd : wr d = true) (hm : rmRd m = true) : StepOK (.regular .W64 w (.cmovcc cc d m)) := by
  intro s p next jmp P hn _
  obtain ⟨r', rfl⟩ := of_rmRd hm
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.setReg, hn, rsp_set d hd]

/-! ### Arithmetic -/

theorem stepOK_lea [Labels] {w} (d : Reg w) (a : AddrExpr) (hd : wr d = true) :
    StepOK (.regular .W64 w (.lea d a)) := by
  intro s p next jmp P hn _
  simp [Instr.interp, Operation.interp, MachineData.setReg, hn, rsp_set d hd]

theorem stepOK_add [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.add d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_adc [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.adc d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_sub [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.sub d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_sbb [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.sbb d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_cmp [Labels] {w} (a : RegOrMem w) (o : Operand w) (ha : rmRd a = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.cmp a o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd ha
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, hn]

theorem stepOK_test [Labels] {w} (a : RegOrMem w) (o : Operand w) (ha : rmRd a = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.test a o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd ha
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, hn]

theorem stepOK_inc [Labels] {w} (d : RegOrMem w) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.inc d)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr]

theorem stepOK_dec [Labels] {w} (d : RegOrMem w) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.dec d)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr]

theorem stepOK_neg [Labels] {w} (d : RegOrMem w) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.neg d)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr]

theorem stepOK_mul [Labels] {w} (m : RegOrMem w) (hm : rmRd m = true) :
    StepOK (.regular .W64 w (.mul m)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd hm
  cases w
  all_goals simp +decide only [Instr.interp, Operation.interp, RegOrMem.interp, safe_exec,
    safe_undefined, ite_true, ite_false]
  all_goals intro _ _ _ _
  all_goals refine safe_next_status hn _ ?_ ?_ _
  all_goals simp [setReg_rax_rsp, setReg_rdx_rsp, setReg_dmem]

theorem stepOK_imul1 [Labels] {w} (m : RegOrMem w) (hm : rmRd m = true) :
    StepOK (.regular .W64 w (.imul1 m)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd hm
  cases w
  all_goals simp +decide only [Instr.interp, Operation.interp, RegOrMem.interp, safe_exec,
    safe_undefined, ite_true, ite_false]
  all_goals intro _ _ _ _
  all_goals refine safe_next_status hn _ ?_ ?_ _
  all_goals simp [setReg_rax_rsp, setReg_rdx_rsp, setReg_dmem]

/-- Two-operand `imul`: the first operand is the destination (written), the second a register. -/
theorem stepOK_imul2 [Labels] {w} (a : RegOrMem w) (m : RegOrMem w) (ha : rmWr a = true)
    (hm : rmRd m = true) : StepOK (.regular .W64 w (.imul none a (.regOrMem m))) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr ha
  obtain ⟨r', rfl⟩ := of_rmRd hm
  simp [Instr.interp, Operation.interp, RegOrMem.interp, Operand.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

/-- Three-operand `imul`: the first source is only *read*, so it may be `rsp` (as `admits`
allows); the second source is an immediate. -/
theorem stepOK_imul3 [Labels] {w} (d : RegOrMem w) (a : RegOrMem w) (c : ConstExpr)
    (hd : rmWr d = true) (ha : rmRd a = true) :
    StepOK (.regular .W64 w (.imul (some d) a (.imm c))) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  obtain ⟨r', rfl⟩ := of_rmRd ha
  simp [Instr.interp, Operation.interp, RegOrMem.interp, Operand.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

/-- `div`. The `#DE` branch is `divide_error`, which is vacuous for `Safe`; the proof splits on
it first and never unfolds the quotient. -/
theorem stepOK_div [Labels] {w} (m : RegOrMem w) (hm : rmRd m = true) :
    StepOK (.regular .W64 w (.div m)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd hm
  cases w
  all_goals dsimp only [Instr.interp, Operation.interp, RegOrMem.interp]
  all_goals rw [safe_exec, safe_ite]
  all_goals refine ⟨fun _ => trivial, fun _ v => safe_next_status hn _ ?_ ?_ v⟩
  all_goals first
    | rw [setReg_rdx_rsp, setReg_rax_rsp] | rw [setReg_rax_rsp]
    | rw [setReg_dmem, setReg_dmem] | rw [setReg_dmem]

/-- `idiv`, as `div`. -/
theorem stepOK_idiv [Labels] {w} (m : RegOrMem w) (hm : rmRd m = true) :
    StepOK (.regular .W64 w (.idiv m)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd hm
  cases w
  all_goals dsimp only [Instr.interp, Operation.interp, RegOrMem.interp]
  all_goals rw [safe_exec, safe_ite]
  all_goals refine ⟨fun _ => trivial, fun _ v => safe_next_status hn _ ?_ ?_ v⟩
  all_goals first
    | rw [setReg_rdx_rsp, setReg_rax_rsp] | rw [setReg_rax_rsp]
    | rw [setReg_dmem, setReg_dmem] | rw [setReg_dmem]

/-! ### Bitwise -/

theorem stepOK_and [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.and d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_or [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.or d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_xor [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.xor d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

theorem stepOK_not [Labels] {w} (d : RegOrMem w) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.not d)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr]

theorem stepOK_shl [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.shl d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_shr [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.shr d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_sar [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.sar d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_rol [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.rol d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_ror [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.ror d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_rcl [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.rcl d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_rcr [Labels] {w} (d : RegOrMem w) (c : ShiftCountExpr) (hd : rmWr d = true) :
    StepOK (.regular .W64 w (.rcr d c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg,
    safe_ite, hn, rsp_set r hr]

theorem stepOK_shld [Labels] {w} (d : RegOrMem w) (x : Reg w) (c : ShiftCountExpr)
    (hd : rmWr d = true) : StepOK (.regular .W64 w (.shld d x c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, Reg.interp, MachineData.set,
    MachineData.setReg, safe_ite, hn, rsp_set r hr]

theorem stepOK_shrd [Labels] {w} (d : RegOrMem w) (x : Reg w) (c : ShiftCountExpr)
    (hd : rmWr d = true) : StepOK (.regular .W64 w (.shrd d x c)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, Reg.interp,
    MachineData.setReg, safe_ite, hn, rsp_set r hr]

theorem stepOK_bswap [Labels] {w} (d : Reg w) (hd : wr d = true) :
    StepOK (.regular .W64 w (.bswap d)) := by
  intro s p next jmp P hn _
  cases w <;> simp [Instr.interp, Operation.interp, MachineData.setReg, hn, rsp_set d hd]

theorem stepOK_bsf [Labels] {w} (d : Reg w) (m : RegOrMem w) (hd : wr d = true)
    (hm : rmRd m = true) : StepOK (.regular .W64 w (.bsf d m)) := by
  intro s p next jmp P hn _
  obtain ⟨r', rfl⟩ := of_rmRd hm
  cases w <;> simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.bitScan,
    MachineData.setReg, safe_ite, hn, rsp_set d hd]

theorem stepOK_bsr [Labels] {w} (d : Reg w) (m : RegOrMem w) (hd : wr d = true)
    (hm : rmRd m = true) : StepOK (.regular .W64 w (.bsr d m)) := by
  intro s p next jmp P hn _
  obtain ⟨r', rfl⟩ := of_rmRd hm
  cases w <;> simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.bitScan,
    MachineData.setReg, safe_ite, hn, rsp_set d hd]

/-- `btc` with a register destination and a register or immediate bit index: the register form,
which has no memory access. the profile rejects `btc` (its ZF disagrees with the APM, see the
citations above); this lemma is here for when it returns. -/
theorem stepOK_btc [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : NoMem o) : StepOK (.regular .W64 w (.btc d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

/-- `xchg` with two writable registers. The profile rejects `xchg` (manual, "What the profile
admits"); this lemma is here for when it returns. -/
theorem stepOK_xchg [Labels] {w} (d : RegOrMem w) (x : Reg w) (hd : rmWr d = true)
    (hx : wr x = true) : StepOK (.regular .W64 w (.xchg d x)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  simp [Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, hn,
    rsp_set r hr, rsp_set x hx]

/-! ### Flags and control flow -/

theorem stepOK_cld [Labels] {w} : StepOK (.regular .W64 w .cld) := by
  intro s p next jmp P hn _
  simp [Instr.interp, Operation.interp, hn]

theorem stepOK_nop [Labels] {w} (n : Nat) : StepOK (.regular .W64 w (.nop n)) := by
  intro s p next jmp P hn _
  simp [Instr.interp, Operation.interp, hn]

theorem stepOK_jcc [Labels] {w} (cc : CondCode) (l : Kraken.Label) :
    StepOK (.regular .W64 w (.jcc cc l)) := by
  intro s p next jmp P hn hj
  simp only [Instr.interp, Operation.interp, safe_exec]
  split
  · exact hj l (by simp [Instr.usedLabels, Operation.usedLabels]) s rfl rfl
  · exact hn _ rfl rfl

theorem stepOK_jrcxz [Labels] {w} (l : Kraken.Label) :
    StepOK (.regular .W64 w (.jrcxz l)) := by
  intro s p next jmp P hn hj
  simp only [Instr.interp, Operation.interp, safe_exec]
  split
  · exact hj l (by simp [Instr.usedLabels, Operation.usedLabels]) s rfl rfl
  · exact hn _ rfl rfl

/-- The admitted `jmp` form, `jmp l` (`.rel (l - after_current_instruction)`), goes to `l`. -/
theorem stepOK_jmp [Labels] {w} (l : Kraken.Label) :
    StepOK (.regular .W64 w (.jmp (.rel (.sub (.label l) .after_current_instruction)))) := by
  intro s p next jmp P hn hj
  simp only [Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, safe_exec,
    Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec]
  exact hj l (by simp [Instr.usedLabels, Operation.usedLabels, RelRegOrMem.usedLabels,
    ConstExpr.usedLabels]) s rfl rfl

end AsmExtern.Profile
