/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Defs

/-!
# The access rule, row by row

One `StepOK` lemma per admitted non-`ret` row of `docs/soundness.md` §6.2, under exactly the
operand premises that `IntProfile.admits` imposes. Each says: the instruction issues no data
request, keeps `rsp` and data memory, and continues at `next` or at a label it names. `ret` is
treated separately (`AsmExternal.Access.Ret`).

## Citations (UNVERIFIED)

**UNVERIFIED.** The table below and the Q16 paragraph were written without consulting the
manuals. They must be checked against the Intel SDM and the AMD APM, with edition-specific
references, before they are relied on. That check is an open obligation (`docs/soundness.md` §15).
The proofs in this file do not depend on the table: it documents the trusted-base row "the ISA
documentation agrees with Kraken for the admitted rows" (§14).

Kraken's model of each row is in `Kraken/X64/Semantics.lean` (at the pinned commit), in
`Operation.interp`. Its correspondence to hardware is in the trusted base (§14). The table lists,
for each row, the architectural description it is to be checked against: the instruction's entry in the
Intel 64 and IA-32 Architectures Software Developer's Manual, Volume 2 (instruction set reference,
"SDM 2"), and in the AMD64 Architecture Programmer's Manual, Volume 3 (general-purpose
instructions, "APM 3"), which cover the destination, the flags, the implicit operands and the
exceptions. Every admitted form has register operands only, so the memory forms' behaviour and
their faults (`#GP`, `#SS`, `#PF`, `#AC`) are out of scope. In 64-bit mode a 32-bit destination
register is zero-extended to 64 bits, and 8- and 16-bit destinations leave the other bits alone
(SDM Volume 1, §3.4.1.1, "General-Purpose Registers in 64-Bit Mode"); Kraken's `Reg64s.set`
(`Semantics.lean:96-101`) models that rule for every row.

| Row | SDM 2 / APM 3 entry | Kraken | What the entry fixes, for the admitted forms |
|---|---|---|---|
| `mov` | MOV | 439 | no flags. `movq $imm32` sign-extends; `movabsq $imm64` (REX.W B8+r) loads all 64 bits |
| `movsx`, `movzx` | MOVSX, MOVZX | 440-441 | no flags |
| `setcc` | SETcc | 467-468 | no flags; writes 0 or 1 to the byte register |
| `cmovcc` | CMOVcc | 469-472 | no flags. At 32 bits the destination is zero-extended whether or not the condition holds, which Kraken models by writing `s.regs.get dst` back |
| `lea` | LEA | 474 | no memory access, no flags. The address is computed at the 64-bit address size and truncated to the operand size |
| `add`, `adc` | ADD, ADC | 475-493 | OF, SF, ZF, AF, CF, PF from the result |
| `inc`, `dec` | INC, DEC | 506-521 | CF unaffected; OF, SF, ZF, AF, PF from the result |
| `neg` | NEG | 522-529 | CF = (source ≠ 0); OF, SF, ZF, AF, PF from the result |
| `sub`, `sbb` | SUB, SBB | 530-548 | OF, SF, ZF, AF, CF, PF from the result |
| `cmp` | CMP | 549-557 | as `sub`, without a destination |
| `mul` | MUL | 558-567 | implicit `al`/`ax`/`eax`/`rax`, writes `ax` or `dx:ax`/`edx:eax`/`rdx:rax`. CF = OF = (upper half ≠ 0); SF, ZF, AF, PF undefined (nondeterministic in Kraken) |
| `imul1` | IMUL (one operand) | 577-591 | as `mul`, signed; CF = OF = (the signed product does not fit the lower half) |
| `imul` | IMUL (two and three operands) | 592-600 | truncated product in the destination; CF = OF = (truncation changed the signed value); SF, ZF, AF, PF undefined |
| `div`, `idiv` | DIV, IDIV | 601-623 | implicit dividend `ax`/`dx:ax`/`edx:eax`/`rdx:rax`; quotient and remainder written back. `#DE` for a zero divisor or a quotient that does not fit (Kraken's `divide_error`); the six arithmetic status flags (CF, OF, SF, ZF, AF, PF) undefined; DF unaffected |
| `test` | TEST | 624-630 | OF = CF = 0; SF, ZF, PF from the result; AF undefined |
| `and`, `or`, `xor` | AND, OR, XOR | 631-637 | as `test`, with the result written |
| `not` | NOT | 638-641 | no flags |
| `shl`, `shr`, `sar` | SAL/SAR/SHL/SHR | 642-669 | count masked to 5 bits (6 at 64 bits); a masked count of 0 affects no flags; OF defined only for a count of 1; AF undefined for a nonzero masked count; for `shl`/`shr` at 8 and 16 bits, a count of at least the width leaves CF undefined |
| `shld`, `shrd` | SHLD, SHRD | 670-696 | count masked as above; a count greater than the operand size (only possible at 16 bits) leaves the result and the flags undefined; OF defined only for a count of 1; AF undefined for a nonzero masked count |
| `rol`, `ror`, `rcl`, `rcr` | RCL/RCR/ROL/ROR | 697-728 | count masked as above, then for `rcl`/`rcr` taken modulo 9 (8 bits) or 17 (16 bits); only CF and OF are affected; OF defined only for a count of 1 |
| `bswap` | BSWAP | 729-739 | 32 and 64 bits only (the 16-bit form is undefined); no flags |
| `btc` | BTC | 771-786 | register destination: the bit offset is taken modulo the operand size; CF = the selected bit; ZF unaffected; OF, SF, AF, PF undefined |
| `jcc` | Jcc | 812-815 | no flags; branches on the condition |
| `jrcxz` | Jcc (Intel lists JRCXZ there); JrCXZ (AMD) | 816-820 | at the 64-bit address size tests `rcx`; no flags; rel8 only |
| `jmp` | JMP (relative) | 821-823 | no flags |
| `ret` | RET (near) | 828-831 | reads the return address at `rsp`, adds 8 to `rsp`, transfers to it; no flags. Exceptions: `#GP(0)` for a noncanonical target, `#SS(0)` for a noncanonical or faulting stack address, `#PF` for a page fault on the slot (and, under CET, `#CP`; shadow-stack checking is PR 1f's). Kraken models none of these: the slot read is the access rule's one permitted request, and B5 says the slot is readable |
| `cld` | CLD | 832 | clears DF only |
| `nop` | NOP (one-byte `90`) | 834 | no effect |

**Q16 (32-bit shifts and rotates by a possibly-zero count). UNVERIFIED, like the table.** No citation settles whether a
32-bit shift or rotate whose masked count is zero writes (and so zero-extends) its destination.
The SDM entries describe that case only as leaving the flags unaffected, and their pseudocode does
not assign the destination on that path; we found no statement in the APM entries that settles it
either. Kraken's zero-count path writes the destination (`s.set dst a p next`). So `count` keeps
rejecting `%cl` at 32 bits, as §6.1 specifies. The `StepOK` lemmas below need no premise on the
count: the access rule holds for every count, and only the destination value is in question.
-/

open Kraken (Labels label!)
open Kraken.X64

@[expose] public section

namespace AsmExternal.IntProfile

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

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
theorem stepOK_add [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.add d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

set_option maxHeartbeats 1000000 in
theorem stepOK_adc [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.adc d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

set_option maxHeartbeats 1000000 in
theorem stepOK_sub [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.sub d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

set_option maxHeartbeats 1000000 in
theorem stepOK_sbb [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.sbb d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

set_option maxHeartbeats 1000000 in
theorem stepOK_cmp [Labels] {w} (a : RegOrMem w) (o : Operand w) (ha : rmRd a = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.cmp a o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl⟩ := of_rmRd ha
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, hn]

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
theorem stepOK_and [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.and d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

set_option maxHeartbeats 1000000 in
theorem stepOK_or [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : src o = true) : StepOK (.regular .W64 w (.or d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases of_src ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

set_option maxHeartbeats 1000000 in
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

/-- `btc` with a register destination and a register or immediate bit index: the register form,
which has no memory access. -/
theorem stepOK_btc [Labels] {w} (d : RegOrMem w) (o : Operand w) (hd : rmWr d = true)
    (ho : NoMem o) : StepOK (.regular .W64 w (.btc d o)) := by
  intro s p next jmp P hn _
  obtain ⟨r, rfl, hr⟩ := of_rmWr hd
  rcases ho with ⟨r', rfl⟩ | ⟨c, rfl⟩ <;>
  simp [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, hn, rsp_set r hr]

/-- `xchg` with two writable registers. `int-v1` rejects `xchg` (§6.2, Q17); this lemma is here
for when it returns. -/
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

end AsmExternal.IntProfile
