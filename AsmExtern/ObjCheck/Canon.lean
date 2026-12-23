/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Emit

/-!
# The comparison representation

The object check compares each decoded instruction with the corresponding instruction of the
certified literal, both translated to `NInstr`. `NInstr` is `Instr` restricted to the integer
profile, and differs from it exactly here:

- **Immediates** of `Operand` positions (`mov`, the binary operations, `cmp`, `test`, the
  three-operand `imul`, `btc`) are their effective bits at the operation width:
  `i.toBitVec.truncate w.bits`. Kraken reads them only through that truncation
  (`AsmExtern.ObjCheck.imm_interp_congr` and the instruction-level lemmas in `Congr.lean`).
- **Shift counts** are their low 8 bits, which is all Kraken reads (`count_interp_congr`). The
  count-1 forms that LLVM prints without a count are parsed as count 1.
- **Widthless forms** (`ret`, `jcc`, `jmp`, `jrcxz`, `cld`, `nop`) carry no width: the profile fixes
  their width index to `W64`.
- **Branch targets** are offsets in the section, under the physical layout.
- **SSE rows** are `NInstr.sse op d s`: the AT&T mnemonic (`movd`
  or `movq` for `movIn`/`movOut` by width, and the `cvtsi2ss`/`cvtsi2sd` mnemonic without its
  suffix), the destination and the source in Kraken's order, each an xmm register, a
  general-purpose register at its width, or a constant `L(%rip)` given by its target: the offset
  of `L` in the physical layout (in the object, `next + disp`). The mnemonic and the operand kinds
  together determine the Kraken constructor: `movq` is `movq` (xmm, xmm), `movIn .W64` (xmm,
  64-bit register or constant) or `movOut .W64` (64-bit register, xmm), and likewise `movd` at 32
  bits.

- **Indexed loads**: an indexed source `disp(%base,%index,scale)` of a
  SSE row is `NX.mem` with its `NAddr` (base, index, scale in bytes, displacement), compared
  exactly. A 32- or 64-bit `mov` from memory into a register is `NInstr.load w d s`, with `s` a
  constant (`NX.rip`, by target) or an indexed address (`NX.mem`).
- **Stack slots**: `disp(%rsp)` is `NX.mem` with base `rsp`, compared exactly.
  A `mov` of any width from a stack slot into a register is `NInstr.load`, a `mov` from a register
  into a stack slot `NInstr.store w d s`, a `mov` of an immediate into a stack slot
  `NInstr.storeImm w d bits` (effective bits, as above), and `movss`/`movsd` from an xmm register
  into a stack slot `NInstr.sse` with the slot as destination.
- **Stores to indexed addresses** (the store row, an in-place routine's only): a `mov` from a
  register or of an immediate into `disp(%base,%index,scale)` is `NInstr.store` or
  `NInstr.storeImm`, with the address an `NX.mem` compared exactly, as for a stack slot.
- **Moves of `rsp`**: `pushq %reg` is `NInstr.push`, `popq %reg` is `NInstr.pop`, and
  `subq $c, %rsp` and `addq $c, %rsp` are `NInstr.bin` with destination `rsp`.
- **Integer rows with a memory source** (`Profile.aluLoad`): `NInstr.binLoad op w d s` for
  `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor` from memory into a register and `cmp` of a
  register with memory, `NInstr.binMem op w a s` for `cmp` and `test` of memory with a register or an immediate
  (by its effective bits), and `NInstr.imul2Load` and `NInstr.imul3Load` for `imul`; the memory
  operand is an `NX` as for a load.
- **Capability rows** (`Profile.capOp`): `NInstr.mulx hi lo s` and `NInstr.adx overflow d s`
  (`adcx`, `adox`), with the registers at their width (so a 32-bit form differs from the 64-bit
  one) and the source an `NX`: a register (`NX.gpr`), a constant or an indexed or stack address.
- **`leaq L(%rip), %reg`** with `L` a data label is `NInstr.leaRip d target`, with the target the
  offset of `L` in the physical layout (in the object, `next + disp`), as for a RIP-relative load.

Everything else compares exactly, including the register widths, the `lea` displacement and the
`movsx`/`movzx` source width.
-/

public section

namespace AsmExtern.ObjCheck

/-- A low general-purpose register at a width. -/
structure NReg where
  reg : Reg64
  width : Width
  deriving DecidableEq, Repr

inductive NSrc
  | reg (r : NReg)
  /-- Effective bits, `0 ≤ bits < 2 ^ width`. -/
  | imm (bits : Nat)
  deriving DecidableEq, Repr

inductive NCount
  | cl
  /-- The low 8 bits of the count. -/
  | imm (n : Nat)
  deriving DecidableEq, Repr

/-- A `lea` address: 64-bit base and index registers, the index scale in bytes, and the
displacement. -/
structure NAddr where
  base : Option Reg64
  index : Option (Reg64 × Nat)
  disp : Int
  deriving DecidableEq, Repr

inductive BinOp | add | adc | sub | sbb | and | or | xor | cmp | test | btc
  deriving DecidableEq, Repr

inductive UnOp | inc | dec | neg | not | mul | imul1 | div | idiv
  deriving DecidableEq, Repr

inductive ShOp | shl | shr | sar | rol | ror | rcl | rcr
  deriving DecidableEq, Repr

/-- An operand of an SSE row. -/
inductive NX
  /-- `%xmm<n>`. -/
  | xmm (n : Nat)
  | gpr (r : NReg)
  /-- A RIP-relative constant, by its target offset in the section. -/
  | rip (target : Nat)
  /-- An indexed address `disp(%base,%index,scale)`, compared exactly. -/
  | mem (a : NAddr)
  deriving DecidableEq, Repr

/-- Normalised instructions. Operands are in Kraken's order (destination first). -/
inductive NInstr
  | mov (w : Width) (d : NReg) (s : NSrc)
  | movx (signExtend : Bool) (w w' : Width) (d s : NReg)
  | setcc (cc : CondCode) (d : NReg)
  | cmovcc (cc : CondCode) (w : Width) (d s : NReg)
  | lea (w : Width) (d : NReg) (a : NAddr)
  | bin (op : BinOp) (w : Width) (d : NReg) (s : NSrc)
  | un (op : UnOp) (w : Width) (d : NReg)
  | imul2 (w : Width) (d s : NReg)
  | imul3 (w : Width) (d s : NReg) (imm : Nat)
  | sh (op : ShOp) (w : Width) (d : NReg) (c : NCount)
  | dsh (left : Bool) (w : Width) (d s : NReg) (c : NCount)
  | bswap (w : Width) (d : NReg)
  /-- `bsf` (`reverse` false) or `bsr` (`reverse` true). -/
  | bitScan (reverse : Bool) (w : Width) (d s : NReg)
  | cld
  | nop
  | ret
  | jcc (cc : CondCode) (target : Nat)
  | jrcxz (target : Nat)
  | jmp (target : Nat)
  | sse (op : String) (d s : NX)
  /-- A `mov` from memory into a register: the source is `.rip target` or `.mem a` (32 or 64
  bits), or a stack slot `.mem a` with base `rsp` (any width). -/
  | load (w : Width) (d : NReg) (s : NX)
  /-- A `mov` from a register into a stack slot: the destination is `.mem a`
  with base `rsp`. -/
  | store (w : Width) (d : NX) (s : NReg)
  /-- A `mov` of an immediate (its effective bits) into a stack slot `.mem a` with base `rsp`. -/
  | storeImm (w : Width) (d : NX) (bits : Nat)
  /-- `pushq` of a 64-bit register. -/
  | push (r : NReg)
  /-- `popq` into a 64-bit register. -/
  | pop (r : NReg)
  /-- `leaq L(%rip), %reg`, by the target offset of `L` in the section. -/
  | leaRip (d : NReg) (target : Nat)
  /-- An integer row with a memory source into a register (`add`, `sub`, `and`, `or`, `xor`), or
  `cmp` of a register with memory: the register, then the memory operand. -/
  | binLoad (op : BinOp) (w : Width) (d : NReg) (s : NX)
  /-- `cmp` or `test` of memory with a register or an immediate. -/
  | binMem (op : BinOp) (w : Width) (a : NX) (s : NSrc)
  /-- Two-operand `imul` of a register by memory. -/
  | imul2Load (w : Width) (d : NReg) (s : NX)
  /-- Three-operand `imul` of memory by an immediate (its effective bits) into a register. -/
  | imul3Load (w : Width) (d : NReg) (s : NX) (imm : Nat)
  /-- `mulx` (a capability row, `Profile.capOp`): the high and the low destination, then the
  source, a register (`NX.gpr`) or a memory operand as for a load. -/
  | mulx (hi lo : NReg) (s : NX)
  /-- `adcx` (`overflow` false) or `adox` (`overflow` true), capability rows: the destination,
  then the source, as for `mulx`. -/
  | adx (overflow : Bool) (d : NReg) (s : NX)
  deriving DecidableEq, Repr

/-- The effective bits of an integer at width `w`. -/
def effBits (w : Width) (v : Int) : Nat := (BitVec.ofInt w.bits v).toNat

/-! ## From the literal -/

section
open Emit

private def nreg {w} : Reg w → Except String NReg
  | .low r w => pure ⟨r, w⟩
  | _ => throw "`%ah`, `%bh`, `%ch` and `%dh` are not supported"

private def nrm {w} : RegOrMem w → Except String NReg
  | .reg r => nreg r
  | .mem _ => throw "memory operands are not allowed"

private def nsrc {w} : Operand w → Except String NSrc
  | .regOrMem m => .reg <$> nrm m
  | .imm (.int64 i) => pure (.imm (i.toBitVec.truncate w.bits).toNat)
  | .imm _ => throw "immediates must be integers"

private def ncount : ShiftCountExpr → Except String NCount
  | .cl => pure .cl
  | .imm8 (.int64 i) => pure (.imm (i.toBitVec.truncate 8).toNat)
  | .imm8 _ => throw "shift counts must be integers"

private def naddr (a : AddrExpr) : Except String NAddr := do
  let base ← match a.base with
    | none => pure none
    | some (.reg r) => pure (some r)
    | some .rip => throw "`%rip`-relative addresses are not allowed"
  let disp ← match a.disp with
    | .int64 i => pure i.toInt
    | _ => throw "displacements must be integers"
  pure ⟨base, a.idx.map fun ⟨r, sc⟩ => (r, sc.bytes), disp⟩

/-- Translate an operation of the literal, with each label replaced by its address `addr l` in the
physical layout. Accepts exactly the forms the emitter prints (`Emit.admitOp`). -/
def canonOp {w} (addr : Label → Except String Nat) (o : Operation w) : Except String NInstr := do
  admitOp o
  match o with
  | .mov d s => return .mov w (← nrm d) (← nsrc s)
  | .movsx (w' := w') d s => return .movx true w w' (← nrm d) (← nrm s)
  | .movzx (w' := w') d s => return .movx false w w' (← nrm d) (← nrm s)
  | .setcc cc d => return .setcc cc (← nrm d)
  | .cmovcc cc d s => return .cmovcc cc w (← nreg d) (← nrm s)
  | .lea d a => return .lea w (← nreg d) (← naddr a)
  | .add d s => return .bin .add w (← nrm d) (← nsrc s)
  | .adc d s => return .bin .adc w (← nrm d) (← nsrc s)
  | .sub d s => return .bin .sub w (← nrm d) (← nsrc s)
  | .sbb d s => return .bin .sbb w (← nrm d) (← nsrc s)
  | .and d s => return .bin .and w (← nrm d) (← nsrc s)
  | .or d s => return .bin .or w (← nrm d) (← nsrc s)
  | .xor d s => return .bin .xor w (← nrm d) (← nsrc s)
  | .cmp a b => return .bin .cmp w (← nrm a) (← nsrc b)
  | .test a b => return .bin .test w (← nrm a) (← nsrc b)
  | .btc d s => return .bin .btc w (← nrm d) (← nsrc s)
  | .inc d => return .un .inc w (← nrm d)
  | .dec d => return .un .dec w (← nrm d)
  | .neg d => return .un .neg w (← nrm d)
  | .not d => return .un .not w (← nrm d)
  | .mul s => return .un .mul w (← nrm s)
  | .imul1 s => return .un .imul1 w (← nrm s)
  | .div s => return .un .div w (← nrm s)
  | .idiv s => return .un .idiv w (← nrm s)
  | .imul none a (.regOrMem b) => return .imul2 w (← nrm a) (← nrm b)
  | .imul (some d) a (.imm (.int64 i)) =>
      return .imul3 w (← nrm d) (← nrm a) (i.toBitVec.truncate w.bits).toNat
  | .shl d c => return .sh .shl w (← nrm d) (← ncount c)
  | .shr d c => return .sh .shr w (← nrm d) (← ncount c)
  | .sar d c => return .sh .sar w (← nrm d) (← ncount c)
  | .rol d c => return .sh .rol w (← nrm d) (← ncount c)
  | .ror d c => return .sh .ror w (← nrm d) (← ncount c)
  | .rcl d c => return .sh .rcl w (← nrm d) (← ncount c)
  | .rcr d c => return .sh .rcr w (← nrm d) (← ncount c)
  | .shld d s c => return .dsh true w (← nrm d) (← nreg s) (← ncount c)
  | .shrd d s c => return .dsh false w (← nrm d) (← nreg s) (← ncount c)
  | .bswap d => return .bswap w (← nreg d)
  | .bsf d s => return .bitScan false w (← nreg d) (← nrm s)
  | .bsr d s => return .bitScan true w (← nreg d) (← nrm s)
  | .cld => return .cld
  | .nop _ => return .nop
  | .ret => return .ret
  | .jcc cc l => return .jcc cc (← addr l)
  | .jrcxz l => return .jrcxz (← addr l)
  | .jmp (.rel (.sub (.label l) .after_current_instruction)) => return .jmp (← addr l)
  | o => throw s!"`{opName o}` is not in the profile"

/-- The number of a vector register, written out independently of the emitter's `mmIndex`. -/
private def mmNum (r : RegMm) : Nat :=
  [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15].idxOf r

private def nx : AvxReg .W128 → Except String NX
  | .xmm r => if mmNum r < 16 then pure (.xmm (mmNum r)) else
      throw "`%xmm16`–`%xmm31` are not in the profile"

private def nconst (addr : Label → Except String Nat) (a : AddrExpr) : Except String NX :=
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ => .rip <$> addr l
  | ⟨some (.reg _), _, _⟩ => .mem <$> naddr a
  | _ => throw "a memory operand must be a constant `L(%rip)` or an indexed address"

private def nxm (addr : Label → Except String Nat) : AvxRegOrMem .W128 → Except String NX
  | .avx r => nx r
  | .mem a => nconst addr a

private def ngm (addr : Label → Except String Nat) {n : Width} : RegOrMem n → Except String NX
  | .reg r => .gpr <$> nreg r
  | .mem a => nconst addr a

/-- Translate an SSE row of the literal (the literal is admitted, `Emit.admitProgram`, before
any instruction is translated). -/
def canonSse (addr : Label → Except String Nat) (o : AvxOperation .W128) :
    Except String NInstr := do
  let xx (m : String) (d : AvxReg .W128) (s : AvxRegOrMem .W128) : Except String NInstr := do
    return .sse m (← nx d) (← nxm addr s)
  let mv (n : Width) : String := if n == .W64 then "movq" else "movd"
  match o with
  | .movScalar _ (.avx d) s => xx (avxName o) d s
  | .movScalar _ (.mem a) (.avx s) => return .sse (avxName o) (← nconst addr a) (← nx s)
  | .movaps (.avx d) s => xx "movaps" d s
  | .movapd (.avx d) s => xx "movapd" d s
  | .movdqu (.avx d) s => xx "movdqu" d s
  | .movdqa (.avx d) s => xx "movdqa" d s
  | .pcmpeqb (.avx d) s => xx "pcmpeqb" d s
  | .pmovmskb _ d s => return .sse "pmovmskb" (.gpr (← nreg d)) (← nx s)
  | .andps (.avx d) (.avx s) => return .sse "andps" (← nx d) (← nx s)
  | .andpd (.avx d) (.avx s) => return .sse "andpd" (← nx d) (← nx s)
  | .andnps (.avx d) (.avx s) => return .sse "andnps" (← nx d) (← nx s)
  | .andnpd (.avx d) (.avx s) => return .sse "andnpd" (← nx d) (← nx s)
  | .orps (.avx d) (.avx s) => return .sse "orps" (← nx d) (← nx s)
  | .orpd (.avx d) (.avx s) => return .sse "orpd" (← nx d) (← nx s)
  | .xorps (.avx d) (.avx s) => return .sse "xorps" (← nx d) (← nx s)
  | .xorpd (.avx d) (.avx s) => return .sse "xorpd" (← nx d) (← nx s)
  | .movq d s => return .sse "movq" (← nx d) (← nx s)
  | .movIn n d s => return .sse (mv n) (← nx d) (← ngm addr s)
  | .movOut n (.reg d) s => return .sse (mv n) (.gpr (← nreg d)) (← nx s)
  | .adds _ d s | .subs _ d s | .muls _ d s | .divs _ d s | .sqrts _ d s | .mins _ d s
  | .maxs _ d s | .cvts2s _ d s | .ucomis _ d s | .comis _ d s => xx (avxName o) d s
  | .cvtsi2s _ _ d (.reg s) => return .sse (avxName o) (← nx d) (.gpr (← nreg s))
  | .cvtts2si _ _ d s => return .sse (avxName o) (.gpr (← nreg d)) (← nxm addr s)
  | o => throw s!"`{avxName o}` is outside the profile"

/-- Translate an integer row with a memory source (`Profile.aluLoad`; the literal is admitted
first). -/
def canonAluLoad {w} (addr : Label → Except String Nat) (o : Operation w) :
    Except String NInstr := do
  let m (a : AddrExpr) := nconst addr a
  match o with
  | .add d (.regOrMem (.mem a)) => return .binLoad .add w (← nrm d) (← m a)
  | .adc d (.regOrMem (.mem a)) => return .binLoad .adc w (← nrm d) (← m a)
  | .sub d (.regOrMem (.mem a)) => return .binLoad .sub w (← nrm d) (← m a)
  | .sbb d (.regOrMem (.mem a)) => return .binLoad .sbb w (← nrm d) (← m a)
  | .and d (.regOrMem (.mem a)) => return .binLoad .and w (← nrm d) (← m a)
  | .or d (.regOrMem (.mem a)) => return .binLoad .or w (← nrm d) (← m a)
  | .xor d (.regOrMem (.mem a)) => return .binLoad .xor w (← nrm d) (← m a)
  | .cmp (.reg r) (.regOrMem (.mem a)) => return .binLoad .cmp w (← nreg r) (← m a)
  | .cmp (.mem a) b => return .binMem .cmp w (← m a) (← nsrc b)
  | .test (.mem a) b => return .binMem .test w (← m a) (← nsrc b)
  | .imul none d (.regOrMem (.mem a)) => return .imul2Load w (← nrm d) (← m a)
  | .imul (some d) (.mem a) (.imm (.int64 i)) =>
    return .imul3Load w (← nrm d) (← m a) (i.toBitVec.truncate w.bits).toNat
  | o => throw s!"`{opName o}` with a memory operand is not in the profile"

/-- Whether an operation has a memory operand. -/
def memOperand {w} : Operation w → Bool
  | .add _ (.regOrMem (.mem _)) | .adc _ (.regOrMem (.mem _)) | .sub _ (.regOrMem (.mem _))
  | .sbb _ (.regOrMem (.mem _)) | .and _ (.regOrMem (.mem _))
  | .or _ (.regOrMem (.mem _)) | .xor _ (.regOrMem (.mem _)) | .cmp _ (.regOrMem (.mem _))
  | .cmp (.mem _) _ | .test (.mem _) _ | .imul _ _ (.regOrMem (.mem _)) | .imul _ (.mem _) _ =>
    true
  | _ => false

def canonInstr (addr : Label → Except String Nat) : Instr → Except String NInstr
  | .regular .W64 .W64 (.lea d ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩) =>
    return .leaRip (← nreg d) (← addr l)
  | .regular .W64 w (.mov (.reg d) (.regOrMem (.mem a))) =>
    return .load w (← nreg d) (← nconst addr a)
  | .regular .W64 w (.mov (.mem a) (.regOrMem (.reg r))) =>
    return .store w (← nconst addr a) (← nreg r)
  | .regular .W64 w (.mov (.mem a) (.imm (.int64 i))) =>
    return .storeImm w (← nconst addr a) (i.toBitVec.truncate w.bits).toNat
  | .regular .W64 .W64 (.push (.regOrMem (.reg r))) => return .push (← nreg r)
  | .regular .W64 .W64 (.pop (.reg r)) => return .pop (← nreg r)
  | .regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 i))) =>
    return .bin .sub .W64 ⟨.rsp, .W64⟩ (.imm (i.toBitVec.truncate 64).toNat)
  | .regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 i))) =>
    return .bin .add .W64 ⟨.rsp, .W64⟩ (.imm (i.toBitVec.truncate 64).toNat)
  | .regular .W64 _ (.mulx hi lo s) => return .mulx (← nreg hi) (← nreg lo) (← ngm addr s)
  | .regular .W64 _ (.adcx d s) => return .adx false (← nreg d) (← ngm addr s)
  | .regular .W64 _ (.adox d s) => return .adx true (← nreg d) (← ngm addr s)
  | .regular .W64 _ o => if memOperand o then canonAluLoad addr o else canonOp addr o
  | .avx .W64 .W128 o => canonSse addr o
  | .regular .. => throw "only 64-bit addressing is supported"
  | .avx .. => throw "only 128-bit vector instructions with 64-bit addressing are supported"

end

end AsmExtern.ObjCheck
