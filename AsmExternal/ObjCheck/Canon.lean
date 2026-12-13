/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Emit

/-!
# The comparison representation (`docs/soundness.md` §9.2)

The object check compares each decoded instruction with the corresponding instruction of the
certified literal, both translated to `NInstr`. `NInstr` is `Instr` restricted to the integer
profile, and differs from it exactly here:

- **Immediates** of `Operand` positions (`mov`, the binary operations, `cmp`, `test`, the
  three-operand `imul`, `btc`) are their effective bits at the operation width:
  `i.toBitVec.truncate w.bits`. Kraken reads them only through that truncation
  (`AsmExternal.ObjCheck.imm_interp_congr` and the instruction-level lemmas in `Congr.lean`).
- **Shift counts** are their low 8 bits, which is all Kraken reads (`count_interp_congr`). The
  count-1 forms that LLVM prints without a count are parsed as count 1.
- **Widthless forms** (`ret`, `jcc`, `jmp`, `jrcxz`, `cld`, `nop`) carry no width: the profile fixes
  their width index to `W64`.
- **Branch targets** are offsets in the section, under the physical layout.

Everything else compares exactly, including the register widths, the `lea` displacement and the
`movsx`/`movzx` source width.
-/

public section

namespace AsmExternal.ObjCheck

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
  | cld
  | nop
  | ret
  | jcc (cc : CondCode) (target : Nat)
  | jrcxz (target : Nat)
  | jmp (target : Nat)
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
  | .cld => return .cld
  | .nop _ => return .nop
  | .ret => return .ret
  | .jcc cc l => return .jcc cc (← addr l)
  | .jrcxz l => return .jrcxz (← addr l)
  | .jmp (.rel (.sub (.label l) .after_current_instruction)) => return .jmp (← addr l)
  | o => throw s!"`{opName o}` is not in the integer profile"

def canonInstr (addr : Label → Except String Nat) : Instr → Except String NInstr
  | .regular .W64 _ o => canonOp addr o
  | i => do admitInstr i; throw "unsupported instruction"

end

end AsmExternal.ObjCheck
