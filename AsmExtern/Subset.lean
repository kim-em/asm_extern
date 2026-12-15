/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.LabelSet
public import Kraken.X64.PrintATT
public import Kraken.X64.SysV

/-!
# The integer rows of the profile

`Profile.intInstr` admits the integer instructions of the profile (`AsmExtern.Profile`) that need
no memory: register operands only, no write to `rsp`, no high-byte registers, immediates that fit
their operand width, immediate shift counts whose masked value is non-zero, 64-bit addressing,
nothing outside x86-64-v1, no `call`, no indirect `jmp`, no `xchg`, no `btc`, no alignment
directive. `Profile.labelOk` is the check that a label is a plain assembler identifier, since the
assembly printer copies labels into the source verbatim.
-/

@[expose] public section

namespace AsmExtern.Profile

/-- A register operand that may be read: any low register (high-byte registers are rejected). -/
def rd {w} : Reg w → Bool
  | .low _ _ => true
  | _ => false

/-- A register operand that may be written: a low register other than `rsp`/`esp`/`sp`/`spl`. -/
def wr {w} : Reg w → Bool
  | .low .rsp _ => false
  | .low _ _ => true
  | _ => false

/-- Immediates are plain integers in the range the encoding (and GNU `as`) accepts for `w`. -/
def immFits (w : Width) (i : Int64) : Bool :=
  let v := i.toInt
  match w with
  | .W8 => -128 ≤ v && v < 256
  | .W16 => -32768 ≤ v && v < 65536
  | .W32 => -2147483648 ≤ v && v < 4294967296
  | .W64 => -2147483648 ≤ v && v < 2147483648   -- imm32, sign-extended

def imm (w : Width) : ConstExpr → Bool
  | .int64 i => immFits w i
  | _ => false

/-- `RegOrMem` operands must be registers: no memory operands at all. -/
def rmRd {w} : RegOrMem w → Bool | .reg r => rd r | .mem _ => false
def rmWr {w} : RegOrMem w → Bool | .reg r => wr r | .mem _ => false

def src {w} : Operand w → Bool
  | .regOrMem m => rmRd m
  | .imm c => imm w c

/-- The masked count (`count & 31`, or `& 63` at 64 bits) of an immediate must be non-zero. A
`%cl` count is allowed at every width: the manuals settle the one case in question, a zero count at
32 bits (Q16, `AsmExtern.Access.Rows`). -/
def count (w : Width) : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 (.int64 i) => 0 ≤ i.toInt && i.toInt < 256 &&
      (i.toInt.toNat &&& (if w == .W64 then 63 else 31)) != 0
  | .imm8 _ => false

/-- `lea` computes an address but does not access memory: register or absent base (no `%rip`),
index other than `rsp` (not encodable), integer displacement. -/
def leaAddr (a : AddrExpr) : Bool :=
  (match a.base with | none | some (.reg _) => true | some .rip => false) &&
  (match a.idx with | none => true | some ⟨r, _⟩ => r != .rsp) &&
  (match a.disp with | .int64 i => immFits .W64 i | _ => false)

def wide (w : Width) : Bool := w == .W16 || w == .W32 || w == .W64

def op {w} : Operation w → Bool
  -- `mov` to a register is the one instruction with a full 64-bit immediate (`movabs`)
  | .mov d (.imm (.int64 i)) => rmWr d && (w == .W64 || immFits w i)
  | .mov d s => rmWr d && src s
  | .movsx (w' := w') d s | .movzx (w' := w') d s =>
      rmWr d && rmRd s && (w' == .W8 && wide w || w' == .W16 && (w == .W32 || w == .W64))
  | .cmovcc _ d s => wr d && rmRd s && wide w
  | .setcc _ d => rmWr d && w == .W8
  | .lea d a => wr d && (w == .W32 || w == .W64) && leaAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s => rmWr d && src s
  | .cmp a b | .test a b => rmRd a && src b
  | .inc d | .dec d | .neg d => rmWr d
  | .mul s | .imul1 s | .div s | .idiv s => rmRd s
  | .imul none a b => wide w && rmWr a && (match b with | .regOrMem m => rmRd m | .imm _ => false)
  | .imul (some d) a b => wide w && rmWr d && rmRd a && (match b with | .imm c => imm w c | _ => false)
  | .and d s | .or d s | .xor d s => rmWr d && src s
  | .not d => rmWr d
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c => rmWr d && count w c
  | .shld d s c | .shrd d s c => wide w && rmWr d && rd s && count w c
  | .bswap d => wr d && (w == .W32 || w == .W64)
  | .bsf d s | .bsr d s => wr d && rmRd s && wide w
  -- operation width fixed at W64 for the forms whose width index Kraken ignores
  | .cld | .jcc _ _ | .jrcxz _ | .ret | .nop 1 => w == .W64
  | .jmp (.rel (.sub (.label _) .after_current_instruction)) => w == .W64
  | _ => false                                  -- includes `xchg` and `btc`

def intInstr : Instr → Bool
  | .regular .W64 _ o => op o        -- 64-bit addressing only (no `addr32` prefix)
  | _ => false                       -- every `Instr.avx`

def isLabel : Directive → Bool | .label _ => true | _ => false
def isRet : Directive → Bool | .instr (.regular .W64 .W64 .ret) => true | _ => false

/-- A character that may continue a label: ASCII letter, digit or `_`. -/
def labelChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- A label is a plain assembler identifier, `[A-Za-z_][A-Za-z0-9_]*`, or a local one,
`.L[A-Za-z0-9_]+` (as clang emits). Labels are printed verbatim into the assembler source, so any
other character (a line break, `;`, `#`, a quote) could add text that the literal does not
contain, and names such as `.` or `1` mean something else to the assembler. -/
def labelOk (l : Kraken.Label) : Bool :=
  match l.toList with
  | '.' :: 'L' :: c :: cs => (c :: cs).all labelChar
  | c :: cs => (labelChar c && !('0' ≤ c && c ≤ '9')) && cs.all labelChar
  | [] => false

end AsmExtern.Profile
