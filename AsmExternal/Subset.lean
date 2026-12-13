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
# The integer profile `int-v1` (ISA baseline x86-64-v1)

`IntProfile.admits p entry` is the subset check of `docs/soundness.md`, §6. It is a Boolean
function, and the attribute has the kernel evaluate it on the frozen literal
(`foo._asm_subset : IntProfile.admits lit entry = true := Eq.refl true`). So its *code* is not
trusted, only its meaning.

An admitted program:
- starts with its entry label, and its last instruction is `ret`. Labels after that instruction are
  allowed (clang's `.Lfunc_end0`), but nothing may refer to them;
- contains only labels and admitted instructions (no data directives): register operands only (no
  memory operands at all), no write to `rsp`, no high-byte registers, immediates that fit their
  operand width, shift counts whose masked value is non-zero, 64-bit addressing, no vector
  instructions, nothing outside x86-64-v1, no `call`, no indirect `jmp`, no alignment directive;
- is closed (every label it refers to is defined in it), and defines each label once;
- has only labels that are plain assembler identifiers (`labelOk`), since the assembly printer
  copies them into the source verbatim.

`IntProfile.reject?` explains, in compiled code, why a program is not admitted. The attribute
reports its message, located at the declaration, before asking the kernel.
-/

@[expose] public section

namespace AsmExternal.IntProfile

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

/-- The masked count (`count & 31`, or `& 63` at 64 bits) of an immediate must be non-zero, and a
`%cl` count is not allowed at 32 bits. -/
def count (w : Width) : ShiftCountExpr → Bool
  | .cl => w != .W32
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
  | .btc d s => rmWr d && wide w &&
      (match s with | .regOrMem m => rmRd m | .imm (.int64 i) => 0 ≤ i.toInt && i.toInt < 256 | _ => false)
  -- operation width fixed at W64 for the forms whose width index Kraken ignores
  | .cld | .jcc _ _ | .jrcxz _ | .ret | .nop 1 => w == .W64
  | .jmp (.rel (.sub (.label _) .after_current_instruction)) => w == .W64
  | _ => false                                  -- includes `xchg`

def instr : Instr → Bool
  | .regular .W64 _ o => op o        -- 64-bit addressing only (no `addr32` prefix)
  | _ => false                       -- every `Instr.avx`

def directive : Directive → Bool
  | .label _ => true
  | .instr i => instr i
  | .byteArray _ | .word _ _ => false

def isLabel : Directive → Bool | .label _ => true | _ => false
def isRet : Directive → Bool | .instr (.regular .W64 .W64 .ret) => true | _ => false

/-- Labels after the last instruction (for example clang's `.Lfunc_end0`). -/
def trailingLabels (p : Program) : List Kraken.Label :=
  Kraken.Program.labels (p.reverse.takeWhile isLabel)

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

def admits (p : Program) (entry : Kraken.Label) : Bool :=
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((p.reverse.dropWhile isLabel).head?.map isRet).getD false &&  -- the last instruction is `ret`
  (trailingLabels p).all (· ∉ p.usedLabels) &&                    -- nothing jumps past it
  p.all directive &&
  p.usedLabels.all (· ∈ Kraken.Program.labels p) &&               -- closed
  ((Kraken.Program.labels p).Nodup &&
    (Kraken.Program.labels p).all labelOk)                        -- printable as identifiers

/-! ## Diagnostics

Not trusted, and not part of the check: these functions only explain why `admits` is `false`. -/

def memReason : String :=
  "memory operands are not allowed (the only memory access is the final `ret`)"

def highReason : String := "`%ah`, `%bh`, `%ch` and `%dh` are not supported"

def regReason {w} (write : Bool) : Reg w → Option String
  | .low .rsp _ => if write then some "`rsp` may not be written" else none
  | .low _ _ => none
  | _ => some highReason

def rmReason {w} (write : Bool) : RegOrMem w → Option String
  | .reg r => regReason write r
  | .mem _ => some memReason

def immReason (w : Width) : ConstExpr → Option String
  | .int64 i => if immFits w i then none else
      some s!"immediate {i.toInt} does not fit in {w.bits} bits"
  | _ => some "immediates must be integers (no labels or address expressions)"

def srcReason {w} : Operand w → Option String
  | .regOrMem m => rmReason false m
  | .imm c => immReason w c

def countReason (w : Width) : ShiftCountExpr → Option String
  | .cl => if w == .W32 then some "a possibly-zero shift count is not supported at 32 bits" else none
  | .imm8 (.int64 i) =>
    if !(0 ≤ i.toInt && i.toInt < 256) then some s!"shift count {i.toInt} does not fit in 8 bits"
    else if (i.toInt.toNat &&& (if w == .W64 then 63 else 31)) == 0 then
      some s!"shift count {i.toInt} is 0 after masking"
    else none
  | .imm8 _ => some "shift counts must be integers"

/-- The first reason found among `rs`. -/
def firstReason (rs : List (Option String)) : Option String := rs.findSome? id

def baselineReason (mnemonic : String) : Option String :=
  some s!"`{mnemonic}` is not in the x86-64-v1 baseline"

/-- Why the operation `o` is not admitted, as far as a specific reason is known. -/
def opReason {w} (mnemonic : String) : Operation w → Option String
  | .mov d s => firstReason [rmReason true d, match s with
      | .imm (.int64 i) => if w == .W64 then none else immReason w (.int64 i)
      | s => srcReason s]
  | .add d s | .adc d s | .sub d s | .sbb d s | .and d s | .or d s | .xor d s =>
      firstReason [rmReason true d, srcReason s]
  | .cmp a b | .test a b => firstReason [rmReason false a, srcReason b]
  | .movsx d s | .movzx d s => firstReason [rmReason true d, rmReason false s]
  | .cmovcc _ d s => firstReason [regReason true d, rmReason false s]
  | .setcc _ d => rmReason true d
  | .lea d a => firstReason [regReason true d, if leaAddr a then none else
      some "a `lea` address may not use `%rip`, index `%rsp`, or a symbolic displacement"]
  | .inc d | .dec d | .neg d | .not d => rmReason true d
  | .mul s | .imul1 s | .div s | .idiv s => rmReason false s
  | .imul d a b => firstReason [d.bind (rmReason true), rmReason (d.isNone) a, srcReason b]
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c =>
      firstReason [rmReason true d, countReason w c]
  | .shld d s c | .shrd d s c => firstReason [rmReason true d, regReason false s, countReason w c]
  | .bswap d => regReason true d
  | .btc d s => firstReason [rmReason true d, srcReason s]
  | .push _ | .pop _ => some s!"`{mnemonic}` accesses memory and moves `rsp`"
  | .movs _ | .stos _ => some "string instructions access memory"
  | .prefetch _ _ => some "`prefetch` has a memory operand"
  | .call _ => some "`call` is not supported: routines must be leaf routines"
  | .jmp _ => some "indirect jumps are not supported (only `jmp label`)"
  | .xchg _ _ => some "`xchg` is not supported in the integer profile"
  | .adcx _ _ | .adox _ _ | .mulx _ _ _ | .tzcnt _ _ | .lzcnt _ _ | .popcnt _ _ | .rorx _ _ _
  | .shlx _ _ _ | .shrx _ _ _ | .sarx _ _ _ => baselineReason mnemonic
  | .bsf _ _ | .bsr _ _ => some s!"`{mnemonic}` is not supported (its result for a zero input is \
      undefined in the SDM, but defined in Kraken)"
  | .std => some "`std` is not supported (the direction flag stays clear)"
  | .nop _ => some "only the one-byte `nop` is supported"
  | .nopalign _ _ => some "alignment directives are not allowed inside a routine: GNU as may \
      emit any number of padding bytes for them"
  | .cld | .jcc _ _ | .jrcxz _ | .ret => none

/-- Why the instruction `i` is not admitted. -/
def instrReason (i : Instr) : String :=
  match i with
  | .avx .. => "vector instructions are not in the integer profile"
  | .regular aw _ o =>
    if aw != .W64 then "only 64-bit addressing is supported" else
    let mnemonic := ((Kraken.X64.ATT.instr i).splitOn " ").headD ""
    (opReason mnemonic o).getD s!"this form of `{mnemonic}` is not supported"

/-- Why `admits p entry` is `false`, or `none` if it is `true`. -/
def reject? (p : Program) (entry : Kraken.Label) : Option String := Id.run do
  for h : k in [0:p.length] do
    match p[k] with
    | .label l =>
      unless labelOk l do
        return some s!"directive {k}: the label {repr l} is not an assembler identifier \
          (`[A-Za-z_][A-Za-z0-9_]*` or `.L[A-Za-z0-9_]+`)"
    | .byteArray _ | .word _ _ =>
      return some "data directives are not supported in the integer profile"
    | .instr i =>
      unless instr i do
        if let .regular .W64 _ (.nopalign ..) := i then
          return some s!"alignment directives are not allowed inside a routine (directive {k}, \
            `{Kraken.X64.ATT.instr i}`): GNU as may emit any number of padding bytes for them"
        return some s!"directive {k} (`{Kraken.X64.ATT.instr i}`) is outside the integer \
          profile: {instrReason i}"
  unless p.head? == some (.label entry) do
    return some s!"the entry label `{entry}` must be the first directive of the program"
  unless ((p.reverse.dropWhile isLabel).head?.map isRet).getD false do
    return some "the program must end in `ret`"
  if let some l := (trailingLabels p).find? (· ∈ p.usedLabels) then
    return some s!"label `{l}` follows the last instruction, so jumping to it falls off the end \
      of the routine"
  if let some l := p.usedLabels.find? (· ∉ Kraken.Program.labels p) then
    return some s!"the program refers to label `{l}`, which it does not define"
  let labels := Kraken.Program.labels p
  for h : k in [0:labels.length] do
    if labels[k] ∈ labels.drop (k + 1) then
      return some s!"the program has no well-formed layout: label `{labels[k]}` is defined \
        more than once"
  if admits p entry then return none
  return some "the program is outside the integer profile"

end AsmExternal.IntProfile
