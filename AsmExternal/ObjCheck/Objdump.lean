/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.ObjCheck.Canon

/-!
# Reading `llvm-objdump` output (`docs/soundness.md` §9.2, `parse`)

`parseListing` reads the output of `llvm-objdump -d -z --no-print-imm-hex -j .text.S` (LLVM 15)
into offsets, raw bytes and instruction text. `parseInsn` reads one instruction's AT&T text, in
LLVM's spelling, into the comparison representation `NInstr`. It accepts only the forms the emitter
can produce and rejects everything else, including `(bad)`, `<unknown>` and every mnemonic outside
the integer profile (`xchg`, multi-byte `nop`s, memory operands, ...).

The register, condition-code and suffix tables here are written out independently of the
emitter's, so that a wrong entry in one is not cancelled by the same entry in the other.
-/

public section

namespace AsmExternal.ObjCheck

/-- One decoded instruction. `text` is the mnemonic and operands, without the `# imm = …`
comment. -/
structure Decoded where
  offset : Nat
  bytes : List UInt8
  text : String
  deriving Repr, Inhabited

/-- Instruction text for messages: the tab after the mnemonic becomes a space. -/
def display (text : String) : String := text.replace "\t" " "

/-! ## Small parsers -/

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- A non-empty string of lowercase hexadecimal digits. -/
def parseHex? (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => do let a ← acc; let d ← hexDigit? c; pure (16 * a + d)) (some 0)

/-- A decimal integer with an optional leading `-`, no leading `+`, no leading zeros. -/
def parseDec? (s : String) : Option Int :=
  let (neg, digits) := if s.startsWith "-" then (true, s.drop 1) else (false, s.toSlice)
  let digits := digits.toString
  if digits.isEmpty || !digits.all Char.isDigit || (digits.length > 1 && digits.startsWith "0") then
    none
  else
    let n : Int := digits.toNat!
    some (if neg then -n else n)

/-! ## The listing -/

/-- Read one instruction line, `   <hex offset>: <hex bytes> <padding>\t<text>`. -/
def parseLine (line : String) : Except String Decoded := do
  let bad := s!"unexpected line in the disassembly: `{line}`"
  let some colon := line.toList.idxOf? ':' | throw bad
  let offText := (line.take colon).toString.trimAscii.toString
  let rest := (line.drop (colon + 1)).toString
  let some offset := parseHex? offText | throw bad
  let some tab := rest.toList.idxOf? '\t' | throw bad
  let bytesText := (rest.take tab).toString.trimAscii.toString
  let text := (rest.drop (tab + 1)).toString
  let byteWords := (bytesText.splitOn " ").filter (· ≠ "")
  let mut bytes := []
  for w in byteWords do
    unless w.length == 2 do throw bad
    let some b := parseHex? w | throw bad
    bytes := bytes ++ [b.toUInt8]
  if bytes.isEmpty then throw bad
  -- Drop the `# imm = 0x…` comment that LLVM adds to large immediates; reject any other comment.
  let text ← match text.splitOn " # " with
    | [t] => pure t
    | [t, c] =>
      let v := (c.drop 8).toString
      if c.startsWith "imm = 0x" && !v.isEmpty && v.all (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F'))
      then pure t.trimAsciiEnd.toString
      else throw bad
    | _ => throw bad
  if text.contains '#' then throw bad
  return { offset, bytes, text }

/-- Read the whole `llvm-objdump` listing of section `.text.S` of the object `file`, for symbol
`S`. The non-empty lines must be exactly: the file header, the section header, the symbol header,
then one line per instruction. -/
def parseListing (sym file : String) (out : String) : Except String (Array Decoded) := do
  let lines := (out.splitOn "\n").filter (!·.trimAscii.isEmpty)
  match lines with
  | header :: secLine :: symbol :: insns =>
    unless header == s!"{file}:\tfile format elf64-x86-64" do
      throw s!"unexpected first line of the disassembly: `{header}`"
    unless secLine == s!"Disassembly of section .text.{sym}:" do
      throw s!"unexpected section line in the disassembly: `{secLine}`"
    unless symbol == s!"0000000000000000 <{sym}>:" do
      throw s!"unexpected symbol line in the disassembly: `{symbol}`"
    return (← insns.mapM parseLine).toArray
  | _ => throw s!"the disassembly has no symbol `{sym}` in section `.text.{sym}`"

/-! ## Instructions -/

/-- LLVM's AT&T register names, for the low registers only. -/
def regTable : List (String × Reg64 × Width) := [
  ("rax", .rax, .W64), ("rbx", .rbx, .W64), ("rcx", .rcx, .W64), ("rdx", .rdx, .W64),
  ("rsi", .rsi, .W64), ("rdi", .rdi, .W64), ("rsp", .rsp, .W64), ("rbp", .rbp, .W64),
  ("r8", .r8, .W64), ("r9", .r9, .W64), ("r10", .r10, .W64), ("r11", .r11, .W64),
  ("r12", .r12, .W64), ("r13", .r13, .W64), ("r14", .r14, .W64), ("r15", .r15, .W64),
  ("eax", .rax, .W32), ("ebx", .rbx, .W32), ("ecx", .rcx, .W32), ("edx", .rdx, .W32),
  ("esi", .rsi, .W32), ("edi", .rdi, .W32), ("esp", .rsp, .W32), ("ebp", .rbp, .W32),
  ("r8d", .r8, .W32), ("r9d", .r9, .W32), ("r10d", .r10, .W32), ("r11d", .r11, .W32),
  ("r12d", .r12, .W32), ("r13d", .r13, .W32), ("r14d", .r14, .W32), ("r15d", .r15, .W32),
  ("ax", .rax, .W16), ("bx", .rbx, .W16), ("cx", .rcx, .W16), ("dx", .rdx, .W16),
  ("si", .rsi, .W16), ("di", .rdi, .W16), ("sp", .rsp, .W16), ("bp", .rbp, .W16),
  ("r8w", .r8, .W16), ("r9w", .r9, .W16), ("r10w", .r10, .W16), ("r11w", .r11, .W16),
  ("r12w", .r12, .W16), ("r13w", .r13, .W16), ("r14w", .r14, .W16), ("r15w", .r15, .W16),
  ("al", .rax, .W8), ("bl", .rbx, .W8), ("cl", .rcx, .W8), ("dl", .rdx, .W8),
  ("sil", .rsi, .W8), ("dil", .rdi, .W8), ("spl", .rsp, .W8), ("bpl", .rbp, .W8),
  ("r8b", .r8, .W8), ("r9b", .r9, .W8), ("r10b", .r10, .W8), ("r11b", .r11, .W8),
  ("r12b", .r12, .W8), ("r13b", .r13, .W8), ("r14b", .r14, .W8), ("r15b", .r15, .W8)]

/-- LLVM's condition-code spellings. -/
def condTable : List (String × CondCode) := [
  ("o", .o), ("no", .no), ("b", .c), ("ae", .nc), ("e", .z), ("ne", .nz), ("be", .be), ("a", .a),
  ("s", .s), ("ns", .ns), ("p", .p), ("np", .np), ("l", .l), ("ge", .ge), ("le", .le), ("g", .g)]

def suffixWidth? : Char → Option Width
  | 'b' => some .W8 | 'w' => some .W16 | 'l' => some .W32 | 'q' => some .W64 | _ => none

def binTable : List (String × BinOp) := [
  ("add", .add), ("adc", .adc), ("sub", .sub), ("sbb", .sbb), ("and", .and), ("or", .or),
  ("xor", .xor), ("cmp", .cmp), ("test", .test), ("btc", .btc)]

def unTable : List (String × UnOp) := [
  ("inc", .inc), ("dec", .dec), ("neg", .neg), ("not", .not), ("mul", .mul), ("div", .div),
  ("idiv", .idiv)]

def shTable : List (String × ShOp) := [
  ("shl", .shl), ("shr", .shr), ("sar", .sar), ("rol", .rol), ("ror", .ror), ("rcl", .rcl),
  ("rcr", .rcr)]

/-- An AT&T operand, as printed by LLVM. -/
inductive Opnd
  | reg (r : NReg)
  | imm (v : Int)
  | addr (a : NAddr)
  | target (t : Nat)

def parseReg? (s : String) : Option NReg := do
  guard (s.startsWith "%")
  let (_, r, w) ← regTable.find? (·.1 == (s.drop 1).toString)
  pure ⟨r, w⟩

def parseReg64? (s : String) : Option Reg64 := do
  let r ← parseReg? s
  guard (r.width == .W64)
  pure r.reg

/-- `disp(base,index,scale)` and its abbreviations, or a bare `disp`. -/
def parseAddr? (s : String) : Option NAddr := do
  match s.splitOn "(" with
  | [disp] => pure ⟨none, none, ← parseDec? disp⟩
  | [disp, inner] =>
    guard (inner.endsWith ")")
    let disp ← if disp.isEmpty then pure 0 else parseDec? disp
    let parts := ((inner.dropEnd 1).toString).splitOn ","
    let base? (b : String) : Option (Option Reg64) :=
      if b.isEmpty then pure none else some <$> parseReg64? b
    match parts with
    | [b] => pure ⟨some (← parseReg64? b), none, disp⟩
    | [b, i] => pure ⟨← base? b, some (← parseReg64? i, 1), disp⟩
    | [b, i, sc] =>
      let sc ← parseDec? sc
      guard (sc == 2 || sc == 4 || sc == 8)
      pure ⟨← base? b, some (← parseReg64? i, sc.toNat), disp⟩
    | _ => none
  | _ => none

/-- Lowercase hexadecimal, as LLVM prints addresses. -/
def hexText (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- A branch target, `0x<hex> <S>` or `0x<hex> <S+0x<hex>>`, with the annotation naming `S` and the
same offset. -/
def parseTarget? (sym : String) (s : String) : Option Nat := do
  let [addr, label] := s.splitOn " " | none
  let t ← parseHex? ((addr.dropPrefix? "0x").map (·.toString) |>.getD "")
  guard (addr == s!"0x{hexText t}")
  guard (label == if t == 0 then s!"<{sym}>" else s!"<{sym}+0x{hexText t}>")
  pure t

def parseOpnd? (s : String) : Option Opnd :=
  if s.startsWith "%" then .reg <$> parseReg? s
  else if s.startsWith "$" then .imm <$> parseDec? (s.drop 1).toString
  else .addr <$> parseAddr? s

/-- The effective bits of a printed immediate at width `w`. The value must be a signed or unsigned
`w`-bit value, except at 64 bits (other than `movabsq`), where every immediate is a sign-extended
32-bit one, and LLVM prints the extended value: there it must be a signed 32-bit value. -/
def immBits (w : Width) (v : Int) (full : Bool := false) : Except String Nat := do
  if w == .W64 && !full then
    unless -(2 ^ 31 : Int) ≤ v && v < 2 ^ 31 do
      throw s!"immediate {v} is not a sign-extended 32-bit value"
  else
    unless -(2 ^ (w.bits - 1) : Int) ≤ v && v < 2 ^ w.bits do
      throw s!"immediate {v} is out of range for {w.bits} bits"
  return effBits w v

/-- Read one instruction's text (mnemonic, a tab, then the operands separated by `, `). -/
def parseInsn (sym : String) (text : String) : Except String NInstr := do
  let badMsg := s!"`{display text}` is not a form the emitter produces"
  let (mnem, opText) := match text.splitOn "\t" with
    | [m] => (m, "")
    | m :: rest => (m, "\t".intercalate rest)
    | [] => ("", "")
  let opStrs := if opText.isEmpty then [] else opText.splitOn ", "
  -- Widthless forms.
  if opStrs.isEmpty then
    if mnem == "retq" then return .ret
    if mnem == "cld" then return .cld
    if mnem == "nop" then return .nop
  if mnem == "jmp" || mnem == "jrcxz" then
    let [t] := opStrs | throw badMsg
    let some t := parseTarget? sym t | throw badMsg
    return if mnem == "jmp" then .jmp t else .jrcxz t
  if mnem.startsWith "j" then
    let some cc := condTable.lookup (mnem.drop 1).toString | throw badMsg
    let [t] := opStrs | throw badMsg
    let some t := parseTarget? sym t | throw badMsg
    return .jcc cc t
  let some ops := opStrs.mapM parseOpnd? | throw badMsg
  if mnem.startsWith "set" then
    let some cc := condTable.lookup (mnem.drop 3).toString | throw badMsg
    let [.reg d] := ops | throw badMsg
    return .setcc cc d
  if mnem == "movabsq" then
    let [.imm v, .reg d] := ops | throw badMsg
    return .mov .W64 d (.imm (← immBits .W64 v (full := true)))
  let some last := mnem.back? | throw badMsg
  let some w := suffixWidth? last | throw badMsg
  let base := (mnem.dropEnd 1).toString
  if base.startsWith "cmov" then
    let some cc := condTable.lookup (base.drop 4).toString | throw badMsg
    let [.reg s, .reg d] := ops | throw badMsg
    return .cmovcc cc w d s
  if base.length == 5 && (base.startsWith "movs" || base.startsWith "movz") then
    let some w' := suffixWidth? (base.back? |>.getD ' ') | throw badMsg
    let [.reg s, .reg d] := ops | throw badMsg
    return .movx (base.startsWith "movs") w w' d s
  let src (o : Opnd) : Except String NSrc := match o with
    | .reg r => pure (.reg r)
    | .imm v => .imm <$> immBits w v
    | _ => throw s!"`{display text}` is not a form the emitter produces"
  let count (o : Opnd) : Except String NCount := match o with
    | .reg ⟨.rcx, .W8⟩ => pure .cl
    | .imm v =>
      if 0 ≤ v && v < 256 then pure (.imm v.toNat)
      else throw s!"shift count {v} is out of range"
    | _ => throw s!"`{display text}` is not a form the emitter produces"
  if base == "mov" then
    let [s, .reg d] := ops | throw badMsg
    return .mov w d (← src s)
  if let some op := binTable.lookup base then
    let [s, .reg d] := ops | throw badMsg
    return .bin op w d (← src s)
  if let some op := unTable.lookup base then
    let [.reg d] := ops | throw badMsg
    return .un op w d
  if base == "imul" then
    match ops with
    | [.reg s] => return .un .imul1 w s
    | [.reg s, .reg d] => return .imul2 w d s
    | [.imm v, .reg s, .reg d] => return .imul3 w d s (← immBits w v)
    | _ => throw badMsg
  if let some op := shTable.lookup base then
    match ops with
    | [.reg d] => return .sh op w d (.imm 1)
    | [c, .reg d] => return .sh op w d (← count c)
    | _ => throw badMsg
  if base == "shld" || base == "shrd" then
    let [c, .reg s, .reg d] := ops | throw badMsg
    return .dsh (base == "shld") w d s (← count c)
  if base == "bswap" then
    let [.reg d] := ops | throw badMsg
    return .bswap w d
  if base == "lea" then
    let [.addr a, .reg d] := ops | throw badMsg
    return .lea w d a
  throw badMsg

/-! ## Prefixes

LLVM's AT&T printer does not show every prefix: it prints `66 90` and `2e 90` as `nop`,
`3e 48 01 c0` as `addq %rax, %rax`, and `66 0f 85 xx xx` as `jne` with a 16-bit displacement.
The comparison representation would lose them, so `checkEncoding` reads the prefixes off the raw
bytes and requires exactly those the form needs: an operand-size prefix `66` for (and only for) a
16-bit operation, and at most one REX prefix, directly before the opcode, whose `W` bit is set
exactly for a 64-bit operation. Every other legacy prefix (`67` address size, `f0`, `f2`, `f3`,
segment overrides) is rejected, so every `lea` has 64-bit address size. Branches, `cld`, `nop` and
`ret` take no prefix, and `nop`, `ret` and `cld` must be the single bytes `90`, `c3` and `fc`. -/

/-- The operation width of a normalised instruction; `none` for the widthless forms. For
`movsx`/`movzx` it is the destination width. -/
def NInstr.width? : NInstr → Option Width
  | .mov w .. | .movx _ w .. | .cmovcc _ w .. | .lea w .. | .bin _ w .. | .un _ w ..
  | .imul2 w .. | .imul3 w .. | .sh _ w .. | .dsh _ w .. | .bswap w .. => some w
  | .setcc .. => some .W8
  | .cld | .nop | .ret | .jcc .. | .jrcxz .. | .jmp .. => none

def isLegacyPrefix (b : UInt8) : Bool :=
  [0x66, 0x67, 0xf0, 0xf2, 0xf3, 0x2e, 0x36, 0x3e, 0x26, 0x64, 0x65].contains b

def isRex (b : UInt8) : Bool := 0x40 ≤ b && b ≤ 0x4f

/-- Check the prefixes of a decoded instruction against its form (see above). -/
def checkEncoding (n : NInstr) (bytes : List UInt8) : Except String Unit := do
  let single (b : UInt8) (m : String) : Except String Unit :=
    unless bytes == [b] do throw s!"`{m}` must be encoded as the single byte {hexText b.toNat}"
  unless bytes.length ≤ 15 do throw "the instruction is longer than 15 bytes"
  match n with
  | .nop => single 0x90 "nop"
  | .ret => single 0xc3 "ret"
  | .cld => single 0xfc "cld"
  | _ => pure ()
  let pfx := bytes.takeWhile isLegacyPrefix
  let rest := bytes.dropWhile isLegacyPrefix
  let (rex, rest) := match rest with
    | b :: r => if isRex b then (some b, r) else (none, rest)
    | [] => (none, [])
  match rest with
  | b :: _ => if isLegacyPrefix b || isRex b then throw "a prefix follows the REX prefix"
  | [] => throw "the instruction has no opcode"
  match n.width? with
  | none =>
    unless pfx.isEmpty && rex.isNone do throw "this instruction takes no prefixes"
  | some w =>
    unless pfx == (if w == .W16 then [0x66] else []) do
      throw s!"unexpected legacy prefixes {pfx.map (hexText ·.toNat)} for a {w.bits}-bit operation"
    match rex with
    | some r =>
      unless ((r &&& 8) != 0) == (w == .W64) do
        throw "the REX.W bit does not match the operation width"
    | none =>
      if w == .W64 then throw "a 64-bit operation without REX.W"

end AsmExternal.ObjCheck
