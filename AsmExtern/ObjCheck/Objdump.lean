/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.ObjCheck.Canon

/-!
# Reading `llvm-objdump` output

`parseListing` reads the output of `llvm-objdump -d -z --no-print-imm-hex -j .text.S` (LLVM 15)
into offsets, raw bytes and instruction text. `parseInsn` reads one instruction's AT&T text, in
LLVM's spelling, into the comparison representation `NInstr`. It accepts only the forms the emitter
can produce and rejects everything else, including `(bad)`, `<unknown>` and every mnemonic outside
the profile (`xchg`, multi-byte `nop`s, packed and VEX forms, ...). Memory
operands are read only where the profile has them: the source of an SSE row, of a 32- or 64-bit
`mov` into a register or of an integer row of `Profile.aluLoad`, either `disp(%rip)` or an indexed
address `disp(%base,%index,scale)` with a base register (LLVM prints the displacement in decimal
and omits a scale of 1), and `leaq disp(%rip), %reg`.

For SSE rows LLVM adds two kinds of comment: a lane comment (`# xmm1 = mem[0],zero,zero,zero`),
which is dropped, and the target of a RIP-relative operand (`# 0x3e <S+0x3e>`), on the same line or
on a continuation line of its own, which is kept (`Decoded.target`) and checked against
`next + disp` by the object check.

The register, condition-code and suffix tables here are written out independently of the
emitter's, so that a wrong entry in one is not cancelled by the same entry in the other.
-/

public section

namespace AsmExtern.ObjCheck

/-- One decoded instruction. `text` is the mnemonic and operands, without the `# imm = …`
comment. -/
structure Decoded where
  offset : Nat
  bytes : List UInt8
  text : String
  /-- The target LLVM annotates a RIP-relative operand with (`# 0x… <S+0x…>`). -/
  target : Option Nat := none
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

/-- A lane comment, `xmm<n> = <lanes>`, with the lanes made of lowercase letters, digits, `[`, `]`
and `,`. -/
def laneComment (c : String) : Bool :=
  match c.splitOn " = " with
  | [r, lanes] => r.startsWith "xmm" && (r.drop 3).toString.all Char.isDigit && (r.length > 3) &&
      !lanes.isEmpty && lanes.all fun ch =>
        ('a' ≤ ch && ch ≤ 'z') || ch.isDigit || ch == '[' || ch == ']' || ch == ','
  | _ => false

/-- A branch target, `0x<hex> <S>` or `0x<hex> <S+0x<hex>>`, with the annotation naming `S` and the
same offset. -/
def parseTarget? (sym : String) (s : String) : Option Nat := do
  let [addr, label] := s.splitOn " " | none
  let t ← parseHex? ((addr.dropPrefix? "0x").map (·.toString) |>.getD "")
  guard (addr == s!"0x{String.ofList (Nat.toDigits 16 t)}")
  guard (label == if t == 0 then s!"<{sym}>" else s!"<{sym}+0x{String.ofList (Nat.toDigits 16 t)}>")
  pure t

/-- Read one instruction line, `   <hex offset>: <hex bytes> <padding>\t<text>`. With `sym`, the
lane and RIP-target comments of SSE rows are accepted (see above). -/
def parseLine (line : String) (sym : Option String := none) : Except String Decoded := do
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
  -- Drop the `# imm = 0x…` comment that LLVM adds to large immediates and, for SSE rows,
  -- the lane comment; keep a RIP target. Reject any other comment.
  let (text, target) ← match text.splitOn " # " with
    | [t] => pure (t, none)
    | [t, c] =>
      let v := (c.drop 8).toString
      if c.startsWith "imm = 0x" && !v.isEmpty && v.all (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F'))
      then pure (t.trimAsciiEnd.toString, none)
      else match sym with
        | some sym =>
          if laneComment c then pure (t.trimAsciiEnd.toString, none)
          else match parseTarget? sym c with
            | some tg => pure (t.trimAsciiEnd.toString, some tg)
            | none => throw bad
        | none => throw bad
    | _ => throw bad
  if text.contains '#' then throw bad
  return { offset, bytes, text, target }

/-- Read the whole `llvm-objdump` listing of section `.text.S` of the object `file`, for symbol
`S`. The non-empty lines must be exactly: the file header, the section header, the symbol header,
then one line per instruction.

With `limit = some m` (a routine with constants), the lane and RIP-target comments are
accepted, a RIP-target continuation line (`   # 0x… <S+0x…>`) is attached to the instruction
before it, and only the first `m` instructions (with their continuation lines) are read: LLVM
decodes the constants after the code as instructions too, and those lines are ignored here (the
object check compares the constants' bytes with the section's contents instead).

With `reloc = some (o, F)` (a routine with a fallback symbol), the listing has exactly one
relocation line, `R_X86_64_PLT32 F-0x4` at offset `o`, right after the instruction whose last 4
bytes start at `o`; it is removed before the lines are read. Any other relocation line is
rejected, as before.

With `gate = some (o, G)` (a gated routine), the listing also has exactly one relocation line
`R_X86_64_PC32 G-0x5` at offset `o`, right after the instruction whose bytes end at `o + 5` (the
gate's displacement, then its `imm8`); it is removed too. -/
def parseListing (sym file : String) (out : String) (limit : Option Nat := none)
    (reloc : Option (Nat × String) := none) (gate : Option (Nat × String) := none) :
    Except String (Array Decoded) := do
  let lines := (out.splitOn "\n").filter (!·.trimAscii.isEmpty)
  -- Remove the relocation line `ty s-0x{a}` at offset `o`, right after the instruction whose
  -- bytes end at `o + n`.
  let remove (lines : List String) (o : Nat) (ty s : String) (a n : Nat) :
      Except String (List String) := do
    let hex := String.ofList (Nat.toDigits 16 o)
    let want := s!"{String.ofList (List.replicate (16 - hex.length) '0')}{hex}:  \
      {ty}\t{s}-0x{String.ofList (Nat.toDigits 16 a)}"
    match lines.findIdx? (·.trimAscii.toString == want) with
    | none => throw s!"the disassembly does not list the relocation `{want}`"
    | some i =>
      let ok := i > 0 && match (lines[i - 1]?).map (parseLine · (some sym)) with
        | some (.ok d) => d.offset + d.bytes.length == o + n
        | _ => false
      unless ok do throw s!"the relocation `{want}` does not follow the instruction it relocates"
      pure (lines.eraseIdx i)
  let lines ← match reloc with
    | none => pure lines
    | some (o, fb) => remove lines o "R_X86_64_PLT32" fb 4 4
  let lines ← match gate with
    | none => pure lines
    | some (o, g) => remove lines o "R_X86_64_PC32" g 5 5
  match lines with
  | header :: secLine :: symbol :: insns =>
    unless header == s!"{file}:\tfile format elf64-x86-64" do
      throw s!"unexpected first line of the disassembly: `{header}`"
    unless secLine == s!"Disassembly of section .text.{sym}:" do
      throw s!"unexpected section line in the disassembly: `{secLine}`"
    unless symbol == s!"0000000000000000 <{sym}>:" do
      throw s!"unexpected symbol line in the disassembly: `{symbol}`"
    match limit with
    | none => return (← insns.mapM (parseLine ·)).toArray
    | some m =>
      let mut out : Array Decoded := #[]
      for line in insns do
        let t := line.trimAscii.toString
        if t.startsWith "# " then
          -- A continuation line: the RIP target of the instruction before it.
          let some d := out.back? | throw s!"unexpected line in the disassembly: `{line}`"
          let some tg := parseTarget? sym (t.drop 2).toString |
            throw s!"unexpected line in the disassembly: `{line}`"
          if d.target.isSome then throw s!"unexpected line in the disassembly: `{line}`"
          out := out.pop.push { d with target := some tg }
        else
          if out.size ≥ m then break
          out := out.push (← parseLine line (some sym))
      return out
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

/-- The binary operations of the profile that take a memory source (`Profile.aluLoad`). -/
def aluLoadTable : List (String × BinOp) := [
  ("add", .add), ("adc", .adc), ("sub", .sub), ("sbb", .sbb), ("and", .and), ("or", .or),
  ("xor", .xor), ("cmp", .cmp), ("test", .test)]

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

/-! ## SSE rows -/

/-- The SSE/SSE2 mnemonics of the profile (the scalar rows, the packed rows and the bitwise rows),
as LLVM prints them. -/
def sseMnemonics : List String := [
  "movss", "movsd", "movaps", "movapd", "movq", "movd", "movdqu", "movdqa", "pcmpeqb", "pmovmskb",
  "addss", "subss", "mulss", "divss", "sqrtss", "minss", "maxss",
  "addsd", "subsd", "mulsd", "divsd", "sqrtsd", "minsd", "maxsd",
  "cvtss2sd", "cvtsd2ss", "ucomiss", "comiss", "ucomisd", "comisd",
  "cvtsi2ss", "cvtsi2sd", "cvttss2si", "cvttsd2si",
  "andps", "andpd", "andnps", "andnpd", "orps", "orpd", "xorps", "xorpd"]

/-- `%xmm0` … `%xmm15`. -/
def parseXmm? (s : String) : Option Nat := do
  let n ← (s.dropPrefix? "%xmm").map (·.toString)
  guard (!n.isEmpty && n.all Char.isDigit && (n.length == 1 || !n.startsWith "0"))
  let k := n.toNat!
  guard (k < 16)
  pure k

/-- A memory operand of an SSE row: `disp(%rip)`, whose target is `next + disp` (`next` the
offset of the next instruction), or an indexed address with a base register. -/
def parseMemNX? (next : Nat) (s : String) : Option NX :=
  match (s.dropSuffix? "(%rip)").map (·.toString) with
  | some d => do
    let disp ← if d.isEmpty then pure 0 else parseDec? d
    let t := (next : Int) + disp
    guard (0 ≤ t)
    pure (.rip t.toNat)
  | none => do
    let a ← parseAddr? s
    guard a.base.isSome
    pure (.mem a)

/-- An operand of an SSE row: an xmm register, a general-purpose register, or a memory
operand (`parseMemNX?`). -/
def parseNX? (next : Nat) (s : String) : Option NX :=
  if let some k := parseXmm? s then some (.xmm k)
  else if let some r := parseReg? s then some (.gpr r)
  else parseMemNX? next s

/-- An SSE row, `mnem src, dst` (AT&T order), as `NInstr.sse mnem dst src`. -/
def parseSse? (next : Nat) (mnem : String) (ops : List String) : Option NInstr := do
  guard (sseMnemonics.contains mnem)
  let [s, d] := ops | none
  pure (.sse mnem (← parseNX? next d) (← parseNX? next s))

/-- Whether an instruction's text is a candidate SSE row: an SSE mnemonic, and for `movq`
(which is also the integer `mov` at 64 bits) an xmm operand. -/
def isSseText (mnem : String) (opText : String) : Bool :=
  sseMnemonics.contains mnem && (mnem != "movq" || opText.contains "%xmm")

/-- Read one instruction's text (mnemonic, a tab, then the operands separated by `, `). `next` is
the offset of the next instruction, for a RIP-relative operand. -/
def parseInsn (sym : String) (text : String) (next : Nat := 0) : Except String NInstr := do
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
  if isSseText mnem opText then
    let some n := parseSse? next mnem opStrs | throw badMsg
    return n
  -- The capability rows, `mulx src, lo, hi`, `adcx src, d` and `adox src, d`, at the width of
  -- the suffix (the comparison with the literal rejects every width but 64).
  if let some w := mnem.back?.bind suffixWidth? then
    let base := (mnem.dropEnd 1).toString
    if base == "mulx" || base == "adcx" || base == "adox" then
      let reg (o : String) : Except String NReg := do
        let some r := parseReg? o | throw badMsg
        unless r.width == w do throw badMsg
        pure r
      let src (o : String) : Except String NX := do
        if o.startsWith "%" then return .gpr (← reg o)
        let some m := parseMemNX? next o | throw badMsg
        pure m
      match base, opStrs with
      | "mulx", [s, lo, hi] => return .mulx (← reg hi) (← reg lo) (← src s)
      | "adcx", [s, d] => return .adx false (← reg d) (← src s)
      | "adox", [s, d] => return .adx true (← reg d) (← src s)
      | _, _ => throw badMsg
  -- Loads into a general-purpose register, stores from one, and `leaq L(%rip)` (the profile).
  let movWidth? : Option Width := match mnem with
    | "movb" => some .W8 | "movw" => some .W16 | "movl" => some .W32 | "movq" => some .W64
    | _ => none
  if let [s, d] := opStrs then
    if let some w := movWidth? then
      if s.startsWith "%" && !d.startsWith "%" && !d.startsWith "$" then
        let some m := parseMemNX? next d | throw badMsg
        let some s := parseReg? s | throw badMsg
        return .store w m s
    if !s.startsWith "%" && !s.startsWith "$" then
      if let some w := movWidth? then
        let some m := parseMemNX? next s | throw badMsg
        let some d := parseReg? d | throw badMsg
        return .load w d m
      if mnem == "leaq" && s.endsWith "(%rip)" then
        let some (.rip t) := parseMemNX? next s | throw badMsg
        let some d := parseReg? d | throw badMsg
        return .leaRip d t
  -- The integer rows with a memory source (`Profile.aluLoad`).
  let isMem (o : String) : Bool := !o.startsWith "%" && !o.startsWith "$"
  if let some w := mnem.back?.bind suffixWidth? then
    let base := (mnem.dropEnd 1).toString
    let mem (o : String) : Except String NX := do
      let some m := parseMemNX? next o | throw badMsg
      pure m
    let reg (o : String) : Except String NReg := do
      let some r := parseReg? o | throw badMsg
      pure r
    let regImm (o : String) : Except String NSrc := do
      if let some r := parseReg? o then return .reg r
      let some v := (o.dropPrefix? "$").bind (parseDec? ·.toString) | throw badMsg
      return .imm (← immBits w v)
    if opStrs.any isMem then
      if let some op := aluLoadTable.lookup base then
        match opStrs with
        | [s, d] =>
          if isMem s && !isMem d && op != .test then return .binLoad op w (← reg d) (← mem s)
          if isMem d && !isMem s && (op == .cmp || op == .test) then
            return .binMem op w (← mem d) (← regImm s)
          throw badMsg
        | _ => throw badMsg
      if base == "imul" then
        match opStrs with
        | [s, d] => if isMem s then return .imul2Load w (← reg d) (← mem s)
        | [i, s, d] =>
          if isMem s && i.startsWith "$" then
            let some v := parseDec? (i.drop 1).toString | throw badMsg
            return .imul3Load w (← reg d) (← mem s) (← immBits w v)
        | _ => pure ()
        throw badMsg
  let some ops := opStrs.mapM parseOpnd? | throw badMsg
  -- `pushq %reg`, `popq %reg`, and a `mov` of an immediate into a stack slot or, for an in-place
  -- routine, to an indexed address (the literal decides which is admitted).
  if mnem == "pushq" || mnem == "popq" then
    let [.reg r] := ops | throw badMsg
    unless r.width == .W64 do throw badMsg
    return if mnem == "pushq" then .push r else .pop r
  if let some w := movWidth? then
    if let [.imm v, .addr a] := ops then
      unless a.base.isSome do throw badMsg
      return .storeImm w (.mem a) (← immBits w v)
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
  if base == "bsf" || base == "bsr" then
    let [.reg s, .reg d] := ops | throw badMsg
    return .bitScan (base == "bsr") w d s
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
`ret` take no prefix, and `nop`, `ret` and `cld` must be the single bytes `90`, `c3` and `fc`.
`pushq` and `popq` are 64-bit without `REX.W`: they take no legacy prefix, and a REX prefix (for
`r8`–`r15`) only with `W` clear.

The capability rows have fixed encodings. `adcx` and `adox` are `66` or `f3`, then a REX prefix
with `W` set, then `0f 38 f6` (SDM 2A 3-12, 3-31): any other legacy prefix, a repeated one, or a
missing `REX.W` (the 32-bit form, `adcxl`) is rejected. `mulx` is the three-byte VEX prefix `c4`
with map `0f 38`, `W = 1`, `L = 0` and `pp = f2`, then `f6` (`VEX.LZ.F2.0F38.W1 F6 /r`, SDM 2B
4-152), with no prefix before `c4`. The decoded text does not show `L`, and `L = 1` is `#UD`, so
the bytes are read. -/

/-- The operation width of a normalised instruction; `none` for the widthless forms. For
`movsx`/`movzx` it is the destination width. -/
def NInstr.width? : NInstr → Option Width
  | .mov w .. | .movx _ w .. | .cmovcc _ w .. | .lea w .. | .bin _ w .. | .un _ w ..
  | .imul2 w .. | .imul3 w .. | .sh _ w .. | .dsh _ w .. | .bswap w .. | .bitScan _ w .. | .load w ..
  | .store w .. | .storeImm w .. | .binLoad _ w .. | .binMem _ w .. | .imul2Load w ..
  | .imul3Load w .. => some w
  | .mulx hi .. => some hi.width
  | .adx _ d _ => some d.width
  | .leaRip .. => some .W64
  | .setcc .. => some .W8
  | .cld | .nop | .ret | .jcc .. | .jrcxz .. | .jmp .. | .sse .. | .push .. | .pop .. => none

/-- The mandatory prefix of an SSE row, and whether it is a valid row at all: measured with
GNU `as` 2.41 and LLVM 15 (pinned in `tests/AsmExternTests/ObjCheck.lean`). `f3`: the `ss`
rows, `movss`, `cvtss2sd`, `cvtsi2ss`, `cvttss2si`, `movdqu`, and `movq` to xmm from xmm or memory
(`f3 0f 7e`, also with an indexed source); `f2`: the `sd` rows, `movsd`, `cvtsd2ss`, `cvtsi2sd`, `cvttsd2si`; `66`: `movapd`,
`ucomisd`, `comisd`, `movdqa`, `pcmpeqb`, `pmovmskb`, `andpd`, `andnpd`, `orpd`, `xorpd`, and
`movd`/`movq` with a general-purpose register (and `movd` from memory); none: `movaps`, `ucomiss`,
`comiss`, `andps`, `andnps`, `orps`, `xorps`. -/
def ssePrefix (op : String) (d s : NX) : Option (List UInt8) :=
  let f3 := ["movss", "addss", "subss", "mulss", "divss", "sqrtss", "minss", "maxss", "cvtss2sd",
    "cvtsi2ss", "cvttss2si", "movdqu"]
  let f2 := ["movsd", "addsd", "subsd", "mulsd", "divsd", "sqrtsd", "minsd", "maxsd", "cvtsd2ss",
    "cvtsi2sd", "cvttsd2si"]
  if f3.contains op then some [0xf3]
  else if f2.contains op then some [0xf2]
  else if ["movapd", "ucomisd", "comisd", "movd", "movdqa", "pcmpeqb", "pmovmskb", "andpd",
      "andnpd", "orpd", "xorpd"].contains op then
    some [0x66]
  else if ["movaps", "ucomiss", "comiss", "andps", "andnps", "orps", "xorps"].contains op then
    some []
  else if op == "movq" then
    match d, s with
    | .xmm _, .xmm _ | .xmm _, .rip _ | .xmm _, .mem _ => some [0xf3]
    | .xmm _, .gpr _ | .gpr _, .xmm _ => some [0x66]
    | _, _ => none
  else none

/-- Whether an SSE row has a 64-bit general-purpose operand (REX.W). The registers of an
indexed memory operand are address registers, not operands, and do not count: their REX.X and
REX.B bits are free. -/
def sseWide (d s : NX) : Bool :=
  let w : NX → Bool | .gpr r => r.width == .W64 | _ => false
  w d || w s

def isLegacyPrefix (b : UInt8) : Bool :=
  [0x66, 0x67, 0xf0, 0xf2, 0xf3, 0x2e, 0x36, 0x3e, 0x26, 0x64, 0x65].contains b

def isRex (b : UInt8) : Bool := 0x40 ≤ b && b ≤ 0x4f

/-- Check the prefixes of a decoded instruction against its form (see above). -/
def checkEncoding (n : NInstr) (bytes : List UInt8) : Except String Unit := do
  let single (b : UInt8) (m : String) : Except String Unit :=
    unless bytes == [b] do throw s!"`{m}` must be encoded as the single byte {hexText b.toNat}"
  unless bytes.length ≤ 15 do throw "the instruction is longer than 15 bytes"
  if let .sse op d s := n then
    let some want := ssePrefix op d s | throw s!"`{op}` has no encoding with these operands"
    let pfx := bytes.takeWhile isLegacyPrefix
    let rest := bytes.dropWhile isLegacyPrefix
    unless pfx == want do
      throw s!"unexpected legacy prefixes {pfx.map (hexText ·.toNat)} for `{op}` (it needs exactly {want.map (hexText ·.toNat)})"
    let (rex, rest) := match rest with
      | b :: r => if isRex b then (some b, r) else (none, rest)
      | [] => (none, [])
    unless rest.head? == some 0x0f do throw s!"`{op}` must have the opcode `0f …` after its prefixes"
    match rex with
    | some r =>
      unless ((r &&& 8) != 0) == sseWide d s do
        throw "the REX.W bit does not match the width of the general-purpose operand"
    | none => if sseWide d s then throw "a 64-bit general-purpose operand without REX.W"
    return
  -- The capability rows: a fixed encoding each, checked byte by byte.
  match n with
  | .mulx hi .. =>
    -- The three-byte VEX prefix `c4`, first: no legacy or REX prefix before it (`#UD`).
    -- Byte 1 is `R̄X̄B̄ mmmmm` with map `00010` (`0f 38`); byte 2 is `W v̄v̄v̄v̄ L pp` with `W`
    -- the operand width (1 for 64 bits), `L = 0` (`L = 1` is `#UD`) and `pp = 11` (`f2`); then
    -- the opcode `f6`.
    let c4 :: b1 :: b2 :: op :: _ := bytes
      | throw "`mulx` must be encoded with the three-byte VEX prefix `c4`"
    unless c4 == 0xc4 do
      throw "`mulx` must start with the three-byte VEX prefix `c4`, with no prefix before it"
    unless b1 &&& 0x1f == 0x02 do throw "`mulx` must use the VEX opcode map `0f 38`"
    unless ((b2 &&& 0x80) != 0) == (hi.width == .W64) do
      throw "the VEX.W bit of `mulx` does not match the operation width"
    unless b2 &&& 0x04 == 0 do throw "`mulx` must have VEX.L = 0"
    unless b2 &&& 0x03 == 0x03 do throw "`mulx` must have the VEX prefix field `pp = f2`"
    unless op == 0xf6 do throw "`mulx` must have the opcode `f6`"
    return
  | .adx overflow d _ =>
    -- The mandatory prefix `66` (`adcx`) or `f3` (`adox`), and nothing else before it; then a REX
    -- prefix whose `W` bit is the operand width, directly before the opcode `0f 38 f6`.
    let want : UInt8 := if overflow then 0xf3 else 0x66
    let m := if overflow then "adox" else "adcx"
    let pfx := bytes.takeWhile isLegacyPrefix
    unless pfx == [want] do
      throw s!"unexpected legacy prefixes {pfx.map (hexText ·.toNat)} for `{m}` (it needs exactly \
        [{hexText want.toNat}])"
    let rest := bytes.dropWhile isLegacyPrefix
    let (rex, rest) := match rest with
      | b :: r => if isRex b then (some b, r) else (none, rest)
      | [] => (none, [])
    unless rest.take 3 == [0x0f, 0x38, 0xf6] do
      throw s!"`{m}` must have the opcode `0f 38 f6` directly after its prefixes"
    match rex with
    | some r =>
      unless ((r &&& 8) != 0) == (d.width == .W64) do
        throw "the REX.W bit does not match the operation width"
    | none => if d.width == .W64 then throw "a 64-bit operation without REX.W"
    return
  | _ => pure ()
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
  match n with
  | .push _ | .pop _ =>
    -- 64-bit by default: no legacy prefix (`66` would make it 16-bit), and a REX prefix only to
    -- reach `r8`–`r15`, with `W` clear.
    unless pfx.isEmpty do throw "`push` and `pop` take no legacy prefixes"
    if let some r := rex then
      unless r &&& 8 == 0 do throw "`push` and `pop` take no REX.W bit"
    return
  | _ => pure ()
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

end AsmExtern.ObjCheck
