/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Syntax
public import AsmExtern.Profile
public import Lean.Data.Json

/-!
# The expected-object record

The input of `asm_extern_objcheck`: the routine's symbol, its entry label and the literal program,
with the program as its constructor tree (each node
`[constructor, args…]`, width indices kept, type arguments fixed by the position omitted, leaves
`{"str": s}`, `{"nat": "n"}` and `{"int64": "n"}` with `n` the decimal value of `BitVec.ofNat 64 n`):

```json
{"schema": "asm_extern.expected-object", "version": 1,
 "symbol": "asm_extern_double", "entry": "double",
 "program": [["Kraken.Directive.label", {"str": "double"}], …]}
```

This version covers the constructors that can occur in an admitted routine, plus `xchg` and
`nopalign` so that the checker, not the decoder, reports them: the integer instructions, the admitted SSE/SSE2 operations as
`["Instr.avx", aw, ["AvxWidth.W128"], ["AvxOperation.<k>", ["AvxWidth.W128"], args…]]`, with
`["AvxReg.xmm", ["RegMm.mm<n>"]]` and `["AvxRegOrMem.avx" | "AvxRegOrMem.mem", …]` operands and a
scalar operation's precision as `["FloatWidth.W32"]` or `["FloatWidth.W64"]`, and
data as `["Kraken.Directive.byteArray", [{"u8": "n"}, …]]`. Every other constructor is a decoding
error. Unknown fields are errors. The optional field `capabilities` is the routine's capability
set (`Expected.caps`), for example `["bmi2", "adx"]`.
-/

open Lean

public section

namespace AsmExtern.ObjCheck.Json

def node (c : String) (args : List Json) : Json := .arr (#[Json.str c] ++ args.toArray)

def unnode (j : Json) : Except String (String × List Json) :=
  match j with
  | .arr a => match a.toList with
    | .str c :: args => pure (c, args)
    | _ => throw s!"expected a constructor node, got {j.compress}"
  | _ => throw s!"expected a constructor node, got {j.compress}"

def leaf (k v : String) : Json := .mkObj [(k, .str v)]

def unleaf (k : String) (j : Json) : Except String String := do
  match j with
  | .obj kvs => match kvs.toList with
    | [(k', .str v)] => if k == k' then pure v else throw s!"expected a `{k}` leaf, got {j.compress}"
    | _ => throw s!"expected a `{k}` leaf, got {j.compress}"
  | _ => throw s!"expected a `{k}` leaf, got {j.compress}"

/-- A decimal natural number with no sign and no leading zeros. -/
def decNat (s : String) : Except String Nat :=
  if !s.isEmpty && s.all Char.isDigit && (s.length == 1 || !s.startsWith "0") then pure s.toNat!
  else throw s!"`{s}` is not a decimal natural number"

def bad {α} (what : String) (j : Json) : Except String α :=
  throw s!"cannot decode {what} from {j.compress}"

/-! ## Encoding -/

def enc (k : String) (args : List Json) := node k args

def encW : Width → Json
  | .W8 => enc "Width.W8" [] | .W16 => enc "Width.W16" []
  | .W32 => enc "Width.W32" [] | .W64 => enc "Width.W64" []

def reg64Names : List (String × Reg64) := [
  ("rax", .rax), ("rbx", .rbx), ("rcx", .rcx), ("rdx", .rdx), ("rsi", .rsi), ("rdi", .rdi),
  ("rsp", .rsp), ("rbp", .rbp), ("r8", .r8), ("r9", .r9), ("r10", .r10), ("r11", .r11),
  ("r12", .r12), ("r13", .r13), ("r14", .r14), ("r15", .r15)]

def condNames : List (String × CondCode) := [
  ("o", .o), ("no", .no), ("c", .c), ("nc", .nc), ("z", .z), ("nz", .nz), ("be", .be),
  ("a", .a), ("s", .s), ("ns", .ns), ("p", .p), ("np", .np), ("l", .l), ("ge", .ge),
  ("le", .le), ("g", .g)]

def encR64 (r : Reg64) : Json :=
  enc s!"Reg64.{((reg64Names.find? (·.2 == r)).map (·.1)).getD "?"}" []

def encCC (cc : CondCode) : Json :=
  enc s!"CondCode.{((condNames.find? (·.2 == cc)).map (·.1)).getD "?"}" []

def encReg {w} : Reg w → Json
  | .low r w => enc "Reg.low" [encR64 r, encW w]
  | .ah => enc "Reg.ah" [] | .bh => enc "Reg.bh" [] | .ch => enc "Reg.ch" [] | .dh => enc "Reg.dh" []

def encOpt {α} (f : α → Json) : Option α → Json
  | none => enc "Option.none" []
  | some x => enc "Option.some" [f x]

def encCE : ConstExpr → Json
  | .label l => enc "ConstExpr.label" [leaf "str" l]
  | .int64 i => enc "ConstExpr.int64" [leaf "int64" (toString i.toBitVec.toNat)]
  | .before_current_instruction => enc "ConstExpr.before_current_instruction" []
  | .after_current_instruction => enc "ConstExpr.after_current_instruction" []
  | .add a b => enc "ConstExpr.add" [encCE a, encCE b]
  | .sub a b => enc "ConstExpr.sub" [encCE a, encCE b]

def encAddr (a : AddrExpr) : Json :=
  enc "AddrExpr.mk" [
    encOpt (fun | .reg r => enc "RegOrRip.reg" [encR64 r] | .rip => enc "RegOrRip.rip" []) a.base,
    encOpt (fun ⟨r, sc⟩ => enc "AddrIndex.mk" [encR64 r, encW sc]) a.idx,
    encCE a.disp]

def encRM {w} : RegOrMem w → Json
  | .reg r => enc "RegOrMem.reg" [encReg r]
  | .mem a => enc "RegOrMem.mem" [encAddr a]

def encOperand {w} : Operand w → Json
  | .regOrMem m => enc "Operand.regOrMem" [encRM m]
  | .imm c => enc "Operand.imm" [encCE c]

def encCount : ShiftCountExpr → Json
  | .cl => enc "ShiftCountExpr.cl" []
  | .imm8 c => enc "ShiftCountExpr.imm8" [encCE c]

def encRel : RelRegOrMem → Json
  | .rel c => enc "RelRegOrMem.rel" [encCE c]
  | .reg r => enc "RelRegOrMem.reg" [encReg r]
  | .mem a => enc "RelRegOrMem.mem" [encAddr a]

def encNat (n : Nat) : Json := leaf "nat" (toString n)

def encOp {w} (o : Operation w) : Except String Json := do
  let op (k : String) (args : List Json) := pure (enc s!"Operation.{k}" (encW w :: args))
  match o with
  | .mov d s => op "mov" [encRM d, encOperand s]
  | .movsx (w' := w') d s => op "movsx" [encW w', encRM d, encRM s]
  | .movzx (w' := w') d s => op "movzx" [encW w', encRM d, encRM s]
  | .setcc cc d => op "setcc" [encCC cc, encRM d]
  | .cmovcc cc d s => op "cmovcc" [encCC cc, encReg d, encRM s]
  | .lea d a => op "lea" [encReg d, encAddr a]
  | .add d s => op "add" [encRM d, encOperand s]
  | .adc d s => op "adc" [encRM d, encOperand s]
  | .sub d s => op "sub" [encRM d, encOperand s]
  | .sbb d s => op "sbb" [encRM d, encOperand s]
  | .cmp a b => op "cmp" [encRM a, encOperand b]
  | .test a b => op "test" [encRM a, encOperand b]
  | .and d s => op "and" [encRM d, encOperand s]
  | .or d s => op "or" [encRM d, encOperand s]
  | .xor d s => op "xor" [encRM d, encOperand s]
  | .btc d s => op "btc" [encRM d, encOperand s]
  | .inc d => op "inc" [encRM d]
  | .dec d => op "dec" [encRM d]
  | .neg d => op "neg" [encRM d]
  | .not d => op "not" [encRM d]
  | .mul s => op "mul" [encRM s]
  | .imul1 s => op "imul1" [encRM s]
  | .div s => op "div" [encRM s]
  | .idiv s => op "idiv" [encRM s]
  | .imul d a b => op "imul" [encOpt encRM d, encRM a, encOperand b]
  | .shl d c => op "shl" [encRM d, encCount c]
  | .shr d c => op "shr" [encRM d, encCount c]
  | .sar d c => op "sar" [encRM d, encCount c]
  | .rol d c => op "rol" [encRM d, encCount c]
  | .ror d c => op "ror" [encRM d, encCount c]
  | .rcl d c => op "rcl" [encRM d, encCount c]
  | .rcr d c => op "rcr" [encRM d, encCount c]
  | .shld d s c => op "shld" [encRM d, encReg s, encCount c]
  | .shrd d s c => op "shrd" [encRM d, encReg s, encCount c]
  | .bswap d => op "bswap" [encReg d]
  | .push s => op "push" [encOperand s]
  | .pop d => op "pop" [encRM d]
  | .bsf d s => op "bsf" [encReg d, encRM s]
  | .mulx hi lo s => op "mulx" [encReg hi, encReg lo, encRM s]
  | .adcx d s => op "adcx" [encReg d, encRM s]
  | .adox d s => op "adox" [encReg d, encRM s]
  | .bsr d s => op "bsr" [encReg d, encRM s]
  | .xchg d s => op "xchg" [encRM d, encReg s]
  | .cld => op "cld" []
  | .jcc cc l => op "jcc" [encCC cc, leaf "str" l]
  | .jrcxz l => op "jrcxz" [leaf "str" l]
  | .jmp t => op "jmp" [encRel t]
  | .ret => op "ret" []
  | .nop n => op "nop" [encNat n]
  | .nopalign a pad => op "nopalign" [encNat a, encOpt encNat pad]
  | _ => throw "this operation is not representable in an integer-profile record"

/-- `RegMm.mm0` … `RegMm.mm31`, in order. -/
def regMmNames : List (String × RegMm) := [
  ("mm0", .mm0), ("mm1", .mm1), ("mm2", .mm2), ("mm3", .mm3), ("mm4", .mm4), ("mm5", .mm5),
  ("mm6", .mm6), ("mm7", .mm7), ("mm8", .mm8), ("mm9", .mm9), ("mm10", .mm10), ("mm11", .mm11),
  ("mm12", .mm12), ("mm13", .mm13), ("mm14", .mm14), ("mm15", .mm15), ("mm16", .mm16),
  ("mm17", .mm17), ("mm18", .mm18), ("mm19", .mm19), ("mm20", .mm20), ("mm21", .mm21),
  ("mm22", .mm22), ("mm23", .mm23), ("mm24", .mm24), ("mm25", .mm25), ("mm26", .mm26),
  ("mm27", .mm27), ("mm28", .mm28), ("mm29", .mm29), ("mm30", .mm30), ("mm31", .mm31)]

def encMm (r : RegMm) : Json :=
  enc s!"RegMm.{((regMmNames.find? (·.2 == r)).map (·.1)).getD "?"}" []

def encFW : FloatWidth → Json
  | .W32 => enc "FloatWidth.W32" [] | .W64 => enc "FloatWidth.W64" []

def encAW : AvxWidth → Json
  | .W128 => enc "AvxWidth.W128" [] | .W256 => enc "AvxWidth.W256" []
  | .W512 => enc "AvxWidth.W512" []

def encX : AvxReg .W128 → Json
  | .xmm r => enc "AvxReg.xmm" [encMm r]

def encXM : AvxRegOrMem .W128 → Json
  | .avx r => enc "AvxRegOrMem.avx" [encX r]
  | .mem a => enc "AvxRegOrMem.mem" [encAddr a]

/-- The vector operations of the profile (`Profile.sseOp`); every other one is an error. -/
def encAvxOp (o : AvxOperation .W128) : Except String Json := do
  let op (k : String) (args : List Json) := pure (enc s!"AvxOperation.{k}" (encAW .W128 :: args))
  match o with
  | .movScalar fw d s => op "movScalar" [encFW fw, encXM d, encXM s]
  | .movaps d s => op "movaps" [encXM d, encXM s]
  | .movapd d s => op "movapd" [encXM d, encXM s]
  | .movdqu d s => op "movdqu" [encXM d, encXM s]
  | .movdqa d s => op "movdqa" [encXM d, encXM s]
  | .pcmpeqb d s => op "pcmpeqb" [encXM d, encXM s]
  | .pmovmskb n d s => op "pmovmskb" [encW n, encReg d, encX s]
  | .andps d s => op "andps" [encXM d, encXM s]
  | .andpd d s => op "andpd" [encXM d, encXM s]
  | .andnps d s => op "andnps" [encXM d, encXM s]
  | .andnpd d s => op "andnpd" [encXM d, encXM s]
  | .orps d s => op "orps" [encXM d, encXM s]
  | .orpd d s => op "orpd" [encXM d, encXM s]
  | .xorps d s => op "xorps" [encXM d, encXM s]
  | .xorpd d s => op "xorpd" [encXM d, encXM s]
  | .movq d s => op "movq" [encX d, encX s]
  | .movIn n d s => op "movIn" [encW n, encX d, encRM s]
  | .movOut n d s => op "movOut" [encW n, encRM d, encX s]
  | .adds fw d s => op "adds" [encFW fw, encX d, encXM s]
  | .subs fw d s => op "subs" [encFW fw, encX d, encXM s]
  | .muls fw d s => op "muls" [encFW fw, encX d, encXM s]
  | .divs fw d s => op "divs" [encFW fw, encX d, encXM s]
  | .sqrts fw d s => op "sqrts" [encFW fw, encX d, encXM s]
  | .mins fw d s => op "mins" [encFW fw, encX d, encXM s]
  | .maxs fw d s => op "maxs" [encFW fw, encX d, encXM s]
  | .cvts2s fw d s => op "cvts2s" [encFW fw, encX d, encXM s]
  | .ucomis fw a b => op "ucomis" [encFW fw, encX a, encXM b]
  | .comis fw a b => op "comis" [encFW fw, encX a, encXM b]
  | .cvtsi2s fw n d s => op "cvtsi2s" [encFW fw, encW n, encX d, encRM s]
  | .cvtts2si fw n d s => op "cvtts2si" [encFW fw, encW n, encReg d, encXM s]
  | _ => throw "this vector operation is not representable in a record (it is outside the profile)"

def encDirective : Directive → Except String Json
  | .label l => pure (enc "Kraken.Directive.label" [leaf "str" l])
  | .instr (.regular aw w o) => do
    pure (enc "Kraken.Directive.instr" [enc "Instr.regular" [encW aw, encW w, ← encOp o]])
  | .instr (.avx aw .W128 o) => do
    pure (enc "Kraken.Directive.instr" [enc "Instr.avx" [encW aw, encAW .W128, ← encAvxOp o]])
  | .instr (.avx ..) => throw "256- and 512-bit vector instructions are not representable in a record"
  | .byteArray a => pure (enc "Kraken.Directive.byteArray"
      [.arr (a.toList.toArray.map fun b => leaf "u8" (toString b.toNat))])
  | .word .. => throw "`word` directives are not representable in a record"

def encProgram (p : Program) : Except String Json := do
  return .arr (← p.toArray.mapM encDirective)

/-! ## Decoding -/

def decW (j : Json) : Except String Width := do
  match ← unnode j with
  | ("Width.W8", []) => pure .W8 | ("Width.W16", []) => pure .W16
  | ("Width.W32", []) => pure .W32 | ("Width.W64", []) => pure .W64
  | _ => bad "a width" j

def decR64 (j : Json) : Except String Reg64 := do
  let (k, args) ← unnode j
  match args, reg64Names.find? (s!"Reg64.{·.1}" == k) with
  | [], some (_, r) => pure r
  | _, _ => bad "a register" j

def decCC (j : Json) : Except String CondCode := do
  let (k, args) ← unnode j
  match args, condNames.find? (s!"CondCode.{·.1}" == k) with
  | [], some (_, cc) => pure cc
  | _, _ => bad "a condition code" j

def highReg (w : Width) (r : Reg .W8) : Except String (Reg w) :=
  match w with
  | .W8 => pure r
  | w => throw s!"a high-byte register cannot have width {w.bits}"

def decReg (w : Width) (j : Json) : Except String (Reg w) := do
  match ← unnode j with
  | ("Reg.low", [r, w']) =>
    if (← decW w') == w then return .low (← decR64 r) w
    else throw s!"register {j.compress} does not have width {w.bits}"
  | ("Reg.ah", []) => highReg w .ah | ("Reg.bh", []) => highReg w .bh
  | ("Reg.ch", []) => highReg w .ch | ("Reg.dh", []) => highReg w .dh
  | _ => bad s!"a {w.bits}-bit register" j

def decOpt {α} (f : Json → Except String α) (j : Json) : Except String (Option α) := do
  match ← unnode j with
  | ("Option.none", []) => pure none
  | ("Option.some", [x]) => some <$> f x
  | _ => bad "an option" j

partial def decCE (j : Json) : Except String ConstExpr := do
  match ← unnode j with
  | ("ConstExpr.label", [l]) => .label <$> unleaf "str" l
  | ("ConstExpr.int64", [n]) => do
    let n ← decNat (← unleaf "int64" n)
    unless n < 2 ^ 64 do throw s!"int64 leaf {n} is out of range"
    pure (.int64 (Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat 64 n))))
  | ("ConstExpr.before_current_instruction", []) => pure .before_current_instruction
  | ("ConstExpr.after_current_instruction", []) => pure .after_current_instruction
  | ("ConstExpr.add", [a, b]) => return .add (← decCE a) (← decCE b)
  | ("ConstExpr.sub", [a, b]) => return .sub (← decCE a) (← decCE b)
  | _ => bad "a constant expression" j

def decAddr (j : Json) : Except String AddrExpr := do
  match ← unnode j with
  | ("AddrExpr.mk", [b, i, d]) =>
    let base ← decOpt (fun j => do match ← unnode j with
      | ("RegOrRip.reg", [r]) => RegOrRip.reg <$> decR64 r
      | ("RegOrRip.rip", []) => pure .rip
      | _ => bad "an address base" j) b
    let idx ← decOpt (fun j => do match ← unnode j with
      | ("AddrIndex.mk", [r, sc]) => return ⟨← decR64 r, ← decW sc⟩
      | _ => bad "an address index" j) i
    return ⟨base, idx, ← decCE d⟩
  | _ => bad "an address" j

def decRM (w : Width) (j : Json) : Except String (RegOrMem w) := do
  match ← unnode j with
  | ("RegOrMem.reg", [r]) => .reg <$> decReg w r
  | ("RegOrMem.mem", [a]) => .mem <$> decAddr a
  | _ => bad "a register or memory operand" j

def decOperand (w : Width) (j : Json) : Except String (Operand w) := do
  match ← unnode j with
  | ("Operand.regOrMem", [m]) => .regOrMem <$> decRM w m
  | ("Operand.imm", [c]) => .imm <$> decCE c
  | _ => bad "an operand" j

def decCount (j : Json) : Except String ShiftCountExpr := do
  match ← unnode j with
  | ("ShiftCountExpr.cl", []) => pure .cl
  | ("ShiftCountExpr.imm8", [c]) => .imm8 <$> decCE c
  | _ => bad "a shift count" j

def decRel (j : Json) : Except String RelRegOrMem := do
  match ← unnode j with
  | ("RelRegOrMem.rel", [c]) => .rel <$> decCE c
  | ("RelRegOrMem.reg", [r]) => .reg <$> decReg .W64 r
  | ("RelRegOrMem.mem", [a]) => .mem <$> decAddr a
  | _ => bad "a jump target" j

def decNatLeaf (j : Json) : Except String Nat := do decNat (← unleaf "nat" j)

def decOp (w : Width) (j : Json) : Except String (Operation w) := do
  let (k, args) ← unnode j
  let some k := k.dropPrefix? "Operation." | bad "an operation" j
  let w0 :: args := args | bad "an operation" j
  unless (← decW w0) == w do throw s!"operation {j.compress} does not have width {w.bits}"
  match k.toString, args with
  | "mov", [d, s] => return .mov (← decRM w d) (← decOperand w s)
  | "movsx", [w', d, s] => do let w' ← decW w'; return .movsx (w' := w') (← decRM w d) (← decRM w' s)
  | "movzx", [w', d, s] => do let w' ← decW w'; return .movzx (w' := w') (← decRM w d) (← decRM w' s)
  | "setcc", [cc, d] => return .setcc (← decCC cc) (← decRM w d)
  | "cmovcc", [cc, d, s] => return .cmovcc (← decCC cc) (← decReg w d) (← decRM w s)
  | "lea", [d, a] => return .lea (← decReg w d) (← decAddr a)
  | "add", [d, s] => return .add (← decRM w d) (← decOperand w s)
  | "adc", [d, s] => return .adc (← decRM w d) (← decOperand w s)
  | "sub", [d, s] => return .sub (← decRM w d) (← decOperand w s)
  | "sbb", [d, s] => return .sbb (← decRM w d) (← decOperand w s)
  | "cmp", [a, b] => return .cmp (← decRM w a) (← decOperand w b)
  | "test", [a, b] => return .test (← decRM w a) (← decOperand w b)
  | "and", [d, s] => return .and (← decRM w d) (← decOperand w s)
  | "or", [d, s] => return .or (← decRM w d) (← decOperand w s)
  | "xor", [d, s] => return .xor (← decRM w d) (← decOperand w s)
  | "btc", [d, s] => return .btc (← decRM w d) (← decOperand w s)
  | "inc", [d] => return .inc (← decRM w d)
  | "dec", [d] => return .dec (← decRM w d)
  | "neg", [d] => return .neg (← decRM w d)
  | "not", [d] => return .not (← decRM w d)
  | "mul", [s] => return .mul (← decRM w s)
  | "imul1", [s] => return .imul1 (← decRM w s)
  | "div", [s] => return .div (← decRM w s)
  | "idiv", [s] => return .idiv (← decRM w s)
  | "imul", [d, a, b] => return .imul (← decOpt (decRM w) d) (← decRM w a) (← decOperand w b)
  | "shl", [d, c] => return .shl (← decRM w d) (← decCount c)
  | "shr", [d, c] => return .shr (← decRM w d) (← decCount c)
  | "sar", [d, c] => return .sar (← decRM w d) (← decCount c)
  | "rol", [d, c] => return .rol (← decRM w d) (← decCount c)
  | "ror", [d, c] => return .ror (← decRM w d) (← decCount c)
  | "rcl", [d, c] => return .rcl (← decRM w d) (← decCount c)
  | "rcr", [d, c] => return .rcr (← decRM w d) (← decCount c)
  | "shld", [d, s, c] => return .shld (← decRM w d) (← decReg w s) (← decCount c)
  | "shrd", [d, s, c] => return .shrd (← decRM w d) (← decReg w s) (← decCount c)
  | "bswap", [d] => return .bswap (← decReg w d)
  | "push", [s] => return .push (← decOperand w s)
  | "pop", [d] => return .pop (← decRM w d)
  | "bsf", [d, s] => return .bsf (← decReg w d) (← decRM w s)
  | "mulx", [hi, lo, s] => return .mulx (← decReg w hi) (← decReg w lo) (← decRM w s)
  | "adcx", [d, s] => return .adcx (← decReg w d) (← decRM w s)
  | "adox", [d, s] => return .adox (← decReg w d) (← decRM w s)
  | "bsr", [d, s] => return .bsr (← decReg w d) (← decRM w s)
  | "xchg", [d, s] => return .xchg (← decRM w d) (← decReg w s)
  | "cld", [] => return .cld
  | "jcc", [cc, l] => return .jcc (← decCC cc) (← unleaf "str" l)
  | "jrcxz", [l] => return .jrcxz (← unleaf "str" l)
  | "jmp", [t] => return .jmp (← decRel t)
  | "ret", [] => return .ret
  | "nop", [n] => return .nop (← decNatLeaf n)
  | "nopalign", [a, pad] => return .nopalign (← decNatLeaf a) (← decOpt decNatLeaf pad)
  | _, _ => bad "an integer-profile operation" j

def decMm (j : Json) : Except String RegMm := do
  let (k, args) ← unnode j
  match args, regMmNames.find? (s!"RegMm.{·.1}" == k) with
  | [], some (_, r) => pure r
  | _, _ => bad "a vector register" j

def decAW (j : Json) : Except String AvxWidth := do
  match ← unnode j with
  | ("AvxWidth.W128", []) => pure .W128 | ("AvxWidth.W256", []) => pure .W256
  | ("AvxWidth.W512", []) => pure .W512
  | _ => bad "a vector width" j

def decFW (j : Json) : Except String FloatWidth := do
  match ← unnode j with
  | ("FloatWidth.W32", []) => pure .W32
  | ("FloatWidth.W64", []) => pure .W64
  | _ => bad "a floating-point width" j

def decX (j : Json) : Except String (AvxReg .W128) := do
  match ← unnode j with
  | ("AvxReg.xmm", [r]) => .xmm <$> decMm r
  | _ => bad "an xmm register" j

def decXM (j : Json) : Except String (AvxRegOrMem .W128) := do
  match ← unnode j with
  | ("AvxRegOrMem.avx", [r]) => .avx <$> decX r
  | ("AvxRegOrMem.mem", [a]) => .mem <$> decAddr a
  | _ => bad "an xmm register or memory operand" j

def decAvxOp (j : Json) : Except String (AvxOperation .W128) := do
  let (k, args) ← unnode j
  let some k := k.dropPrefix? "AvxOperation." | bad "a vector operation" j
  let w0 :: args := args | bad "a vector operation" j
  unless (← decAW w0) == .W128 do throw s!"vector operation {j.compress} does not have width 128"
  let xx (mk : FloatWidth → AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation .W128) :
      Except String (AvxOperation .W128) := do
    let [fw, d, s] := args | bad "a vector operation" j
    return mk (← decFW fw) (← decX d) (← decXM s)
  match k.toString, args with
  | "movScalar", [fw, d, s] => return .movScalar (← decFW fw) (← decXM d) (← decXM s)
  | "movaps", [d, s] => return .movaps (← decXM d) (← decXM s)
  | "movapd", [d, s] => return .movapd (← decXM d) (← decXM s)
  | "movdqu", [d, s] => return .movdqu (← decXM d) (← decXM s)
  | "movdqa", [d, s] => return .movdqa (← decXM d) (← decXM s)
  | "pcmpeqb", [d, s] => return .pcmpeqb (← decXM d) (← decXM s)
  | "pmovmskb", [n, d, s] => do let n ← decW n; return .pmovmskb n (← decReg n d) (← decX s)
  | "andps", [d, s] => return .andps (← decXM d) (← decXM s)
  | "andpd", [d, s] => return .andpd (← decXM d) (← decXM s)
  | "andnps", [d, s] => return .andnps (← decXM d) (← decXM s)
  | "andnpd", [d, s] => return .andnpd (← decXM d) (← decXM s)
  | "orps", [d, s] => return .orps (← decXM d) (← decXM s)
  | "orpd", [d, s] => return .orpd (← decXM d) (← decXM s)
  | "xorps", [d, s] => return .xorps (← decXM d) (← decXM s)
  | "xorpd", [d, s] => return .xorpd (← decXM d) (← decXM s)
  | "movq", [d, s] => return .movq (← decX d) (← decX s)
  | "movIn", [n, d, s] => do let n ← decW n; return .movIn n (← decX d) (← decRM n s)
  | "movOut", [n, d, s] => do let n ← decW n; return .movOut n (← decRM n d) (← decX s)
  | "adds", _ => xx .adds | "subs", _ => xx .subs | "muls", _ => xx .muls
  | "divs", _ => xx .divs | "sqrts", _ => xx .sqrts | "mins", _ => xx .mins
  | "maxs", _ => xx .maxs | "cvts2s", _ => xx .cvts2s | "ucomis", _ => xx .ucomis
  | "comis", _ => xx .comis
  | "cvtsi2s", [fw, n, d, s] => do
    let n ← decW n; return .cvtsi2s (← decFW fw) n (← decX d) (← decRM n s)
  | "cvtts2si", [fw, n, d, s] => do
    let n ← decW n; return .cvtts2si (← decFW fw) n (← decReg n d) (← decXM s)
  | _, _ => bad "a vector operation of the profile" j

def decU8 (j : Json) : Except String UInt8 := do
  let n ← decNat (← unleaf "u8" j)
  unless n < 256 do throw s!"u8 leaf {n} is out of range"
  pure n.toUInt8

def decDirective (j : Json) : Except String Directive := do
  match ← unnode j with
  | ("Kraken.Directive.label", [l]) => .label <$> unleaf "str" l
  | ("Kraken.Directive.instr", [i]) => do
    match ← unnode i with
    | ("Instr.regular", [aw, w, o]) =>
      let aw ← decW aw
      let w ← decW w
      return .instr (.regular aw w (← decOp w o))
    | ("Instr.avx", [aw, w, o]) =>
      let aw ← decW aw
      unless (← decAW w) == .W128 do bad "a 128-bit vector instruction" i
      return .instr (.avx aw .W128 (← decAvxOp o))
    | _ => bad "an instruction" i
  | ("Kraken.Directive.byteArray", [bs]) => do
    let bs ← (bs.getArr?).mapError fun _ => "the bytes of a `byteArray` must be an array"
    return .byteArray (ByteArray.mk (← bs.mapM decU8))
  | _ => bad "a directive" j

def decProgram (j : Json) : Except String Program := do
  let ds ← (j.getArr?).mapError fun _ => "the program must be an array of directives"
  return (← ds.mapM decDirective).toList

/-! ## The record -/

/-- The prefix of fallback symbols (`Manifest.fallbackSymbolFor`): `asm_extern__fallback_`,
followed by the declaration's mangled name. No routine symbol `asm_extern_<mangled name>` starts
with it, since a mangled name (`Name.mangle`) never starts with `_` followed by a character other
than `_`: a leading `_` of a component is written `__`, and a component that would start with
any other escape is prefixed with `00`. -/
def fallbackPrefix : String := "asm_extern__fallback_"

/-- What the object for one routine must contain. -/
structure Expected where
  symbol : String
  entry : String
  program : Program
  /-- The stack budget and the number of stack argument words under which the literal is
  admitted (`Profile.admits`); `0` for a routine without stack memory. Optional in
  the record, `0` when absent. -/
  stack : Nat := 0
  stackArgs : Nat := 0
  /-- For a routine that updates its owned argument in place, the fallback symbol and the
  register of the owned argument: the literal is admitted by `Profile.admitsInPlace` with them,
  and its object has one relocation at the jump to the fallback symbol, and with a capability
  set one more, at the gate (`checkCore`). The record has both fields `fallback` and `owned`,
  or neither. -/
  inPlace : Option (String × Reg64) := none
  /-- The capability set (`Profile.Caps`): the literal is admitted with it, and it must be
  exactly the capabilities the literal's instructions need (`Profile.capsOf`), and be `[]` unless
  the record is in place. The record lists their names (`Profile.Cap.name`) in the order of
  `Profile.Cap.all`; `[]` when absent. -/
  caps : Profile.Caps := []

/-- The fallback symbol, if the routine has one. -/
def Expected.fallback (e : Expected) : Option String := e.inPlace.map (·.1)

def schema : String := "asm_extern.expected-object"

/-- A capability set from its record: an array of distinct capability names
(`Profile.Cap.name`), in the order of `Profile.Cap.all`. -/
def decCaps (j : Json) : Except String Profile.Caps := do
  let .arr cs := j | throw "the capabilities must be an array of names"
  let caps ← cs.toList.mapM fun c => do
    let some n := c.getStr?.toOption | throw s!"bad capability {c.compress}"
    let some cap := Profile.Cap.ofName? n | throw s!"unknown capability `{n}`"
    pure cap
  unless caps == Profile.Cap.all.filter caps.contains do
    throw s!"the capabilities {j.compress} are not distinct names in the order \
      {(Profile.Cap.all.map (·.name))}"
  return caps

def Expected.toJson (e : Expected) : Except String Json := do
  return .mkObj <| ([("schema", schema), ("version", (1 : Nat)), ("symbol", e.symbol),
    ("entry", e.entry), ("stack", e.stack), ("stackArgs", e.stackArgs),
    ("capabilities", .arr (e.caps.toArray.map (Json.str ·.name))),
    ("program", ← encProgram e.program)] : List (String × Json)) ++
    (e.inPlace.map fun (f, r) => [("fallback", Json.str f), ("owned", encR64 r)]).getD []

def Expected.fromJson (j : Json) : Except String Expected := do
  let obj ← (j.getObj?).mapError fun _ => "the expected-object record must be a JSON object"
  for (k, _) in obj.toList do
    unless ["schema", "version", "symbol", "entry", "stack", "stackArgs", "capabilities",
        "program", "fallback", "owned"].contains k do
      throw s!"unknown field `{k}` in the expected-object record"
  let get (k : String) : Except String Json :=
    (j.getObjVal? k).mapError fun _ => s!"the expected-object record has no field `{k}`"
  unless (← get "schema") == schema do throw s!"the record's schema is not `{schema}`"
  unless (← get "version") == (1 : Nat) do throw "unsupported expected-object record version"
  let str (k : String) : Except String String := do
    ((← get k).getStr?).mapError fun _ => s!"field `{k}` must be a string"
  let nat (k : String) : Except String Nat := do
    match j.getObjVal? k with
    | .error _ => pure 0
    | .ok v => (v.getNat?).mapError fun _ => s!"field `{k}` must be a natural number"
  let inPlace ← match j.getObjVal? "fallback", j.getObjVal? "owned" with
    | .error _, .error _ => pure none
    | .ok f, .ok r => do
      let f ← (f.getStr?).mapError fun _ => "field `fallback` must be a string"
      pure (some (f, ← decR64 r))
    | _, _ => throw "the expected-object record has one of the fields `fallback` and `owned` \
      without the other"
  let caps ← match j.getObjVal? "capabilities" with
    | .error _ => pure []
    | .ok v => decCaps v
  return { symbol := ← str "symbol", entry := ← str "entry", stack := ← nat "stack",
           stackArgs := ← nat "stackArgs", program := ← decProgram (← get "program"), inPlace,
           caps }

end AsmExtern.ObjCheck.Json
