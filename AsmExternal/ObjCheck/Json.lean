/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Syntax
public import Lean.Data.Json

/-!
# The expected-object record

The input of `asm_extern_objcheck`: the routine's symbol, its entry label and the literal program,
with the program as the constructor tree of `docs/soundness.md` §8.1 (each node
`[constructor, args…]`, width indices kept, type arguments fixed by the position omitted, leaves
`{"str": s}`, `{"nat": "n"}` and `{"int64": "n"}` with `n` the decimal value of `BitVec.ofNat 64 n`):

```json
{"schema": "asm_extern.expected-object", "version": 1,
 "symbol": "asm_extern_double", "entry": "double",
 "program": [["Kraken.Directive.label", {"str": "double"}], …]}
```

This version covers the constructors that can occur in an integer-profile routine, plus `xchg`
and `nopalign` so that the checker, not the decoder, reports them. Every other constructor is a
decoding error. Unknown fields are errors.
-/

open Lean

public section

namespace AsmExternal.ObjCheck.Json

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
  | .xchg d s => op "xchg" [encRM d, encReg s]
  | .cld => op "cld" []
  | .jcc cc l => op "jcc" [encCC cc, leaf "str" l]
  | .jrcxz l => op "jrcxz" [leaf "str" l]
  | .jmp t => op "jmp" [encRel t]
  | .ret => op "ret" []
  | .nop n => op "nop" [encNat n]
  | .nopalign a pad => op "nopalign" [encNat a, encOpt encNat pad]
  | _ => throw "this operation is not representable in an integer-profile record"

def encDirective : Directive → Except String Json
  | .label l => pure (enc "Kraken.Directive.label" [leaf "str" l])
  | .instr (.regular aw w o) => do
    pure (enc "Kraken.Directive.instr" [enc "Instr.regular" [encW aw, encW w, ← encOp o]])
  | .instr (.avx ..) => throw "vector instructions are not representable in an integer-profile record"
  | .byteArray _ | .word .. => throw "data directives are not representable in an integer-profile record"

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
  | "xchg", [d, s] => return .xchg (← decRM w d) (← decReg w s)
  | "cld", [] => return .cld
  | "jcc", [cc, l] => return .jcc (← decCC cc) (← unleaf "str" l)
  | "jrcxz", [l] => return .jrcxz (← unleaf "str" l)
  | "jmp", [t] => return .jmp (← decRel t)
  | "ret", [] => return .ret
  | "nop", [n] => return .nop (← decNatLeaf n)
  | "nopalign", [a, pad] => return .nopalign (← decNatLeaf a) (← decOpt decNatLeaf pad)
  | _, _ => bad "an integer-profile operation" j

def decDirective (j : Json) : Except String Directive := do
  match ← unnode j with
  | ("Kraken.Directive.label", [l]) => .label <$> unleaf "str" l
  | ("Kraken.Directive.instr", [i]) => do
    match ← unnode i with
    | ("Instr.regular", [aw, w, o]) =>
      let aw ← decW aw
      let w ← decW w
      return .instr (.regular aw w (← decOp w o))
    | _ => bad "an integer-profile instruction" i
  | _ => bad "an integer-profile directive" j

def decProgram (j : Json) : Except String Program := do
  let ds ← (j.getArr?).mapError fun _ => "the program must be an array of directives"
  return (← ds.mapM decDirective).toList

/-! ## The record -/

/-- What the object for one routine must contain. -/
structure Expected where
  symbol : String
  entry : String
  program : Program

def schema : String := "asm_extern.expected-object"

def Expected.toJson (e : Expected) : Except String Json := do
  return .mkObj [("schema", schema), ("version", (1 : Nat)), ("symbol", e.symbol),
    ("entry", e.entry), ("program", ← encProgram e.program)]

def Expected.fromJson (j : Json) : Except String Expected := do
  let obj ← (j.getObj?).mapError fun _ => "the expected-object record must be a JSON object"
  for (k, _) in obj.toList do
    unless ["schema", "version", "symbol", "entry", "program"].contains k do
      throw s!"unknown field `{k}` in the expected-object record"
  let get (k : String) : Except String Json :=
    (j.getObjVal? k).mapError fun _ => s!"the expected-object record has no field `{k}`"
  unless (← get "schema") == schema do throw s!"the record's schema is not `{schema}`"
  unless (← get "version") == (1 : Nat) do throw "unsupported expected-object record version"
  let str (k : String) : Except String String := do
    ((← get k).getStr?).mapError fun _ => s!"field `{k}` must be a string"
  return { symbol := ← str "symbol", entry := ← str "entry", program := ← decProgram (← get "program") }

end AsmExternal.ObjCheck.Json
