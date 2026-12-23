/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Syntax
public import AsmExtern.Subset
public import AsmExtern.Profile

/-!
# The emitter

`emit` prints a Kraken program as a GNU assembler source file defining the symbol `S`. It prints
exactly the instruction forms of the profile (`Profile.admits`), and only for programs it
admits; anything else is an error. `@[asm_extern]` prints its certified literal with
it, and the `asm_extern.o` facet assembles the result and runs the object check on it.

The emitter is not meant to be trusted: the object check (`AsmExtern.ObjCheck`) decodes the
assembled object and compares it with the certified literal, so an emitter fault is detected
rather than linked. Its output layout is:

```
# asm_extern emitter 1: `decl` in module `Mod`. Generated; do not edit.
	.section	.text.S,"ax",@progbits
	.p2align	4
	.globl	S
	.hidden	S
	.type	S,@function
S:
	<for a gated in-place routine: `.hidden G`, the flag of its gate>
.LS_0:
	<instructions and labels>
	<for aligned constants: the padding, `padLines`>
	<the constants: their labels, and `.byte` lines>
.LS_end:
	.size	S, .LS_end-S
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a",@note
	<the SHSTK property note: `shstkNote`>
```

Labels are numbered in order of definition (the entry label, which must be the first directive, is
number 0), and every reference uses the local `.LS_k` name, so no label of the program can name, or
be captured by, a symbol outside the routine.
-/

public section

namespace AsmExtern.Emit

/-- Recorded in the manifest and the build trace. Bump it whenever the output changes. -/
def emitterVersion : Nat := 1

/-- The GNU property note that marks the routine's object as shadow-stack compatible:
one `NT_GNU_PROPERTY_TYPE_0` note, owner `GNU`, with the single property
`GNU_PROPERTY_X86_FEATURE_1_AND` (`0xc0000002`) = `GNU_PROPERTY_X86_FEATURE_1_SHSTK` (2), padded
to 8 bytes. A routine returns with one `ret` to the address in its return slot,
which is what a shadow stack checks (the first-return theorem, `AsmExtern.Access`, and B13 of the
call profile). IBT is not claimed: the routines have no `endbr64`. The object check requires exactly
these 32 bytes (`AsmExtern.ObjCheck.shstkNoteBytes`). -/
def shstkNote : String :=
  "\t.section\t.note.gnu.property,\"a\",@note\n\t.p2align\t3\n\
   \t.long\t4\n\t.long\t16\n\t.long\t5\n\t.asciz\t\"GNU\"\n\
   \t.long\t0xc0000002\n\t.long\t4\n\t.long\t2\n\t.p2align\t3\n"

/-- The source of a module's object when it has no routines: only the stack note and the SHSTK
note (an unmarked input would clear the SHSTK property of a default link). The
`asm_extern.o` facet writes the same text. -/
def emptySource : String :=
  "\t.section\t.note.GNU-stack,\"\",@progbits\n" ++ shstkNote

/-- The flags every object is assembled with. -/
def asFlags : Array String := #["--64", "-mx86-used-note=no", "--fatal-warnings"]

/-- The assembler's `-march` for a routine with the capability set `caps`: `generic64`, the
x86-64 baseline, extended with each capability (`generic64+bmi2+adx`). GNU `as` then rejects an
instruction that needs a feature outside `caps` (`mulx` is "not supported on `generic64`"), a
check independent of the profile's. -/
def march (caps : Profile.Caps) : String :=
  "generic64" ++ String.join (caps.map fun c => "+" ++ c.name)

/-- The flags a routine with the capability set `caps` is assembled with. -/
def asFlagsFor (caps : Profile.Caps) : Array String := asFlags.push s!"-march={march caps}"

/-! ## Names -/

def suffix : Width → String
  | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

def reg64Name : Reg64 → String
  | .rax => "rax" | .rbx => "rbx" | .rcx => "rcx" | .rdx => "rdx"
  | .rsi => "rsi" | .rdi => "rdi" | .rsp => "rsp" | .rbp => "rbp"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

/-- The AT&T name (without `%`) of the low `w` bits of a general-purpose register. -/
def regName (r : Reg64) (w : Width) : String :=
  match w, r with
  | .W64, r => reg64Name r
  | .W32, .rax => "eax" | .W32, .rbx => "ebx" | .W32, .rcx => "ecx" | .W32, .rdx => "edx"
  | .W32, .rsi => "esi" | .W32, .rdi => "edi" | .W32, .rsp => "esp" | .W32, .rbp => "ebp"
  | .W32, r => reg64Name r ++ "d"
  | .W16, .rax => "ax" | .W16, .rbx => "bx" | .W16, .rcx => "cx" | .W16, .rdx => "dx"
  | .W16, .rsi => "si" | .W16, .rdi => "di" | .W16, .rsp => "sp" | .W16, .rbp => "bp"
  | .W16, r => reg64Name r ++ "w"
  | .W8, .rax => "al" | .W8, .rbx => "bl" | .W8, .rcx => "cl" | .W8, .rdx => "dl"
  | .W8, .rsi => "sil" | .W8, .rdi => "dil" | .W8, .rsp => "spl" | .W8, .rbp => "bpl"
  | .W8, r => reg64Name r ++ "b"

/-- Kraken's condition-code names, which GNU `as` accepts in `j`, `set` and `cmov`. -/
def condName : CondCode → String
  | .o => "o" | .no => "no" | .c => "c" | .nc => "nc" | .z => "z" | .nz => "nz"
  | .be => "be" | .a => "a" | .s => "s" | .ns => "ns" | .p => "p" | .np => "np"
  | .l => "l" | .ge => "ge" | .le => "le" | .g => "g"

/-! ## The admitted forms

These mirror the operand rules of the profile (`Profile.intInstr`). They decide which instructions
the emitter prints, and the object check accepts a literal instruction only if the emitter could
have printed it. -/

/-- A register operand that may be read: any low register (high-byte registers are rejected). -/
def rd {w} : Reg w → Except String Unit
  | .low _ _ => pure ()
  | _ => throw "`%ah`, `%bh`, `%ch` and `%dh` are not supported"

/-- A register operand that may be written: a low register other than `rsp`. -/
def wr {w} : Reg w → Except String Unit
  | .low .rsp _ => throw "`rsp` may not be written"
  | .low _ _ => pure ()
  | _ => throw "`%ah`, `%bh`, `%ch` and `%dh` are not supported"

/-- The immediates of an operation of width `w`: any 8-, 16- or 32-bit value, read as
signed or unsigned, and a sign-extended 32-bit value at 64 bits.

Measured against GNU `as` 2.41 with `--fatal-warnings` (Q13, pinned in
`tests/AsmExternTests/ObjCheck.lean`): `as` accepts both ends of every range, for every immediate
position the emitter prints, and refuses the value above the upper end. Below the lower end it is
more permissive (`addb $-129, %al` assembles, silently, as `addb $127, %al`), so the lower bounds
are this function's, not the assembler's. No range needed tightening. -/
def immFits (w : Width) (i : Int64) : Bool :=
  let v := i.toInt
  match w with
  | .W8 => -128 ≤ v && v < 256
  | .W16 => -32768 ≤ v && v < 65536
  | .W32 => -2147483648 ≤ v && v < 4294967296
  | .W64 => -2147483648 ≤ v && v < 2147483648

def imm (w : Width) : ConstExpr → Except String Int64
  | .int64 i => if immFits w i then pure i else
      throw s!"immediate {i.toInt} does not fit in {w.bits} bits"
  | _ => throw "immediates must be integers"

def rmRd {w} : RegOrMem w → Except String Unit
  | .reg r => rd r
  | .mem _ => throw "memory operands are not allowed"

def rmWr {w} : RegOrMem w → Except String Unit
  | .reg r => wr r
  | .mem _ => throw "memory destinations are not allowed"

def src {w} : Operand w → Except String Unit
  | .regOrMem m => rmRd m
  | .imm c => do let _ ← imm w c

def count (w : Width) : ShiftCountExpr → Except String Unit
  | .cl => pure ()
  | .imm8 (.int64 i) =>
      if !(0 ≤ i.toInt && i.toInt < 256) then throw s!"shift count {i.toInt} is not in 0..255"
      else if (i.toInt.toNat &&& (if w == .W64 then 63 else 31)) == 0 then
        throw s!"shift count {i.toInt} is 0 after masking"
      else pure ()
  | .imm8 _ => throw "shift counts must be integers"

def leaAddr (a : AddrExpr) : Except String Unit := do
  match a.base with
  | some .rip => throw "`%rip`-relative addresses are not allowed"
  | _ => pure ()
  match a.idx with
  | some ⟨.rsp, _⟩ => throw "`rsp` cannot be an index register"
  | _ => pure ()
  match a.disp with
  | .int64 i => unless immFits .W64 i do throw s!"displacement {i.toInt} does not fit in 32 bits"
  | _ => throw "displacements must be integers"

def wide (w : Width) : Bool := w == .W16 || w == .W32 || w == .W64

def need (b : Bool) (msg : String) : Except String Unit :=
  if b then pure () else throw msg

/-- The name of an operation's constructor, for messages. -/
def opName {w} : Operation w → String
  | .mov .. => "mov" | .movsx .. => "movsx" | .movzx .. => "movzx" | .push .. => "push"
  | .pop .. => "pop" | .setcc .. => "setcc" | .cmovcc .. => "cmovcc" | .movs .. => "movs"
  | .stos .. => "stos" | .lea .. => "lea" | .add .. => "add" | .adc .. => "adc"
  | .adcx .. => "adcx" | .adox .. => "adox" | .inc .. => "inc" | .dec .. => "dec"
  | .neg .. => "neg" | .sub .. => "sub" | .sbb .. => "sbb" | .cmp .. => "cmp"
  | .mul .. => "mul" | .mulx .. => "mulx" | .imul1 .. => "imul" | .imul .. => "imul"
  | .div .. => "div" | .idiv .. => "idiv" | .test .. => "test" | .and .. => "and"
  | .not .. => "not" | .or .. => "or" | .xor .. => "xor" | .shl .. => "shl" | .shr .. => "shr"
  | .sar .. => "sar" | .shld .. => "shld" | .shrd .. => "shrd" | .rol .. => "rol"
  | .ror .. => "ror" | .rcl .. => "rcl" | .rcr .. => "rcr" | .bswap .. => "bswap"
  | .tzcnt .. => "tzcnt" | .lzcnt .. => "lzcnt" | .bsf .. => "bsf" | .bsr .. => "bsr"
  | .popcnt .. => "popcnt" | .btc .. => "btc" | .xchg .. => "xchg" | .rorx .. => "rorx"
  | .shlx .. => "shlx" | .shrx .. => "shrx" | .sarx .. => "sarx" | .cld => "cld" | .std => "std"
  | .jcc .. => "jcc" | .jrcxz .. => "jrcxz" | .jmp .. => "jmp" | .call .. => "call"
  | .ret => "ret" | .nop .. => "nop" | .nopalign .. => "nopalign" | .prefetch .. => "prefetch"

/-- Accepts exactly the integer rows of `Profile.op`, with a reason otherwise. -/
def admitOp {w} (o : Operation w) : Except String Unit :=
  match o with
  | .mov d (.imm (.int64 i)) => do
      rmWr d
      need (w == .W64 || immFits w i) s!"immediate {i.toInt} does not fit in {w.bits} bits"
  | .mov d s => do rmWr d; src s
  | .movsx (w' := w') d s | .movzx (w' := w') d s => do
      rmWr d; rmRd s
      need (w' == .W8 && wide w || w' == .W16 && (w == .W32 || w == .W64))
        "the source must be narrower than the destination (8 or 16 bits)"
  | .cmovcc _ d s => do wr d; rmRd s; need (wide w) "`cmov` needs a 16-, 32- or 64-bit operand"
  | .setcc _ d => do rmWr d; need (w == .W8) "`set` writes an 8-bit register"
  | .lea d a => do wr d; need (w == .W32 || w == .W64) "`lea` needs a 32- or 64-bit destination"; leaAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s => do rmWr d; src s
  | .cmp a b | .test a b => do rmRd a; src b
  | .inc d | .dec d | .neg d => rmWr d
  | .mul s | .imul1 s | .div s | .idiv s => rmRd s
  | .imul none a b => do
      need (wide w) "`imul` needs a 16-, 32- or 64-bit operand"
      rmWr a
      match b with
      | .regOrMem m => rmRd m
      | .imm _ => throw "two-operand `imul` takes a register source"
  | .imul (some d) a b => do
      need (wide w) "`imul` needs a 16-, 32- or 64-bit operand"
      rmWr d; rmRd a
      match b with
      | .imm c => do let _ ← imm w c
      | _ => throw "three-operand `imul` takes an immediate"
  | .and d s | .or d s | .xor d s => do rmWr d; src s
  | .not d => rmWr d
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c => do
      rmWr d; count w c
  | .shld d s c | .shrd d s c => do
      need (wide w) "double shifts need a 16-, 32- or 64-bit operand"
      rmWr d; rd s; count w c
  | .bswap d => do wr d; need (w == .W32 || w == .W64) "`bswap` needs a 32- or 64-bit operand"
  | .bsf d s | .bsr d s => do
      wr d; rmRd s; need (wide w) s!"`{opName o}` needs a 16-, 32- or 64-bit operand"
  | .btc .. => throw "`btc` is not supported (the AMD APM leaves ZF undefined after it, but Kraken keeps ZF)"
  | .cld | .jcc _ _ | .jrcxz _ | .ret => need (w == .W64) "this instruction takes no width"
  | .nop n => do
      need (n == 1) "only the one-byte `nop` is supported"
      need (w == .W64) "this instruction takes no width"
  | .jmp (.rel (.sub (.label _) .after_current_instruction)) =>
      need (w == .W64) "this instruction takes no width"
  | .jmp _ => throw "indirect jumps are not allowed"
  | .nopalign .. =>
      throw "alignment directives are not allowed inside a routine: GNU as may emit any number of padding bytes for them"
  | .xchg .. => throw "`xchg` is not supported (its encoding does not determine its operand order)"
  | .push .. | .pop .. => throw s!"`{opName o}` accesses memory and moves `rsp`"
  | .call .. => throw "`call` is not allowed (leaf routines only)"
  | .movs .. | .stos .. | .prefetch .. => throw s!"`{opName o}` accesses memory"
  | .std => throw "`std` is not allowed"
  | .adcx .. | .adox .. | .mulx .. => throw s!"`{opName o}` needs a capability (`capOp?`)"
  | .tzcnt .. | .lzcnt .. | .popcnt .. | .rorx .. | .shlx .. | .shrx .. | .sarx .. =>
    throw s!"`{opName o}` is not in the x86-64-v1 baseline"

/-! ## The SSE rows and the memory operands

These mirror `Profile.sseOp` and `Profile.regularOp`, with `t` the program's tail (its
constants). A memory source is a constant `L(%rip)` or an indexed address
`disp(%base,%index,scale)` (indexed loads from read-only data), printed as
written; `leaq L(%rip), %reg` takes the address of a tail label. -/

/-- The `n`-byte constant `L(%rip)`: `Profile.constOk`, with a reason. -/
def constAddr (t : Program) (n : Nat) (a : AddrExpr) : Except String Unit :=
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ =>
    match Profile.labelOffset t l with
    | some o =>
      need (decide (o + n ≤ Profile.dataSize t))
        s!"the {n}-byte load at label `{l}` does not lie inside the constants"
    | none => throw s!"`{l}(%rip)` must name a label after the last instruction (a constant)"
  | _ => throw "a `%rip`-relative operand must be `L(%rip)`, with `L` a label after the last instruction (no index and no other displacement)"

/-- The `n`-byte constant `L(%rip)` of a load that needs `n`-byte alignment:
`Profile.alignedConstOk`, with a reason. -/
def alignedConstAddr (t : Program) (n : Nat) (a : AddrExpr) : Except String Unit := do
  constAddr t n a
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ =>
    if let some o := Profile.labelOffset t l then
      unless o % n == 0 do
        throw s!"the {n}-byte aligned load at label `{l}` is at offset {o} of the constants, \
          which is not a multiple of {n}"
  | _ => pure ()
  need (Profile.alignedConstOk t n a)
    "internal error: `Profile.alignedConstOk` rejects a constant the emitter admits"

/-- An indexed address `disp(%base,%index,scale)`: `Profile.indexedOk`, with a reason. `what`
names the access (`load` or `store`) in messages. -/
def indexedAddr (a : AddrExpr) (what : String := "load") : Except String Unit := do
  match a.base with
  | some (.reg .rsp) => throw s!"`rsp` cannot be the base of a {what} (the stack is not data)"
  | some (.reg _) => pure ()
  | some .rip => throw "a `%rip`-relative operand must be `L(%rip)` (internal error: not reached)"
  | none => throw s!"a {what} needs a base register (absolute addresses are not allowed)"
  match a.idx with
  | some ⟨.rsp, _⟩ => throw "`rsp` cannot be an index register"
  | _ => pure ()
  match a.disp with
  | .int64 i => unless Profile.immFits .W64 i do throw s!"displacement {i.toInt} does not fit in 32 bits"
  | _ => throw s!"the displacement of an indexed {what} must be an integer (no labels)"
  need (Profile.indexedOk a) "internal error: `Profile.indexedOk` rejects an address the emitter admits"

/-- A stack operand `disp(%rsp)` (`Profile.stackDisp?`): its displacement, with a reason. -/
def stackDisp (a : AddrExpr) : Except String Int := do
  match a.idx with
  | some _ => throw "a stack operand `disp(%rsp)` takes no index register"
  | none => pure ()
  match a.disp with
  | .int64 i =>
    unless Profile.immFits .W64 i do throw s!"displacement {i.toInt} does not fit in 32 bits"
    pure i.toInt
  | _ => throw "the displacement of a stack operand must be an integer (no labels)"

/-- The position of `rsp` in frame `f`, for messages. -/
def frameText (f : Profile.Frame) : String :=
  let up := if f.up then ", after it has moved up" else ""
  if f.depth == 0 then s!"`rsp` at the entry `rsp`{up}"
  else s!"`rsp` {f.depth} bytes below the entry `rsp`{up}"

/-- An `n`-byte stack load `disp(%rsp)` in frame `f`: at or above the load floor, and at an entry
offset inside the reservation `[-stack, 0)` or the stack arguments `[8, 8 + 8 * args)`:
`Profile.stackRead`, with a reason. -/
def stackLoad (stack args : Nat) (f : Profile.Frame) (n : Nat) (a : AddrExpr) :
    Except String Unit := do
  let d ← stackDisp a
  if f.up then
    need (0 ≤ d) s!"the {n}-byte stack load at {d}(%rsp) lies below `rsp` after `rsp` has moved \
      up (the frame is being torn down, so the space below `rsp` is not the routine's)"
  else
    need (-128 ≤ d) s!"the {n}-byte stack load at {d}(%rsp) lies below the red zone \
      [rsp - 128, rsp)"
  let o := d - f.depth
  need (Profile.inReserve stack n o || Profile.inArgs args n o)
    s!"the {n}-byte stack load at {d}(%rsp), with {frameText f}, lies at entry offset {o}, \
      outside the reservation [{-(stack : Int)}, 0) and the stack arguments [8, {8 + 8 * args})"
  need (Profile.stackRead stack args f n a)
    "internal error: `Profile.stackRead` rejects a stack load the emitter admits"

/-- An `n`-byte stack store `disp(%rsp)` in frame `f`: inside the red zone of the current `rsp` or
above it, and at an entry offset inside the reservation `[-stack, 0)`: `Profile.stackWrite`, with
a reason. -/
def stackStore (stack : Nat) (f : Profile.Frame) (n : Nat) (a : AddrExpr) : Except String Unit := do
  let d ← stackDisp a
  need (-128 ≤ d) s!"the {n}-byte stack store at {d}(%rsp) lies below the red zone \
    [rsp - 128, rsp)"
  let o := d - f.depth
  need (Profile.inReserve stack n o)
    s!"the {n}-byte stack store at {d}(%rsp), with {frameText f}, lies at entry offset {o}, \
      outside the reservation [{-(stack : Int)}, 0) (the return address and the caller's frame are never \
      written)"
  need (Profile.stackWrite stack f n a)
    "internal error: `Profile.stackWrite` rejects a stack store the emitter admits"

/-- An `n`-byte memory source: a constant `L(%rip)`, an indexed address, or a stack load
(`Profile.memOkS`), with a reason. -/
def memAddr (t : Program) (stack args : Nat) (f : Profile.Frame) (n : Nat) (a : AddrExpr) :
    Except String Unit :=
  match a.base with
  | some .rip => constAddr t n a
  | some (.reg .rsp) => stackLoad stack args f n a
  | _ => indexedAddr a

def xr : AvxReg .W128 → Except String Unit
  | .xmm r => need (Profile.lowMm r) "`%xmm16`–`%xmm31` need an EVEX encoding (not in x86-64-v1)"

def xd : AvxRegOrMem .W128 → Except String Unit
  | .avx r => xr r
  | .mem _ => throw "stores are not allowed"

def xs (t : Program) (stack args : Nat) (f : Profile.Frame) (n : Nat) :
    AvxRegOrMem .W128 → Except String Unit
  | .avx r => xr r
  | .mem a => memAddr t stack args f n a

def gs {n : Width} : RegOrMem n → Except String Unit
  | .reg r => rd r
  | .mem _ => throw "memory operands are not allowed here"

def gsC (t : Program) (stack args : Nat) (f : Profile.Frame) {n : Width} :
    RegOrMem n → Except String Unit
  | .reg r => rd r
  | .mem a => memAddr t stack args f n.bytes a

def gd {n : Width} : RegOrMem n → Except String Unit
  | .reg r => wr r
  | .mem _ => throw "stores are not allowed"

def w3264 (n : Width) : Except String Unit :=
  need (n == .W32 || n == .W64) "only the 32- and 64-bit forms are encodable"

/-- The suffix of a scalar mnemonic of precision `fw`: `ss` or `sd`. -/
def scalarSuffix : FloatWidth → String
  | .W32 => "ss"
  | .W64 => "sd"

/-- The suffix of a packed mnemonic with `n`-bit lanes: `b`, `w`, `d` or `q`. -/
def laneSuffix : Width → String
  | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- The suffix of an unpack mnemonic with `n`-bit lanes: `bw`, `wd`, `dq` or `qdq`. -/
def unpackSuffix : Width → String
  | .W8 => "bw" | .W16 => "wd" | .W32 => "dq" | .W64 => "qdq"

/-- The name of a vector operation's constructor, for messages. -/
def avxName {w} : AvxOperation w → String
  | .movups .. => "movups" | .vmovups .. => "vmovups" | .movaps .. => "movaps"
  | .vmovaps .. => "vmovaps" | .movapd .. => "movapd" | .vmovdqa .. => "vmovdqa"
  | .subps .. => "subps" | .addps .. => "addps" | .andps .. => "andps" | .andpd .. => "andpd"
  | .andnps .. => "andnps" | .andnpd .. => "andnpd" | .orps .. => "orps" | .orpd .. => "orpd"
  | .xorps .. => "xorps" | .xorpd .. => "xorpd" | .movdqu .. => "movdqu" | .movdqa .. => "movdqa"
  | .padd n .. => s!"padd{laneSuffix n}" | .pshufb .. => "pshufb" | .pand .. => "pand"
  | .pandn .. => "pandn" | .por .. => "por" | .pxor .. => "pxor"
  | .psll n .. => s!"psll{laneSuffix n}" | .psrl n .. => s!"psrl{laneSuffix n}"
  | .punpckl n .. => s!"punpckl{unpackSuffix n}" | .punpckh n .. => s!"punpckh{unpackSuffix n}"
  | .pcmpeqb .. => "pcmpeqb"
  | .pmovmskb .. => "pmovmskb" | .pshufd .. => "pshufd" | .palignr .. => "palignr"
  | .pblendw .. => "pblendw" | .movIn .. => "movd/movq" | .movOut .. => "movd/movq"
  | .movq .. => "movq" | .movScalar fw .. => s!"mov{scalarSuffix fw}"
  | .adds fw .. => s!"add{scalarSuffix fw}" | .subs fw .. => s!"sub{scalarSuffix fw}"
  | .muls fw .. => s!"mul{scalarSuffix fw}" | .divs fw .. => s!"div{scalarSuffix fw}"
  | .sqrts fw .. => s!"sqrt{scalarSuffix fw}" | .mins fw .. => s!"min{scalarSuffix fw}"
  | .maxs fw .. => s!"max{scalarSuffix fw}"
  | .cvts2s fw .. => s!"cvt{scalarSuffix fw}2{scalarSuffix fw.other}"
  | .ucomis fw .. => s!"ucomi{scalarSuffix fw}" | .comis fw .. => s!"comi{scalarSuffix fw}"
  | .cvtsi2s fw .. => s!"cvtsi2{scalarSuffix fw}" | .cvtts2si fw .. => s!"cvtt{scalarSuffix fw}2si"
  | .vmovdqu .. => "vmovdqu" | .vmovIn .. => "vmovd/vmovq" | .vmovOut .. => "vmovd/vmovq"
  | .vmovq .. => "vmovq" | .vzeroupper => "vzeroupper" | .sha256rnds2 .. => "sha256rnds2"
  | .sha256msg1 .. => "sha256msg1" | .sha256msg2 .. => "sha256msg2" | .vmovdqu32 .. => "vmovdqu32"
  | .vmovdqa32 .. => "vmovdqa32" | .vpadd n .. => s!"vpadd{laneSuffix n}"
  | .vpror n .. => s!"vpror{laneSuffix n}" | .vpternlogd .. => "vpternlogd"
  | .vpshufb .. => "vpshufb" | .vshufps .. => "vshufps" | .vpermi2 n .. => s!"vpermi2{laneSuffix n}"
  | .vinserti64x4 .. => "vinserti64x4" | .vpsll n .. => s!"vpsll{laneSuffix n}"
  | .vpsrl n .. => s!"vpsrl{laneSuffix n}" | .vpand .. => "vpand" | .vpandn .. => "vpandn"
  | .vpor .. => "vpor" | .vpxor .. => "vpxor"
  | .vpunpckl n .. => s!"vpunpckl{unpackSuffix n}" | .vpunpckh n .. => s!"vpunpckh{unpackSuffix n}"
  | .vperm2i128 .. => "vperm2i128"

/-- `movss`/`movsd` of `n` bytes: a load into an xmm register, or a store of an xmm register
into the reservation (`Profile.xstore`). -/
def xmov (t : Program) (stack args : Nat) (f : Profile.Frame) (n : Nat) (d s : AvxRegOrMem .W128) :
    Except String Unit :=
  match d with
  | .mem a => do
    unless a.base matches some (.reg .rsp) do xd d
    stackStore stack f n a
    match s with
    | .avx r => xr r
    | .mem _ => throw "the source of a store must be an xmm register"
  | .avx r => do xr r; xs t stack args f n s

/-- Accepts exactly the operations of `Profile.sseOp t stack args f`, with a reason
otherwise. -/
def admitSse (t : Program) (stack args : Nat) (f : Profile.Frame) (o : AvxOperation .W128) :
    Except String Unit :=
  match o with
  | .movScalar fw d s => xmov t stack args f fw.toWidth.bytes d s
  | .movaps d s | .movapd d s | .movdqa d s | .pcmpeqb d s => do
      xd d
      match s with
      | .avx r => xr r
      | .mem a =>
        unless a.base matches some .rip do
          throw s!"`{avxName o}` from memory needs a 16-byte aligned operand, so its source must be a constant `L(%rip)`"
        alignedConstAddr t 16 a
  | .movdqu d s => do xd d; xs t stack args f 16 s
  | .pmovmskb n d s => do
      need (n == .W32) "`pmovmskb` is admitted with a 32-bit destination only (`as` encodes the 64-bit form as the 32-bit one)"
      wr d; xr s
  | .andps d s | .andpd d s | .andnps d s | .andnpd d s | .orps d s | .orpd d s | .xorps d s
  | .xorpd d s => do
      xd d
      match s with
      | .avx r => xr r
      | .mem _ => throw s!"`{avxName o}` from memory is not admitted yet"
  | .movq d s => do xr d; xr s
  | .movIn n d s => do w3264 n; xr d; gsC t stack args f s
  | .movOut n d s => do w3264 n; gd d; xr s
  | .adds fw d s | .subs fw d s | .muls fw d s | .divs fw d s | .sqrts fw d s | .mins fw d s
  | .maxs fw d s | .cvts2s fw d s | .ucomis fw d s | .comis fw d s => do
      xr d; xs t stack args f fw.toWidth.bytes s
  | .cvtsi2s _ n d s => do w3264 n; xr d; gs s
  | .cvtts2si fw n d s => do w3264 n; wr d; xs t stack args f fw.toWidth.bytes s
  | o => throw s!"`{avxName o}` is outside the profile (only the SSE/SSE2 scalar and bitwise rows, `movdqu`, `movdqa`, `pcmpeqb` and `pmovmskb` are admitted)"

/-- A change `c` of the frame depth in frame `f`: `Profile.adjust`, with a reason. -/
def adjustFrame (stack : Nat) (f : Profile.Frame) (c : Int) : Except String Profile.Frame := do
  if 0 < c then
    need (!f.up) s!"`rsp` moves down after it has moved up (a routine builds its frame before \
      it tears it down)"
    need (f.depth + c.toNat ≤ stack) s!"`rsp` moves to {f.depth + c.toNat} bytes below the entry \
      `rsp`, past the stack budget of {stack} bytes"
  else if c < 0 then
    need (c.natAbs ≤ f.depth) s!"`rsp` moves {c.natAbs - f.depth} bytes above the entry `rsp`"
  else
    throw "an adjustment of `rsp` by 0 is not admitted"
  match Profile.adjust stack f c with
  | some g => pure g
  | none => throw "internal error: `Profile.adjust` rejects a move of `rsp` the emitter admits"

/-- An instruction that writes `rsp`, `Profile.rspDelta`: its change of the frame depth, with a
reason. `none` if the instruction does not name `rsp` as `push`, `pop` or the destination of
`add` or `sub`. -/
def rspMove {w} (o : Operation w) : Except String (Option Int) := do
  let w64 : Except String Unit := need (w == .W64) s!"`{opName o}` of `rsp` must be 64-bit"
  match o with
  | .push s => do
    need (w == .W64) "`push` must be 64-bit (`pushq`)"
    match s with
    | .regOrMem (.reg r) => do wr r; pure (some 8)
    | .regOrMem (.mem _) => throw "`push` of a memory operand is not supported"
    | .imm _ => throw "`push` of an immediate is not supported"
  | .pop d => do
    need (w == .W64) "`pop` must be 64-bit (`popq`)"
    match d with
    | .reg r => do wr r; pure (some (-8))
    | .mem _ => throw "`pop` to a memory operand is not supported"
  | .sub (.reg (.low .rsp _)) s | .add (.reg (.low .rsp _)) s => do
    w64
    match s with
    | .imm (.int64 i) =>
      need (Profile.immFits .W64 i) s!"immediate {i.toInt} does not fit in 32 bits"
      pure (some (if o matches .sub .. then i.toInt else -i.toInt))
    | _ => throw s!"`{opName o}` of `rsp` takes an integer immediate"
  | _ => pure none

/-- The other operand of an integer row with a memory source: a register or an immediate. -/
def regImm {w : Width} : Operand w → Except String Unit
  | .regOrMem (.reg r) => rd r
  | .imm c => do let _ ← imm w c
  | .regOrMem (.mem _) => throw "an instruction takes at most one memory operand"

/-- The integer rows with a memory source, `Profile.aluLoad t stack args f`, with a reason; `none`
for an operation with no memory source. -/
def aluLoad? (t : Program) (stack args : Nat) (f : Profile.Frame) {w : Width} (o : Operation w) :
    Option (Except String Unit) :=
  let m (a : AddrExpr) := memAddr t stack args f w.bytes a
  match o with
  | .add d (.regOrMem (.mem a)) | .adc d (.regOrMem (.mem a)) | .sub d (.regOrMem (.mem a))
  | .sbb d (.regOrMem (.mem a)) | .and d (.regOrMem (.mem a)) | .or d (.regOrMem (.mem a))
  | .xor d (.regOrMem (.mem a)) => some do gd d; m a
  | .cmp (.reg r) (.regOrMem (.mem a)) => some do rd r; m a
  | .cmp (.mem a) b | .test (.mem a) b => some do m a; regImm b
  | .test (.reg _) (.regOrMem (.mem _)) =>
    some (throw "`test` with a memory operand takes it as its destination (`test %reg, mem`)")
  | .imul none d (.regOrMem (.mem a)) => some do
    need (wide w) "`imul` needs a 16-, 32- or 64-bit operand"; gd d; m a
  | .imul (some d) (.mem a) (.imm c) => some do
    need (wide w) "`imul` needs a 16-, 32- or 64-bit operand"; gd d; m a; let _ ← imm w c
  | _ => none

/-- The name of a capability, for messages. -/
def capName : Profile.Cap → String
  | .bmi2 => "BMI2"
  | .adx => "ADX"

/-- The rows that need a capability, `Profile.capOp t caps stack args f`, with a reason; `none`
for any other operation. -/
def capOp? (t : Program) (caps : Profile.Caps) (stack args : Nat) (f : Profile.Frame) {w : Width}
    (o : Operation w) : Option (Except String Unit) :=
  let cap (c : Profile.Cap) : Except String Unit :=
    need (caps.contains c) s!"`{opName o}` needs {capName c}, which is not in the routine's \
      capability set"
  let w64 : Except String Unit := need (w == .W64) s!"`{opName o}` is admitted at 64 bits only"
  match o with
  | .mulx hi lo s => some do
    cap .bmi2; w64; wr hi; wr lo
    need (hi != lo) "`mulx` with the same register for both halves is not admitted"
    gsC t stack args f s
  | .adcx d s | .adox d s => some do cap .adx; w64; wr d; gsC t stack args f s
  | _ => none

/-- An instruction of a program whose tail (constants) is `t`, in frame `f`, with the capability
set `caps`, stack budget `stack` and `args` stack argument words:
`Profile.instr t caps stack args stores f`, with a reason. An integer instruction is `aluLoad?`'s,
`capOp?`'s, the gate row of `caps` (`Profile.gateOp`) or `admitOp`'s, and must not refer to a
tail label or a gate flag. With `stores`, a `mov` to an
indexed address other than the stack is the store row (`Profile.heapStore`), which only an
in-place routine may use. -/
def admitInstr (t : Program) (caps : Profile.Caps) (stack args : Nat) (f : Profile.Frame)
    (i : Instr) (stores : Bool := false) : Except String Unit := do
  match i with
  | .regular .W64 w o =>
    if let some c ← rspMove o then
      let _ ← adjustFrame stack f c
      return
    match o with
    | .lea d a =>
      if Profile.dataLabel t a then
        need (w == .W64) "`lea` of a constant's address must be 64-bit (`leaq`)"
        wr d
        return
    | .mov d (.regOrMem (.mem a)) =>
      gd d
      memAddr t stack args f w.bytes a
      return
    | .mov (.mem a) s =>
      if stores && !(a.base matches some (.reg .rsp)) then
        if a.base matches some .rip then
          throw "a store to a constant (`%rip`-relative) is not allowed: the constants are \
            read-only"
        indexedAddr a "store"
      else
        unless a.base matches some (.reg .rsp) do admitOp o
        stackStore stack f w.bytes a
      match s with
      | .regOrMem (.reg r) => rd r
      | .imm c => let _ ← imm w c
      | _ => throw "the source of a store must be a register or an immediate"
      return
    | .cmp (.mem ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩) _ =>
      if Profile.isGateFlag l then
        unless Profile.gateOp caps o do
          if Profile.isGateFlag (Profile.gateFlag caps) then
            throw s!"`{l}` is a gate flag; the gate reads `{Profile.gateFlag caps}`, the flag of \
              the capability set in use, with `cmpb $0`"
          else
            throw s!"`{l}` is a gate flag, but the capability set in use has no flag (it is \
              empty or not in the order of `Cap.all`)"
        return
    | _ => pure ()
    if let some r := aluLoad? t stack args f o then
      r
      need (Profile.aluLoad t stack args f o)
        "internal error: `Profile.aluLoad` rejects an instruction the emitter admits"
      return
    if let some r := capOp? t caps stack args f o then
      r
      need (Profile.capOp t caps stack args f o)
        "internal error: `Profile.capOp` rejects an instruction the emitter admits"
      return
    admitOp o
    for l in Operation.usedLabels o do
      if (Profile.labelOffset t l).isSome then
        throw s!"label `{l}` follows the last instruction, so jumping to it falls off the end of the routine"
      if Profile.isGateFlag l then
        throw s!"`{l}` is a gate flag, which only the gate may name"
  | .regular .. => throw "only 64-bit addressing is supported"
  | .avx .W64 .W128 o => admitSse t stack args f o
  | .avx .W64 _ o => throw s!"`{avxName o}` is outside the profile (256- and 512-bit forms)"
  | .avx .. => throw "only 64-bit addressing is supported"

/-! ## Printing instructions -/

def regText {w} : Reg w → String
  | .low r w => "%" ++ regName r w
  | .ah => "%ah" | .bh => "%bh" | .ch => "%ch" | .dh => "%dh"

def immText (i : Int64) : String := s!"${i.toInt}"

def addrText (a : AddrExpr) : Except String String := do
  let disp ← match a.disp with
    | .int64 i => pure i.toInt
    | _ => throw "displacements must be integers"
  let dispText := if disp == 0 then "" else toString disp
  let base ← match a.base with
    | none => pure ""
    | some (.reg r) => pure ("%" ++ reg64Name r)
    | some .rip => throw "`%rip`-relative addresses are not allowed"
  match a.idx with
  | some ⟨r, sc⟩ => pure s!"{dispText}({base},%{reg64Name r},{sc.bytes})"
  | none =>
    if a.base.isNone then pure (toString disp) else pure s!"{dispText}({base})"

def rmText {w} : RegOrMem w → Except String String
  | .reg r => pure (regText r)
  | .mem _ => throw "memory operands are not allowed"

def operandText {w} : Operand w → Except String String
  | .regOrMem m => rmText m
  | .imm (.int64 i) => pure (immText i)
  | .imm _ => throw "immediates must be integers"

def countText : ShiftCountExpr → Except String String
  | .cl => pure "%cl"
  | .imm8 (.int64 i) => pure (immText i)
  | .imm8 _ => throw "shift counts must be integers"

/-- The instruction text, mnemonic and operands separated by a tab, with each label printed by
`lbl`. Assumes `admitOp`. -/
def opText {w} (lbl : Label → String) (o : Operation w) : Except String String := do
  let s := suffix w
  let bin (m : String) (a b : String) := pure s!"{m}{s}\t{a}, {b}"
  match o with
  | .mov d (.imm (.int64 i)) =>
      if w == .W64 && !immFits .W64 i then pure s!"movabsq\t{immText i}, {← rmText d}"
      else bin "mov" (immText i) (← rmText d)
  | .mov d src => bin "mov" (← operandText src) (← rmText d)
  | .movsx (w' := w') d src => pure s!"movs{suffix w'}{s}\t{← rmText src}, {← rmText d}"
  | .movzx (w' := w') d src => pure s!"movz{suffix w'}{s}\t{← rmText src}, {← rmText d}"
  | .cmovcc cc d src => pure s!"cmov{condName cc}{s}\t{← rmText src}, {regText d}"
  | .setcc cc d => pure s!"set{condName cc}\t{← rmText d}"
  | .lea d a => bin "lea" (← addrText a) (regText d)
  | .add d src => bin "add" (← operandText src) (← rmText d)
  | .adc d src => bin "adc" (← operandText src) (← rmText d)
  | .sub d src => bin "sub" (← operandText src) (← rmText d)
  | .sbb d src => bin "sbb" (← operandText src) (← rmText d)
  | .and d src => bin "and" (← operandText src) (← rmText d)
  | .or d src => bin "or" (← operandText src) (← rmText d)
  | .xor d src => bin "xor" (← operandText src) (← rmText d)
  | .cmp a b => bin "cmp" (← operandText b) (← rmText a)
  | .test a b => bin "test" (← operandText b) (← rmText a)
  | .inc d => pure s!"inc{s}\t{← rmText d}"
  | .dec d => pure s!"dec{s}\t{← rmText d}"
  | .neg d => pure s!"neg{s}\t{← rmText d}"
  | .not d => pure s!"not{s}\t{← rmText d}"
  | .mul src => pure s!"mul{s}\t{← rmText src}"
  | .imul1 src => pure s!"imul{s}\t{← rmText src}"
  | .div src => pure s!"div{s}\t{← rmText src}"
  | .idiv src => pure s!"idiv{s}\t{← rmText src}"
  | .imul none a b => bin "imul" (← operandText b) (← rmText a)
  | .imul (some d) a b => pure s!"imul{s}\t{← operandText b}, {← rmText a}, {← rmText d}"
  | .shl d c => bin "shl" (← countText c) (← rmText d)
  | .shr d c => bin "shr" (← countText c) (← rmText d)
  | .sar d c => bin "sar" (← countText c) (← rmText d)
  | .rol d c => bin "rol" (← countText c) (← rmText d)
  | .ror d c => bin "ror" (← countText c) (← rmText d)
  | .rcl d c => bin "rcl" (← countText c) (← rmText d)
  | .rcr d c => bin "rcr" (← countText c) (← rmText d)
  | .shld d r c => pure s!"shld{s}\t{← countText c}, {regText r}, {← rmText d}"
  | .shrd d r c => pure s!"shrd{s}\t{← countText c}, {regText r}, {← rmText d}"
  | .bswap d => pure s!"bswap{s}\t{regText d}"
  | .push src => pure s!"push{s}\t{← operandText src}"
  | .pop d => pure s!"pop{s}\t{← rmText d}"
  | .bsf d src => bin "bsf" (← rmText src) (regText d)
  | .bsr d src => bin "bsr" (← rmText src) (regText d)
  | .btc d src => bin "btc" (← operandText src) (← rmText d)
  | .cld => pure "cld"
  | .nop _ => pure "nop"
  | .ret => pure "ret"
  | .jcc cc l => pure s!"j{condName cc}\t{lbl l}"
  | .jrcxz l => pure s!"jrcxz\t{lbl l}"
  | .jmp (.rel (.sub (.label l) .after_current_instruction)) => pure s!"jmp\t{lbl l}"
  | o => throw s!"`{opName o}` is not emitted"

/-- The number of a vector register. -/
def mmIndex : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6
  | .mm7 => 7 | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12 | .mm13 => 13
  | .mm14 => 14 | .mm15 => 15 | .mm16 => 16 | .mm17 => 17 | .mm18 => 18 | .mm19 => 19
  | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23 | .mm24 => 24 | .mm25 => 25
  | .mm26 => 26 | .mm27 => 27 | .mm28 => 28 | .mm29 => 29 | .mm30 => 30 | .mm31 => 31

def xText : AvxReg .W128 → String
  | .xmm r => s!"%xmm{mmIndex r}"

/-- A memory source: a constant `L(%rip)`, with `L` printed by `lbl`, or an indexed address
`disp(%base,%index,scale)`. -/
def constText (lbl : Label → String) (a : AddrExpr) : Except String String :=
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ => pure s!"{lbl l}(%rip)"
  | ⟨some (.reg _), _, _⟩ => addrText a
  | _ => throw "a memory operand must be a constant `L(%rip)` or an indexed address"

/-- The AT&T text of an integer row with a memory source (`Profile.aluLoad`), the memory
operand printed by `constText`. -/
def aluLoadText {w} (lbl : Label → String) (o : Operation w) : Except String String := do
  let s := suffix w
  let m (a : AddrExpr) := constText lbl a
  match o with
  | .add d (.regOrMem (.mem a)) => pure s!"add{s}\t{← m a}, {← rmText d}"
  | .adc d (.regOrMem (.mem a)) => pure s!"adc{s}\t{← m a}, {← rmText d}"
  | .sub d (.regOrMem (.mem a)) => pure s!"sub{s}\t{← m a}, {← rmText d}"
  | .sbb d (.regOrMem (.mem a)) => pure s!"sbb{s}\t{← m a}, {← rmText d}"
  | .and d (.regOrMem (.mem a)) => pure s!"and{s}\t{← m a}, {← rmText d}"
  | .or d (.regOrMem (.mem a)) => pure s!"or{s}\t{← m a}, {← rmText d}"
  | .xor d (.regOrMem (.mem a)) => pure s!"xor{s}\t{← m a}, {← rmText d}"
  | .cmp (.reg r) (.regOrMem (.mem a)) => pure s!"cmp{s}\t{← m a}, {regText r}"
  | .cmp (.mem a) b => pure s!"cmp{s}\t{← operandText b}, {← m a}"
  | .test (.mem a) b => pure s!"test{s}\t{← operandText b}, {← m a}"
  | .imul none d (.regOrMem (.mem a)) => pure s!"imul{s}\t{← m a}, {← rmText d}"
  | .imul (some d) (.mem a) (.imm (.int64 i)) =>
    pure s!"imul{s}\t{immText i}, {← m a}, {← rmText d}"
  | o => throw s!"`{opName o}` with a memory operand is not emitted"

/-- The AT&T text of the gate row (`Profile.gateOp`): `cmpb $0, flag(%rip)`. -/
def gateText {w} (lbl : Label → String) (o : Operation w) : Except String String := do
  match o with
  | .cmp (.mem a) (.imm (.int64 c)) => pure s!"cmpb\t{immText c}, {← constText lbl a}"
  | o => throw s!"`{opName o}` is not the gate row"

/-- The AT&T text of a row that needs a capability (`Profile.capOp`): `mulxq src, lo, hi`,
`adcxq src, d` and `adoxq src, d`, with a memory source printed by `constText`. -/
def capText {w} (lbl : Label → String) (o : Operation w) : Except String String := do
  let s := suffix w
  let src (m : RegOrMem w) : Except String String := match m with
    | .reg r => pure (regText r)
    | .mem a => constText lbl a
  match o with
  | .mulx hi lo m => pure s!"mulx{s}\t{← src m}, {regText lo}, {regText hi}"
  | .adcx d m => pure s!"adcx{s}\t{← src m}, {regText d}"
  | .adox d m => pure s!"adox{s}\t{← src m}, {regText d}"
  | o => throw s!"`{opName o}` is not a capability row"

def xmText (lbl : Label → String) : AvxRegOrMem .W128 → Except String String
  | .avx r => pure (xText r)
  | .mem a => constText lbl a

def gmText (lbl : Label → String) {n : Width} : RegOrMem n → Except String String
  | .reg r => pure (regText r)
  | .mem a => constText lbl a

/-- The AT&T text of an admitted SSE row (`admitSse` first): source first, as for the
integer rows, so `ucomiss a b` (Kraken's order, `a` first) prints `ucomiss b, a`. -/
def sseText (lbl : Label → String) (o : AvxOperation .W128) : Except String String := do
  let xx (m : String) (d : AvxReg .W128) (s : AvxRegOrMem .W128) : Except String String := do
    pure s!"{m}\t{← xmText lbl s}, {xText d}"
  let mv (n : Width) : String := if n == .W64 then "movq" else "movd"
  match o with
  | .movScalar _ d s => pure s!"{avxName o}\t{← xmText lbl s}, {← xmText lbl d}"
  | .movaps d s => pure s!"movaps\t{← xmText lbl s}, {← xmText lbl d}"
  | .movapd d s => pure s!"movapd\t{← xmText lbl s}, {← xmText lbl d}"
  | .movdqu d s => pure s!"movdqu\t{← xmText lbl s}, {← xmText lbl d}"
  | .movdqa d s => pure s!"movdqa\t{← xmText lbl s}, {← xmText lbl d}"
  | .pcmpeqb d s => pure s!"pcmpeqb\t{← xmText lbl s}, {← xmText lbl d}"
  | .pmovmskb _ d s => pure s!"pmovmskb\t{xText s}, {regText d}"
  | .andps d s => pure s!"andps\t{← xmText lbl s}, {← xmText lbl d}"
  | .andpd d s => pure s!"andpd\t{← xmText lbl s}, {← xmText lbl d}"
  | .andnps d s => pure s!"andnps\t{← xmText lbl s}, {← xmText lbl d}"
  | .andnpd d s => pure s!"andnpd\t{← xmText lbl s}, {← xmText lbl d}"
  | .orps d s => pure s!"orps\t{← xmText lbl s}, {← xmText lbl d}"
  | .orpd d s => pure s!"orpd\t{← xmText lbl s}, {← xmText lbl d}"
  | .xorps d s => pure s!"xorps\t{← xmText lbl s}, {← xmText lbl d}"
  | .xorpd d s => pure s!"xorpd\t{← xmText lbl s}, {← xmText lbl d}"
  | .movq d s => pure s!"movq\t{xText s}, {xText d}"
  | .movIn n d s => pure s!"{mv n}\t{← gmText lbl s}, {xText d}"
  | .movOut n d s => pure s!"{mv n}\t{xText s}, {← gmText lbl d}"
  | .adds _ d s | .subs _ d s | .muls _ d s | .divs _ d s | .sqrts _ d s | .mins _ d s
  | .maxs _ d s | .cvts2s _ d s | .ucomis _ d s | .comis _ d s => xx (avxName o) d s
  | .cvtsi2s _ n d s => pure s!"{avxName o}{suffix n}\t{← gmText lbl s}, {xText d}"
  | .cvtts2si _ _ d s => pure s!"{avxName o}\t{← xmText lbl s}, {regText d}"
  | o => throw s!"`{avxName o}` is not emitted"

/-- The text of an instruction of a program whose tail is `t`, in frame `f` (checked with
`admitInstr t caps stack args f i stores`). -/
def instrText (t : Program) (caps : Profile.Caps) (stack args : Nat) (f : Profile.Frame)
    (lbl : Label → String) (i : Instr) (stores : Bool := false) : Except String String := do
  admitInstr t caps stack args f i stores
  match i with
  | .regular _ w (.lea d ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩) =>
      pure s!"lea{suffix w}\t{lbl l}(%rip), {regText d}"
  | .regular _ w (.mov (.reg d) (.regOrMem (.mem a))) =>
      pure s!"mov{suffix w}\t{← constText lbl a}, {regText d}"
  | .regular _ w (.mov (.mem a) (.regOrMem (.reg r))) =>
      pure s!"mov{suffix w}\t{regText r}, {← addrText a}"
  | .regular _ w (.mov (.mem a) (.imm (.int64 c))) =>
      pure s!"mov{suffix w}\t{immText c}, {← addrText a}"
  | .regular _ _ o =>
      if Profile.aluLoad t stack args f o then aluLoadText lbl o
      else if Profile.capOp t caps stack args f o then capText lbl o
      else if Profile.gateOp caps o then gateText lbl o
      else opText lbl o
  | .avx _ .W128 o => sseText lbl o
  | .avx .. => throw "256- and 512-bit vector instructions are not emitted"

/-- `.byte` lines for `bytes`, in decimal, at most 16 per line. -/
def byteLines (bytes : List UInt8) : String := Id.run do
  let mut out := ""
  let mut rest := bytes
  while !rest.isEmpty do
    out := out ++ s!"\t.byte\t{",".intercalate ((rest.take 16).map (toString ·.toNat))}\n"
    rest := rest.drop 16
  return out

/-! ## The file -/

/-- The padding between the code and the constants, for constants aligned to `align` (a power of
two that divides 16): the label `.LS_code` at the end of the code, then zero bytes up to the next
multiple of `align` from the start of the routine, which is at the start of its 16-byte aligned
section. The count is an expression that `as` evaluates after it has chosen the sizes of the
jumps. These are data bytes, not the fill of an alignment directive, and the object check
requires exactly these zeros (`ObjCheck.padSize`). The directive is `.fill`, since `.skip` with
a count of zero is a warning, which `--fatal-warnings` makes an error. -/
def padLines (sym : String) (align : Nat) : String :=
  s!".L{sym}_code:\n\t.fill\t(-(.L{sym}_code-{sym}))&{align - 1}, 1, 0\n"

/-- The label a branch refers to. -/
def branchLabel? : Instr → Option Label
  | .regular _ _ (.jcc _ l) | .regular _ _ (.jrcxz l)
  | .regular _ _ (.jmp (.rel (.sub (.label l) _))) => some l
  | _ => none

/-- `as` symbol names that need no quoting, and so cannot inject anything into the source. -/
def validSymbol (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_')

/-- Text safe to put in a `#` comment line: printable ASCII only, so no line break can end the
comment. -/
def commentSafe (s : String) : String :=
  String.map (fun c => if c.toNat < 0x20 || c.toNat > 0x7e then '?' else c) s

/-- The label grammar, `Profile.labelOk`: `[A-Za-z_][A-Za-z0-9_]*` or `.L[A-Za-z0-9_]+`, in
ASCII. It is part of `Profile.admits`, so the kernel checks it on the certified literal. The
emitter never prints a label string (it prints `.LS_k`), so here it is defence in depth: no label
can carry a line break, a quote or a separator into the source, the record or a message. -/
abbrev validLabel (s : String) : Bool := Profile.labelOk s

/-- The labels of `p` in order of definition, or an error for a duplicate. -/
def labelNumbers (p : Program) : Except String (List (Label × Nat)) := do
  let mut acc : List (Label × Nat) := []
  for d in p do
    if let .label l := d then
      if acc.any (·.1 == l) then throw s!"label `{l}` is defined more than once"
      acc := acc ++ [(l, acc.length)]
  return acc

/-- The frame of each directive of `p`, as `Profile.codeOk` checks it with the label annotation
`Profile.labelFrames p stack`: a label has its annotated frame, and an instruction the frame that
falls through into it, or `{}` if none does. -/
def frames (p : Program) (stack : Nat) : List Profile.Frame := Id.run do
  let L := Profile.labelFrames p stack
  let mut cur : Option Profile.Frame := some {}
  let mut out : Array Profile.Frame := #[]
  for d in p do
    match d with
    | .label l =>
      cur := some (Profile.labelFrame L l)
      out := out.push (Profile.labelFrame L l)
    | .instr i =>
      let f := cur.getD {}
      out := out.push f
      cur := Profile.after stack f i
    | _ => out := out.push (cur.getD {})
  return out.toList

/-- Whole-program admission: `Profile.admits p entry caps stack args`, with a reason for the first
clause that fails. The reasons come from `admitInstr` and the checks below; the
gate is `Profile.admits` itself, so a disagreement between the two is an error, never an
acceptance. -/
def admitProgram (p : Program) (entry : Label) (caps : Profile.Caps) (stack : Nat := 0)
    (args : Nat := 0) (stores : Bool := false) : Except String Unit := do
  for l in Kraken.Program.labels p ++ Program.usedLabels p ++ [entry] do
    unless validLabel l do
      throw s!"label `{commentSafe l}` is not of the form [A-Za-z_][A-Za-z0-9_]* or .L[A-Za-z0-9_]+"
  unless p.head? == some (.label entry) do
    throw s!"the entry label `{entry}` must be the first directive of the program"
  let c := Profile.code p
  let t := Profile.tail p
  let L := Profile.labelFrames p stack
  let fs := frames p stack
  let mut cur : Option Profile.Frame := some {}
  for ((d, idx), f) in p.zipIdx.zip fs do
    match d with
    | .instr i =>
      (admitInstr t caps stack args f i stores).mapError (s!"directive {idx}: " ++ ·)
      unless Profile.instr t caps stack args stores f i do
        throw s!"directive {idx}: internal error: `Profile.instr` rejects an instruction the emitter admits"
      let alu := match i with
        | .regular .W64 _ o =>
          Profile.aluLoad t stack args f o || Profile.capOp t caps stack args f o ||
            Profile.gateOp caps o
        | _ => false
      if (Profile.rspDelta i).isNone && i matches .regular .. &&
          !(i matches .regular _ _ (.lea _ ⟨some .rip, _, _⟩)) &&
          !(i matches .regular _ _ (.mov _ (.regOrMem (.mem _)))) &&
          !(i matches .regular _ _ (.mov (.mem _) _)) && !alu then
        unless Profile.intInstr i do
          throw s!"directive {idx}: internal error: `Profile.intInstr` rejects an instruction the emitter admits"
      if Profile.isRetI i && f.depth != 0 then
        throw s!"directive {idx}: `ret` with {frameText f} (the frame must be torn down before \
          `ret`)"
      for l in Instr.usedLabels i do
        if (Profile.labelOffset t l).isNone && !Profile.isGateFlag l &&
            Profile.labelFrame L l != f then
          throw s!"directive {idx}: the jump to `{l}` has {frameText f}, but `{l}` is reached \
            elsewhere with {frameText (Profile.labelFrame L l)}"
      cur := Profile.after stack f i
    | .byteArray _ =>
      unless idx ≥ c.length do
        throw s!"directive {idx}: data must follow the last instruction (the routine's constants)"
    | .word _ _ =>
      throw s!"directive {idx}: `word` directives are not supported (constants are `byteArray` data after the last instruction)"
    | .label l =>
      if let some g := cur then
        if g != Profile.labelFrame L l then
          throw s!"directive {idx}: label `{l}` is reached by falling through with {frameText g}, \
            but by a jump with {frameText (Profile.labelFrame L l)}"
      cur := some (Profile.labelFrame L l)
  unless Profile.gateSited stores p do
    -- The first gate read that is not instruction 2 of the in-place form.
    let at2 := p.length ≥ 5 && Profile.gateSited stores (p.take 5)
    let idx := (p.zipIdx.find? fun (d, i) => Profile.isGateD d && !(i == 3 && at2)).elim 0 (·.2)
    throw s!"directive {idx}: a gate read `cmpb $0, flag(%rip)` is allowed only as instruction 2 \
      of an in-place routine, after the guard `cmpl $1, (%reg)` and `jne`, and before `je`"
  let _ ← labelNumbers p
  for l in Profile.namedLabels p do
    unless l ∈ Kraken.Program.labels p do
      throw s!"the program refers to label `{l}`, which it does not define"
  for l in Kraken.Program.labels p do
    if Profile.isGateFlag l then
      throw s!"the program defines `{l}`, a gate flag, which is a symbol outside the routine"
  unless ((c.reverse.head?.map Profile.isRet).getD false) do
    throw "the program must end in `ret`"
  unless Profile.codeOk t caps stack args stores L c (some {}) do
    throw "internal error: `Profile.codeOk` rejects a program the emitter admits"
  unless Profile.capsSited caps stores p do
    throw s!"a capability is admitted only in an in-place routine whose instruction 2 is the gate \
      `cmpb $0, {Profile.gateFlag caps}(%rip)`"
  unless Profile.admits p entry caps stack args stores do
    throw "internal error: `Profile.admits` rejects a program the emitter admits"

/-- Admission of a routine with the fallback exit `fb` (`Profile.admitsFallback p entry fb caps
stack args`), with a reason for the first clause that fails: `fb` is a valid label, not a gate
flag, that `p` does not define, named by exactly one directive, the direct jump `jmp fb`; and `p` with that jump
retargeted to the entry label is admitted (`admitProgram`). -/
def admitFallback (p : Program) (entry fb : Label) (caps : Profile.Caps) (stack : Nat := 0)
    (args : Nat := 0) (stores : Bool := false) : Except String Unit := do
  unless validLabel fb && fb.toList.head? != some '.' do
    throw s!"the fallback symbol `{commentSafe fb}` is not of the form [A-Za-z_][A-Za-z0-9_]*"
  if Profile.isGateFlag fb then
    throw s!"the fallback symbol `{fb}` is a gate flag"
  if fb ∈ Kraken.Program.labels p then
    throw s!"the program defines the fallback symbol `{fb}` as a label"
  unless (p.filter fun d => d.usedLabels.contains fb).length == 1 do
    throw s!"the fallback symbol `{fb}` must be named by exactly one directive"
  unless (p.filter (Profile.jumpsTo fb)).length == 1 do
    throw s!"the fallback symbol `{fb}` must be the target of a direct `jmp` (not a conditional \
      jump)"
  (admitProgram (p.map (Profile.retarget fb entry)) entry caps stack args stores).mapError
    (s!"with the jump to `{fb}` retargeted to the entry label: " ++ ·)
  unless Profile.admitsFallback p entry fb caps stack args stores do
    throw "internal error: `Profile.admitsFallback` rejects a program the emitter admits"

/-- Admission of a routine that updates the object at `owned` in place, with the fallback exit
`fb`, with a reason for the first clause that fails: the guard and gate (`Profile.guardOk`) and
`admitFallback` with stores, so that stores to indexed addresses (`Profile.heapStore`) are
admitted, as `Profile.admitsInPlace` admits them, and only here. -/
def admitInPlace (p : Program) (entry fb : Label) (owned : Reg64) (caps : Profile.Caps)
    (stack : Nat := 0) (args : Nat := 0) : Except String Unit := do
  -- With a gate, the guard and the gate are checked first: their reasons are more precise than
  -- `admitProgram`'s for a gate read out of place (`Profile.gateSited`).
  if caps.isEmpty then admitFallback p entry fb caps stack args true
  let reg := regText (Reg.low owned .W64)
  let .label _ :: .instr i0 :: d1 :: rest := p
    | throw "the program must start with the entry label and two instructions, the guard"
  unless Profile.isGuard owned i0 do
    throw s!"instruction 0 must be the guard `cmpl $1, ({reg})`"
  let .instr (.regular .W64 .W64 (.jcc .nz l)) := d1
    | throw s!"instruction 1 must be `jne` to a label whose only instruction is `jmp {fb}`"
  unless Profile.stubAt l fb rest do
    throw s!"the code at the target of instruction 1 must be `jmp {fb}` alone"
  if let _ :: _ := caps then
    let flag := Profile.gateFlag caps
    let gate := s!"the gate `cmpb $0, {flag}(%rip)` for the capabilities it uses"
    let .instr i2 :: d3 :: body := rest
      | throw s!"instructions 2 and 3 must be {gate}, then `je` to `jmp {fb}`"
    unless i2 == Profile.gateInstr flag do
      throw s!"instruction 2 must be {gate}"
    let .instr (.regular .W64 .W64 (.jcc .z l')) := d3
      | throw s!"instruction 3 must be `je` to a label whose only instruction is `jmp {fb}`"
    if flag == fb then
      throw s!"the fallback symbol must not be the flag `{flag}`"
    unless Profile.stubAt l' fb body do
      throw s!"the code at the target of instruction 3 must be `jmp {fb}` alone"
    if (Program.usedLabels body).contains flag then
      throw s!"only the gate may name the flag `{flag}`"
  unless caps.isEmpty do admitFallback p entry fb caps stack args true
  if (Program.usedLabels p).contains entry then
    throw s!"the program jumps to the entry label `{entry}`, into the guard"
  for (d, idx) in rest.zipIdx do
    if let .instr i := d then
      if (Profile.instrAddrs i).any (Profile.nearHeader owned) then
        throw s!"directive {idx + 3}: a memory operand based on {reg} with a displacement \
          below 8 (only the guard may read the reference count)"
  unless Profile.admitsInPlace p entry fb owned caps stack args do
    throw "internal error: `Profile.admitsInPlace` rejects a program the emitter admits"

/-- The source for `p` as the routine `sym`, without the admission check: `emit` calls it only
after admitting `p`, and the tests call it to print rows that are admitted only behind a gate. -/
def emitText (sym : String) (decl module : String) (p : Program) (caps : Profile.Caps)
    (stack args : Nat) (inPlace : Option (Label × Reg64)) : Except String String := do
  let nums ← labelNumbers p
  let lname (l : Label) : Except String String :=
    match nums.lookup l, inPlace with
    | some k, _ => pure s!".L{sym}_{k}"
    | none, some (fb, _) => if l == fb || Profile.isGateFlag l then pure l else
      throw s!"the program refers to label `{l}`, which it does not define"
    | none, none => throw s!"the program refers to label `{l}`, which it does not define"
  let mut out := s!"# asm_extern emitter {emitterVersion}: `{commentSafe decl}` in module \
    `{commentSafe module}`. Generated; do not edit.\n"
  out := out ++ s!"\t.section\t.text.{sym},\"ax\",@progbits\n\t.p2align\t4\n\t.globl\t{sym}\n\
    \t.hidden\t{sym}\n\t.type\t{sym},@function\n{sym}:\n"
  -- The gate's flag, defined outside the routine: hidden, so that the gate's `R_X86_64_PC32`
  -- can only resolve inside the image (the object check requires `STV_HIDDEN`).
  if inPlace.isSome && !caps.isEmpty then
    out := out ++ s!"\t.hidden\t{Profile.gateFlag caps}\n"
  let t := Profile.tail p
  let codeLen := (Profile.code p).length
  let align := constAlign p
  let fs := (frames p stack).toArray
  let mut idx := 0
  for d in p do
    -- The padding before the constants: zero bytes up to the next multiple of their alignment.
    if idx == codeLen && align > 1 && !(dataBytes p).isEmpty then
      out := out ++ padLines sym align
    match d with
    | .label l => out := out ++ s!"{← lname l}:\n"
    | .instr i =>
      -- Resolve the branch target first, so that an undefined label is an error.
      if let some l := branchLabel? i then
        let _ ← lname l
      let text ← (instrText t caps stack args (fs.getD idx {})
        (fun l => (lname l).toOption.getD "") i inPlace.isSome).mapError
          (s!"directive {idx}: " ++ ·)
      out := out ++ s!"\t{text}\n"
    | .byteArray a => out := out ++ byteLines a.toList
    | .word _ _ =>
      throw s!"directive {idx}: `word` directives are not supported"
    idx := idx + 1
  out := out ++ s!".L{sym}_end:\n\t.size\t{sym}, .L{sym}_end-{sym}\n\
    \t.section\t.note.GNU-stack,\"\",@progbits\n" ++ shstkNote
  return out

/-- Emit the source for `p` as the routine `sym`. `p` must be admitted (`admitProgram`, which is
`Profile.admits p entry caps stack args`). `decl` and `module` only appear in the header comment.

With `inPlace := some (fb, owned)`, `p` must instead be admitted as a routine that updates the
object at `owned` in place (`admitInPlace`, which is
`Profile.admitsInPlace p entry fb owned caps stack args`). The fallback symbol `fb` is then printed
verbatim, as the global symbol `jmp fb` refers to, and so is the gate's flag; every label of `p`,
the stub's among them, is printed as a local label `.LS_k`. -/
def emit (sym : String) (decl module : String) (p : Program) (entry : Label)
    (caps : Profile.Caps) (stack : Nat := 0) (args : Nat := 0)
    (inPlace : Option (Label × Reg64) := none) : Except String String := do
  unless validSymbol sym do throw s!"`{sym}` is not a valid symbol name"
  match inPlace with
  | none => admitProgram p entry caps stack args
  | some (fb, owned) => admitInPlace p entry fb owned caps stack args
  emitText sym decl module p caps stack args inPlace

end AsmExtern.Emit
