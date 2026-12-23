/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
import AsmExtern.Include
public import AsmExtern.ObjCheck

/-! # Unit tests of the emitter and the object check

Each case assembles a routine with GNU `as` (the emitter's flags), runs the object check on the
object against a literal program, and compares the verdict with the expected one. Most objects come
from the emitter. Rejection cases either edit the emitted source (an emitter fault the certificate
does not have) or assemble a hand-written source.

The first group pins the toolchain behaviour the comparison representation relies on (the alias
table), and the measurements of GNU `as`'s immediate ranges against `Emit.immFits` (Q13).
-/

open Lean AsmExtern AsmExtern.Emit AsmExtern.ObjCheck

namespace AsmExternTests.ObjCheck

/-! ## Programs -/

/-- Every admitted form, at several widths (Kraken's reading of `AllForms.s`). -/
def allForms : Program := include_asm "AllForms.s"

def double : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  addq $-5, %rax
  ret⸩

def addb255 : Program := ⸨prog| f: addb $255, %al; ret⸩
def addbm1 : Program := ⸨prog| f: addb $-1, %al; ret⸩
def movlm1 : Program := ⸨prog| f: movl $-1, %edx; ret⸩
def movl4g : Program := ⸨prog| f: movl $4294967295, %edx; ret⸩
def shlq1 : Program := ⸨prog| f: shlq $1, %rax; ret⸩
def shlq2 : Program := ⸨prog| f: shlq $2, %rax; ret⸩
def nopRet : Program := ⸨prog| f: nop; ret⸩
def xchgId.prog : Program := ⸨prog| f: xchgl %eax, %ecx; ret⸩
def alignId.prog : Program := ⸨prog| f: addq $1, %rax; .align 16; ret⸩
def addRsi : Program := ⸨prog| f: addq %rsi, %rax; ret⸩
def addlEsi : Program := ⸨prog| f: addl %esi, %eax; ret⸩
def leaProg : Program := ⸨prog| f: leaq 8(%rdi,%rsi,4), %rax; ret⸩
def extraNop : Program := ⸨prog| f: nop; nop; ret⸩
def shlCl32 : Program := ⸨prog| f: shll %cl, %eax; ret⸩
def btcId.prog : Program := ⸨prog| f: btcq $5, %rax; ret⸩
def memLoad : Program := ⸨prog| f: movq (%rdi), %rax; ret⸩
def rspWrite : Program := ⸨prog| f: movq %rdi, %rsp; ret⸩
def undefinedLabel : Program := ⸨prog| f: jmp nowhere; ret⸩
def entryNotFirst : Program := ⸨prog| nop; f: ret⸩
def dupRet : Program := ⸨prog| f: ret; g:⸩
def dupLabel : Program := ⸨prog| f: ret; f:⸩

/-- Forward and backward branches and a long (rel32) jump, with an unreferenced trailing label. -/
def branches : Program :=
  ⸨prog| f: testq %rdi, %rdi; jz l1; jmp l2; l1: decq %rdi; jnz f; jmp far⸩ ++
  (List.replicate 200 (.instr (.regular .W64 .W64 (.nop 1)))) ++
  ⸨prog| far: jne l2; ret; l2: ret; tail:⸩

/-- The branch program with its first `jz l1` redirected to `l2`. -/
def branchesWrong : Program :=
  ⸨prog| f: testq %rdi, %rdi; jz l2; jmp l2; l1: decq %rdi; jnz f; jmp far⸩ ++
  (List.replicate 200 (.instr (.regular .W64 .W64 (.nop 1)))) ++
  ⸨prog| far: jne l2; ret; l2: ret; tail:⸩

/-! ### Programs with SSE rows and constants -/

/-- The constant `0x7fc00000` (little-endian), at label `LC`. -/
def nanConst : Program := [.label "LC", .byteArray ⟨#[0, 0, 192, 127]⟩]

/-- An `fmin`-shaped routine: a NaN result is loaded from the constants. -/
def fminLike : Program := ⸨prog|
f:
  ucomiss %xmm1, %xmm0
  jp nan
  minss %xmm1, %xmm0
  ret
nan:
  movss LC(%rip), %xmm0
  ret⸩ ++ nanConst

/-- Every admitted SSE row, with high registers, both widths and constant operands. The
object check of its emitted object pins the mandatory prefixes and REX.W rule (`ssePrefix`). -/
def floatForms : Program := ⸨prog|
f:
  movss %xmm1, %xmm0
  movss C8(%rip), %xmm9
  movsd %xmm1, %xmm0
  movsd C8(%rip), %xmm0
  movaps %xmm1, %xmm10
  movapd %xmm1, %xmm0
  andps %xmm1, %xmm0
  andpd %xmm9, %xmm0
  andnps %xmm1, %xmm10
  andnpd %xmm1, %xmm0
  orps %xmm15, %xmm8
  orpd %xmm1, %xmm0
  xorps %xmm0, %xmm0
  xorpd %xmm12, %xmm1
  movq %xmm1, %xmm0
  movq %xmm12, %xmm8
  movd %eax, %xmm0
  movd %r9d, %xmm10
  movq %rax, %xmm0
  movq %r9, %xmm0
  movd C8(%rip), %xmm0
  movq C8(%rip), %xmm0
  movd %xmm0, %eax
  movd %xmm10, %r9d
  movq %xmm0, %rax
  movq %xmm9, %r10
  addss %xmm1, %xmm0
  subss C8(%rip), %xmm0
  mulss %xmm1, %xmm0
  divss %xmm1, %xmm0
  sqrtss %xmm1, %xmm0
  minss %xmm1, %xmm0
  maxss %xmm11, %xmm0
  addsd %xmm1, %xmm0
  subsd %xmm1, %xmm0
  mulsd %xmm1, %xmm0
  divsd C8(%rip), %xmm0
  sqrtsd %xmm1, %xmm0
  minsd %xmm1, %xmm0
  maxsd %xmm1, %xmm0
  cvtss2sd %xmm1, %xmm0
  cvtss2sd C8(%rip), %xmm0
  cvtsd2ss %xmm1, %xmm0
  ucomiss %xmm1, %xmm0
  ucomiss C8(%rip), %xmm0
  comiss %xmm1, %xmm0
  ucomisd %xmm1, %xmm0
  comisd %xmm1, %xmm8
  cvtsi2ssl %eax, %xmm0
  cvtsi2ssq %rax, %xmm0
  cvtsi2sdl %r9d, %xmm0
  cvtsi2sdq %rax, %xmm0
  cvttss2si %xmm1, %eax
  cvttss2si %xmm1, %rax
  cvttss2si C8(%rip), %r9d
  cvttsd2si %xmm1, %eax
  cvttsd2si %xmm1, %rax
  cvttsd2si C8(%rip), %rax
  ret⸩ ++ ([.label "C8", .byteArray ⟨#[0, 0, 192, 127, 0, 0, 0, 0]⟩, .label "C8end",
    .byteArray ⟨(List.range 40).toArray.map (·.toUInt8)⟩] : Program)

/-- Sixteen bytes of constants, at label `LC`. -/
def const16 : Program := [.label "LC", .byteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16]⟩]

/-- Aligned 16-byte loads: `movaps` (8 bytes of code, so 8 bytes of padding before the constants)
and `movapd` (9 bytes of code, 7 of padding). -/
def alignedPs : Program := ⸨prog| f: movaps LC(%rip), %xmm0; ret⸩ ++ const16
def alignedPd : Program := ⸨prog| f: movapd LC(%rip), %xmm3; ret⸩ ++ const16

/-- Aligned 16-byte loads of the packed byte rows: `movdqa` (8 bytes of code) and `pcmpeqb` (9
bytes, with REX.R). -/
def alignedDqa : Program := ⸨prog| f: movdqa LC(%rip), %xmm1; ret⸩ ++ const16
def alignedEqb : Program := ⸨prog| f: pcmpeqb LC(%rip), %xmm9; ret⸩ ++ const16

/-- The same constants, read with `movss`: no alignment, so no padding. -/
def unalignedSs : Program := ⸨prog| f: movss LC(%rip), %xmm0; ret⸩ ++ const16

/-- The packed SSE2 rows: `movdqu` from registers, a constant and indexed addresses, `movdqa`
and `pcmpeqb` between registers, `pmovmskb` into 32-bit registers, with high registers (REX.R,
REX.X, REX.B). The aligned memory forms of `movdqa` and `pcmpeqb` are `alignedDqa` and
`alignedEqb`. -/
def packedForms : Program := ⸨prog|
f:
  movdqu %xmm1, %xmm0
  movdqu %xmm9, %xmm12
  movdqu C16(%rip), %xmm2
  movdqu 24(%rdi,%rcx), %xmm3
  movdqu (%r10,%r11,8), %xmm11
  movdqa %xmm1, %xmm2
  movdqa %xmm8, %xmm15
  pcmpeqb %xmm0, %xmm1
  pcmpeqb %xmm10, %xmm3
  pmovmskb %xmm1, %edx
  pmovmskb %xmm9, %r10d
  ret⸩ ++ ([.label "C16", .byteArray ⟨(List.range 16).toArray.map (·.toUInt8)⟩] : Program)

/-- One `pcmpeqb`, one `movdqu` load and one `pmovmskb`, for the encoding cases. -/
def pcmpeqbProg : Program := ⸨prog| f: pcmpeqb %xmm1, %xmm0; ret⸩
def movdquProg : Program := ⸨prog| f: movdqu (%rdi), %xmm0; ret⸩
def pmovmskbProg : Program := ⸨prog| f: pmovmskb %xmm1, %edx; ret⸩

/-- Two constants; `loadB` loads the second, `loadA` the first. -/
def retI : Directive := .instr (.regular .W64 .W64 .ret)

def twoConsts : Program := [.label "A", .byteArray ⟨#[0, 0, 128, 63]⟩, .label "B",
  .byteArray ⟨#[0, 0, 0, 64]⟩]
def loadA : Program := ⸨prog| f: movss A(%rip), %xmm0; ret⸩ ++ twoConsts
def loadB : Program := ⸨prog| f: movss B(%rip), %xmm0; ret⸩ ++ twoConsts
def addssProg : Program := ⸨prog| f: addss %xmm1, %xmm0; ret⸩ ++ nanConst

/-- A table of 16 bytes at `T`, for the indexed loads. -/
def table : Program := [.label "T", .byteArray ⟨(List.range 16).toArray.map (·.toUInt8)⟩]

/-- The indexed loads and `lea` of a data label, with high registers as
base and index (REX.X, REX.B), every scale, both displacement sizes, and every load width
(`movb` into `r9b` and `sil` need a REX prefix). -/
def indexedForms : Program := ⸨prog|
f:
  leaq T(%rip), %r10
  movq 8(%r10,%rcx,8), %r8
  movl 12(%r10,%rcx,4), %r8d
  movl -8(%rax), %eax
  movq (%r10,%rcx,1), %rax
  movl (%r10,%rcx,2), %eax
  movl (%r13), %eax
  movl T(%rip), %eax
  movq T(%rip), %rax
  mulsd 128(%r10,%r9,8), %xmm5
  addsd 0(%r10,%r9,8), %xmm5
  movss (%r10,%rax,4), %xmm0
  movss (%rax), %xmm8
  movsd 8(%r15,%r14,2), %xmm15
  movd 4(%r12,%r13,4), %xmm1
  movq 8(%rax,%rbx,8), %xmm1
  cvttsd2si (%rax,%rdx,8), %rax
  cvttss2si (%rax,%rdx,4), %r9d
  ucomiss (%rbp), %xmm1
  cvtss2sd 4(%rax), %xmm2
  movl 2147483647(%rax), %eax
  movl -2147483648(%rax), %eax
  movb 24(%rdi,%rdx), %r9b
  movb (%rsi), %sil
  movw 2(%r10,%rcx,2), %ax
  movb T(%rip), %al
  ret⸩ ++ table

/-- An integer routine with a table: `lea` of the data, then a 4-byte indexed load. -/
def intTable : Program := ⸨prog| f: leaq T(%rip), %rax; movl (%rax,%rdi,4), %eax; ret⸩ ++ table

def movssIdx (disp : Int64) (idx : Reg64) (sc : Width) : Program :=
  [.label "f", .instr (.avx .W64 .W128 (.movScalar .W32 (.avx (.xmm .mm0))
    (.mem ⟨some (.reg .rax), some ⟨idx, sc⟩, .int64 disp⟩))), retI] ++ table

/-- `lea` of the second of two data labels, and of the first. -/
def leaA : Program := ⸨prog| f: leaq A(%rip), %rax; ret⸩ ++ twoConsts
def leaB : Program := ⸨prog| f: leaq B(%rip), %rax; ret⸩ ++ twoConsts
def movlIdx : Program := ⸨prog| f: movl (%rax,%rcx,4), %eax; ret⸩ ++ table
def movssIdx4 : Program := ⸨prog| f: movss (%rax,%rcx,4), %xmm0; ret⸩ ++ table
def addMem : Program := ⸨prog| f: addq %rax, (%rdi); ret⸩

/-- The integer rows with a memory source (`Profile.aluLoad`), at every width (Kraken's reading
of `AluMemForms.s`), and the 16 bytes of `table` at `.LT`. -/
def aluMemForms : Program :=
  include_asm "AluMemForms.s" ++ [.byteArray ⟨(List.range 16).toArray.map (·.toUInt8)⟩]

/-- A load of the first constant, and of the second. -/
def addA : Program := ⸨prog| f: addl A(%rip), %eax; ret⸩ ++ twoConsts
def addB : Program := ⸨prog| f: addl B(%rip), %eax; ret⸩ ++ twoConsts

/-- The fallback symbol of the gated fixtures. -/
def fbSym : String := "asm_extern__fallback_f"

/-- `body` as a gated in-place routine on `rdi` (`Profile.admitsInPlace`), the only kind of
routine that admits capability rows: the guard `cmpl $1, (%rdi); jne .Lfb`, the gate for `caps`
(`cmpb $0, flag(%rip); je .Lfb`), `body`, then the fallback stub; `consts` follow the code. -/
def gated (caps : Profile.Caps) (body : Program) (consts : Program := []) : Program :=
  ⸨prog| f: cmpl $1, (%rdi); jne .Lfb⸩ ++ [.instr (Profile.gateInstr (Profile.gateFlag caps))] ++
    ⸨prog| je .Lfb⸩ ++ body ++
    ⸨prog| jmp .Ldone; .Lfb: jmp asm_extern__fallback_f; .Ldone: ret⸩ ++ consts

/-- Every form of the capability rows (`Profile.capOp`): register sources, an indexed load, a
constant and a stack load (as in `tests/AsmExternTests/Caps.lean`). -/
def capForms : Program := gated [.bmi2, .adx] ⸨prog|
  mulxq %rsi, %rax, %r8
  mulxq 24(%rsi,%r10), %rax, %r8
  mulxq .LT(%rip), %rcx, %r9
  mulxq -8(%rsp), %rcx, %r9
  adcxq %r9, %rax
  adcxq 24(%rsi,%r10,8), %rax
  adcxq .LT(%rip), %rax
  adoxq %r12, %r11
  adoxq 24(%rdi,%r10), %rax
  adoxq 8(%rsp), %rax⸩ (⸨prog| .LT:⸩ ++ [.byteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩])

def mulxProg : Program := gated [.bmi2] ⸨prog| mulxq %rdi, %rax, %rcx⸩
def adcxProg : Program := gated [.adx] ⸨prog| adcxq %rdi, %rax⸩
def adoxProg : Program := gated [.adx] ⸨prog| adoxq %rdi, %rax⸩

/-- The same rows outside an in-place routine, which the profile does not admit. -/
def mulxBare : Program := ⸨prog| f: mulxq %rdi, %rax, %rcx; ret⸩

/-! ## The harness -/

/-- The expected verdict: accept, or reject with a message containing the given text. -/
inductive Verdict | accept | reject (msg : String)

structure Ctx where
  dir : System.FilePath
  failures : IO.Ref Nat
  count : IO.Ref Nat

def report (c : Ctx) (name : String) (ok : Bool) (detail : String) : IO Unit := do
  c.count.modify (· + 1)
  if ok then IO.println s!"ok: objcheck {name}"
  else
    IO.eprintln s!"FAIL: objcheck {name}: {detail}"
    c.failures.modify (· + 1)

def verdictOk (v : Verdict) (r : Except String Summary) : Bool × String :=
  match v, r with
  | .accept, .ok _ => (true, "")
  | .accept, .error m => (false, s!"expected acceptance, got: {m}")
  | .reject msg, .error m => ((m.splitOn msg).length > 1,
      s!"expected a rejection containing `{msg}`, got: {m}")
  | .reject msg, .ok _ => (false, s!"expected a rejection containing `{msg}`, but it was accepted")

/-- Assemble `src` as routine `sym` and check it against `p`. -/
def checkSource (c : Ctx) (sym : String) (src : String) (p : Program) (entry : String)
    (flags : Option (Array String) := none) (stack args : Nat := 0) (caps : Profile.Caps := [])
    (recorded : Profile.Caps := caps) (inPlace : Option (String × Reg64) := none) :
    IO (Except String Summary) := do
  let s := c.dir / s!"{sym}.s"
  let o := c.dir / s!"{sym}.o"
  IO.FS.writeFile s src
  let asArgs := flags.getD (asFlagsFor caps) ++ #["-o", o.toString, s.toString]
  if let .error m ← runTool "as" asArgs then
    return .error s!"assembly failed: {m}"
  let e : Expected :=
    { symbol := sym, entry, program := p, stack, stackArgs := args, caps := recorded, inPlace }
  checkObject e o

/-- The first label of `p`. -/
def entryOf (p : Program) : String :=
  match p.head? with | some (.label l) => l | _ => "f"

/-- Emit `p` (then `edit` the source), assemble, and check against `lit` (default `p`). -/
def caseEmit (c : Ctx) (name : String) (p : Program) (v : Verdict)
    (edit : String → String := id) (lit : Program := p) (flags : Option (Array String) := none)
    (stack args : Nat := 0) (caps : Profile.Caps := []) (recorded : Profile.Caps := caps)
    (inPlace : Option (String × Reg64) := none) : IO Unit := do
  let sym := s!"asm_extern_{name}"
  match emit sym name "AsmExternTests.ObjCheck" p (entryOf p) caps stack args inPlace with
  | .error m => report c name false s!"emit failed: {m}"
  | .ok src =>
    let r ← checkSource c sym (edit src) lit (entryOf lit) flags stack args caps recorded inPlace
    let (ok, d) := verdictOk v r
    report c name ok d

/-- Assemble a hand-written routine body (wrapped in the emitter's header and trailer) and check
it against `lit`. -/
def wrap (sym body : String) : String :=
  s!"\t.section\t.text.{sym},\"ax\",@progbits\n\t.p2align\t4\n\t.globl\t{sym}\n\t.hidden\t{sym}\n\
    \t.type\t{sym},@function\n{sym}:\n{body}.L{sym}_end:\n\t.size\t{sym}, .L{sym}_end-{sym}\n\
    \t.section\t.note.GNU-stack,\"\",@progbits\n" ++ Emit.shstkNote

def caseSource (c : Ctx) (name : String) (body : String) (lit : Program) (v : Verdict)
    (stack args : Nat := 0) (caps : Profile.Caps := []) : IO Unit := do
  let sym := s!"asm_extern_{name}"
  let r ← checkSource c sym (wrap sym body) lit (entryOf lit) (stack := stack) (args := args)
    (caps := caps)
  let (ok, d) := verdictOk v r
  report c name ok d

/-- `body` (lines of instructions) as the code of `gated caps`, written out: the flag declared
hidden as the emitter declares it, the guard, the gate, `body`, and the fallback stub. -/
def gatedBody (caps : Profile.Caps) (body : String) (fb : String := fbSym) : String :=
  let g := Profile.gateFlag caps
  s!"\t.hidden\t{g}\n\tcmpl\t$1, (%rdi)\n\tjne\t.Lfb\n\tcmpb\t$0, {g}(%rip)\n\tje\t.Lfb\n{body}\
    \tjmp\t.Ldone\n.Lfb:\n\tjmp\t{fb}\n.Ldone:\n\tret\n"

/-- `caseSource` for a gated in-place routine whose body is `body` and whose literal is `lit`. -/
def caseGated (c : Ctx) (name : String) (caps : Profile.Caps) (body : String) (lit : Program)
    (v : Verdict) : IO Unit := do
  let sym := s!"asm_extern_{name}"
  let r ← checkSource c sym (wrap sym (gatedBody caps body)) lit (entryOf lit) (caps := caps)
    (inPlace := some (fbSym, .rdi))
  let (ok, d) := verdictOk v r
  report c name ok d

/-- The emitter must reject `p` with a message containing `msg`. -/
def caseEmitRejects (c : Ctx) (name : String) (p : Program) (msg : String)
    (stack args : Nat := 0) (caps : Profile.Caps := [])
    (inPlace : Option (String × Reg64) := none) : IO Unit := do
  match emit s!"asm_extern_{name}" name "AsmExternTests.ObjCheck" p (entryOf p) caps stack args
      inPlace with
  | .ok _ => report c name false "the emitter accepted it"
  | .error m => report c name ((m.splitOn msg).length > 1) s!"expected `{msg}`, got: {m}"

def replace (old new : String) (s : String) : String := s.replace old new

/-- Assemble a snippet and return its disassembly as `(bytes, text)` pairs. -/
def decode (c : Ctx) (name body : String) : IO (Except String (List (String × String))) := do
  let sym := s!"asm_extern_pin_{name}"
  let s := c.dir / s!"{sym}.s"
  let o := c.dir / s!"{sym}.o"
  IO.FS.writeFile s (wrap sym body)
  if let .error m ← assemble s o [] then return .error m
  match ← runTool "llvm-objdump" (objdumpArgs sym o) with
  | .error m => return .error m
  | .ok out => return (parseListing sym o.toString out).map fun ds => ds.toList.map fun d =>
      (" ".intercalate (d.bytes.map fun b =>
        let h := String.ofList (Nat.toDigits 16 b.toNat)
        if h.length == 1 then "0" ++ h else h), d.text)

/-- Pin the decoding of a snippet. -/
def pin (c : Ctx) (name body : String) (expected : List (String × String)) : IO Unit := do
  match ← decode c name body with
  | .error m => report c s!"pin {name}" false m
  | .ok got => report c s!"pin {name}" (got == expected) s!"decoded as {got}"

/-- `as` must accept (`true`) or refuse (`false`) a one-line source. -/
def pinAs (c : Ctx) (line : String) (accepts : Bool) : IO Unit := do
  let s := c.dir / "q13.s"
  IO.FS.writeFile s s!"\t{line}\n"
  let r ← assemble s (c.dir / "q13.o") []
  report c s!"Q13 `{line}` {if accepts then "accepted" else "refused"} by as"
    (r.isOk == accepts) (match r with | .ok _ => "accepted" | .error m => m)

/-! ## The cases -/

def widthRegs : List (Width × String) :=
  [(.W8, "%al"), (.W16, "%ax"), (.W32, "%eax"), (.W64, "%rax")]

def immLo : Width → Int | .W8 => -128 | .W16 => -32768 | _ => -2147483648
def immHi : Width → Int | .W8 => 255 | .W16 => 65535 | .W32 => 4294967295 | .W64 => 2147483647

def mkImmOp (mk : ∀ {w : Width}, Dst w → Operand w → Operation w) (w : Width) (v : Int) :
    Instr :=
  .regular .W64 w (mk (.reg (.low .rax w)) (.imm (.int64 (Int64.ofInt v))))


/-- One program per immediate position and width, with the two ends of `immFits`. -/
def boundaryPrograms : List (String × Program) := Id.run do
  let mut out := []
  let ops : List (String × (∀ {w : Width}, Dst w → Operand w → Operation w)) :=
    [("mov", .mov), ("add", .add), ("adc", .adc), ("sub", .sub), ("sbb", .sbb), ("and", .and),
     ("or", .or), ("xor", .xor), ("cmp", .cmp), ("test", .test)]
  for (n, mk) in ops do
    for (w, _) in widthRegs do
      out := out ++ [(s!"q13_{n}{suffix w}", [.label "f", .instr (mkImmOp mk w (immLo w)),
        .instr (mkImmOp mk w (immHi w)), retI])]
  for w in [Width.W16, .W32, .W64] do
    let imul (v : Int) : Directive := .instr (.regular .W64 w
      (.imul (some (.reg (.low .rax w))) (.reg (.low .rsi w)) (.imm (.int64 (Int64.ofInt v)))))
    out := out ++ [(s!"q13_imul{suffix w}", [.label "f", imul (immLo w), imul (immHi w), retI])]
  -- The same immediates with a non-accumulator destination (no short accumulator encoding).
  for (n, mk) in ops do
    for (w, _) in widthRegs do
      let i (v : Int) : Directive :=
        .instr (.regular .W64 w (mk (.reg (.low .r9 w)) (.imm (.int64 (Int64.ofInt v)))))
      out := out ++ [(s!"q13_{n}{suffix w}_r9", [.label "f", i (immLo w), i (immHi w), retI])]
  let shs : List (String × (∀ {w : Width}, Dst w → ShiftCountExpr → Operation w)) :=
    [("shl", .shl), ("shr", .shr), ("sar", .sar), ("rol", .rol), ("ror", .ror), ("rcl", .rcl),
     ("rcr", .rcr)]
  for (n, mk) in shs do
    for w in [Width.W8, .W16, .W32, .W64] do
      let sh (v : Int) : Directive :=
        .instr (.regular .W64 w (mk (.reg (.low .rdx w)) (.imm8 (.int64 (Int64.ofInt v)))))
      out := out ++ [(s!"q13_{n}{suffix w}", [.label "f", sh 1, sh 255, retI])]
  for w in [Width.W16, .W32, .W64] do
    let d (left : Bool) (v : Int) : Directive :=
      let c := ShiftCountExpr.imm8 (.int64 (Int64.ofInt v))
      .instr (.regular .W64 w (if left then .shld (.reg (.low .rax w)) (.low .rsi w) c
        else .shrd (.reg (.low .rax w)) (.low .rsi w) c))
    out := out ++ [(s!"q13_shld{suffix w}", [.label "f", d true 1, d true 255, retI]),
      (s!"q13_shrd{suffix w}", [.label "f", d false 1, d false 255, retI])]
  return out

def runCases (c : Ctx) : IO Unit := do
  -- Toolchain pins: the alias table, measured with `as` and LLVM 15.
  pin c "addb" "\taddb\t$255, %al\n\taddb\t$-1, %al\n"
    [("04 ff", "addb\t$-1, %al"), ("04 ff", "addb\t$-1, %al")]
  pin c "movl" "\tmovl\t$-1, %edx\n\tmovl\t$4294967295, %edx\n"
    [("ba ff ff ff ff", "movl\t$4294967295, %edx"), ("ba ff ff ff ff", "movl\t$4294967295, %edx")]
  pin c "shlq1" "\tshlq\t$1, %rax\n" [("48 d1 e0", "shlq\t%rax")]
  pin c "xchgq" "\txchgq\t%rax, %rax\n" [("90", "nop")]
  pin c "xchgl" "\txchgl\t%eax, %ecx\n\txchgl\t%ecx, %eax\n"
    [("91", "xchgl\t%ecx, %eax"), ("91", "xchgl\t%ecx, %eax")]
  pin c "ret" "\tret\n" [("c3", "retq")]
  pin c "movabsq" "\tmovabsq\t$81985529216486895, %rcx\n"
    [("48 b9 ef cd ab 89 67 45 23 01", "movabsq\t$81985529216486895, %rcx")]
  pin c "jmp" ".Lx:\n\tjmp\t.Ly\n.Ly:\n\tjne\t.Lx\n"
    [("eb 00", "jmp\t0x2 <asm_extern_pin_jmp+0x2>"), ("75 fc", "jne\t0x0 <asm_extern_pin_jmp>")]
  pin c "p2align" "\taddq\t$1, %rax\n\t.p2align\t4\n\tret\n"
    [("48 83 c0 01", "addq\t$1, %rax"),
     ("66 66 2e 0f 1f 84 00 00 00 00 00", "nopw\t%cs:(%rax,%rax)"), ("90", "nop"), ("c3", "retq")]
  -- Q13: `as` accepts both ends of every `immFits` range and refuses the value above it.
  for (w, r) in widthRegs do
    for op in ["mov", "add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test"] do
      if !(op == "mov" && w == .W64) then
        pinAs c s!"{op}{suffix w} ${immLo w}, {r}" true
        pinAs c s!"{op}{suffix w} ${immHi w}, {r}" true
        pinAs c s!"{op}{suffix w} ${immHi w + 1}, {r}" false
  for op in ["add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test"] do
    pinAs c s!"{op}q $-2147483649, %rax" false
  for op in ["mov", "add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test"] do
    pinAs c s!"{op}b $256, %r9b" false
    pinAs c s!"{op}w $65536, %r9w" false
    pinAs c s!"{op}l $4294967296, %r9d" false
  for op in ["add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test"] do
    pinAs c s!"{op}q $2147483648, %r9" false
  for op in ["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"] do
    pinAs c s!"{op}q $255, %rdx" true
    pinAs c s!"{op}q $256, %rdx" false
  for op in ["shld", "shrd"] do
    pinAs c s!"{op}q $255, %rsi, %rax" true
    pinAs c s!"{op}q $256, %rsi, %rax" false
  pinAs c "imulw $65535, %si, %ax" true
  pinAs c "imull $4294967295, %esi, %eax" true
  pinAs c "imulq $-2147483648, %rsi, %rax" true
  pinAs c "imull $4294967296, %esi, %eax" false
  pinAs c "leaq 2147483648(%rax), %rax" false
  pinAs c "imulw $65536, %si, %ax" false
  pinAs c "imulq $2147483648, %rsi, %rax" false
  pinAs c "shlq $256, %rax" false
  -- Below the range, `as` is more permissive than `immFits`: it silently truncates
  -- `addb $-129, %al` to `addb $127, %al`. `immFits` keeps such values out.
  pinAs c "addb $-129, %al" true
  pin c "addb_m129" "\taddb\t$-129, %al\n" [("04 7f", "addb\t$127, %al")]
  caseEmitRejects c "q13_below" ⸨prog| f: addb $-129, %al; ret⸩ "does not fit in 8 bits"
  for (n, p) in boundaryPrograms do
    caseEmit c n p .accept

  -- Accepted objects.
  caseEmit c "all_forms" allForms .accept
  -- The same forms, assembled from the text Kraken parsed rather than from the emitter's output:
  -- this ties the listing parser's operand order and names to Kraken's reading of AT&T syntax,
  -- independently of the emitter.
  caseSource c "all_forms_text" (← IO.FS.readFile "tests/AsmExternTests/AllForms.s") allForms
    .accept
  caseEmit c "double" double .accept
  caseEmit c "branches" branches .accept
  caseEmit c "addb255" addb255 .accept
  caseEmit c "addbm1" addbm1 .accept
  caseEmit c "movlm1" movlm1 .accept
  caseEmit c "movl4g" movl4g .accept
  caseEmit c "shlq1" shlq1 .accept
  -- The effective-bits comparison: the object of either spelling matches either literal.
  caseSource c "alias_addb" "\taddb\t$-1, %al\n\tret\n" addb255 .accept
  caseSource c "alias_movl" "\tmovl\t$4294967295, %edx\n\tret\n" movlm1 .accept
  caseSource c "alias_shl" "\tshlq\t%rax\n\tret\n" shlq1 .accept
  -- `xchgq %rax, %rax` assembles to the same byte as `nop`, so its object is `nop`'s.
  caseSource c "xchg_is_nop" "\txchgq\t%rax, %rax\n\tret\n" nopRet .accept

  -- Rejected objects: emitter faults the certificate does not share.
  caseEmit c "emitter_fault" double
    (.reject "instruction 2 decodes as `addq $-4, %rax`, but the literal has `addq $-5, %rax`")
    (edit := replace "$-5" "$-4")
  caseEmit c "wrong_register" addRsi (.reject "instruction 1 decodes as `addq %rdi, %rax`")
    (edit := replace "%rsi" "%rdi")
  caseEmit c "wrong_width" addlEsi (.reject "instruction 1 decodes as `addq %rsi, %rax`")
    (edit := replace "addl\t%esi, %eax" "addq\t%rsi, %rax")
  caseEmit c "wrong_disp" leaProg (.reject "instruction 1 decodes as `leaq 12(%rdi,%rsi,4), %rax`")
    (edit := replace "8(%rdi" "12(%rdi")
  caseEmit c "wrong_target" branches (.reject "instruction 2 decodes as `je")
    (lit := branchesWrong)
  caseSource c "shift_count" "\tshlq\t%rax\n\tret\n" shlq2
    (.reject "instruction 1 decodes as `shlq %rax`, but the literal has `shlq $2, %rax`")
  caseSource c "extra_instruction" "\tnop\n\tnop\n\tnop\n\tret\n" extraNop
    (.reject "the object has 4 instructions, but the literal has 3")
  caseEmit c "trailing_byte" nopRet (.reject "the object has 3 instructions, but the literal has 2")
    (edit := replace "\tret\n" "\tret\n\t.byte\t0x90\n")
  -- `xchg`: not emitted, not in a literal, and not accepted in an object.
  caseEmitRejects c "xchg_emit" xchgId.prog "`xchg` is not supported"
  caseSource c "xchg_literal" "\txchgl\t%eax, %ecx\n\tret\n" xchgId.prog
    (.reject "`xchg` is not supported")
  caseSource c "xchg_object" "\txchgl\t%eax, %ecx\n\tret\n" nopRet
    (.reject "instruction 1 decodes as `xchgl %ecx, %eax`: `xchgl %ecx, %eax` is not a form the emitter produces")
  -- Alignment: not emitted, not in a literal, and padding in an object is extra instructions.
  caseEmitRejects c "align_emit" alignId.prog "alignment directives are not allowed inside a routine"
  caseSource c "align_literal" "\taddq\t$1, %rax\n\t.p2align\t4\n\tret\n" alignId.prog
    (.reject "alignment directives are not allowed inside a routine")
  caseSource c "align_object" "\taddq\t$1, %rax\n\t.p2align\t4\n\tret\n"
    ⸨prog| f: addq $1, %rax; ret⸩ (.reject "the object has 4 instructions, but the literal has 2")
  -- ELF structure.
  caseEmit c "relocation" ⸨prog| f: jmp l; l: ret⸩ (.reject "unexpected section `.rela.text.asm_extern_relocation`")
    (edit := replace "jmp\t.Lasm_extern_relocation_1" "jmp\tmemcpy")
  caseEmit c "not_hidden" nopRet (.reject "is not STV_HIDDEN")
    (edit := replace "\t.hidden\tasm_extern_not_hidden\n" "")
  caseEmit c "extra_symbol" nopRet (.reject "`.symtab` must hold exactly two symbols")
    (edit := replace "\tret\n" "\t.globl\tother\nother:\n\tret\n")
  caseEmit c "extra_section" nopRet (.reject "unexpected section `.data.x`")
    (edit := replace "\t.section\t.note.GNU-stack" "\t.section\t.data.x,\"aw\"\n\t.byte\t1\n\t.section\t.note.GNU-stack")
  -- The SHSTK property note: exactly the emitter's 32 bytes. `as` would add its own
  -- `ISA_1_USED` property under `-mx86-used-note=yes`; an IBT bit, or no note at all, is rejected.
  caseEmit c "property_note" nopRet
    (.reject "section `.note.gnu.property` is not exactly the SHSTK property note")
    (flags := some #["--64", "-mx86-used-note=yes", "--fatal-warnings"])
  caseEmit c "property_note_ibt" nopRet
    (.reject "section `.note.gnu.property` is not exactly the SHSTK property note")
    (edit := replace "\t.long\t0xc0000002\n\t.long\t4\n\t.long\t2\n"
      "\t.long\t0xc0000002\n\t.long\t4\n\t.long\t3\n")
  caseEmit c "property_note_missing" nopRet
    (.reject "the object must have exactly one section `.note.gnu.property`")
    (edit := replace Emit.shstkNote "")
  caseEmit c "alignment_8" nopRet (.reject "is 8, not 16")
    (edit := replace ".p2align\t4" ".p2align\t3")
  caseEmit c "section_flags" nopRet (.reject "section `.text.asm_extern_section_flags` does not have the expected type, flags")
    (edit := replace "\"ax\",@progbits" "\"axl\",@progbits")
  -- `R` (SHF_GNU_RETAIN) makes `as` mark the file ELFOSABI_GNU, which the header check refuses.
  caseEmit c "osabi_gnu" nopRet (.reject "the ELF identification is not ELF64, little-endian")
    (edit := replace "\"ax\",@progbits" "\"axR\",@progbits")
  caseEmit c "symbol_size" nopRet (.reject "is not the size of")
    (edit := replace ", .Lasm_extern_symbol_size_end-asm_extern_symbol_size" ", 1")
  caseEmit c "other_symbol" nopRet (.reject "unexpected section `.text.asm_extern_other`")
    (lit := nopRet) (edit := replace "asm_extern_other_symbol" "asm_extern_other")
  -- Prefixes that LLVM's printer drops or that change the instruction (`checkEncoding`).
  caseSource c "prefix_66_nop" "\t.byte\t0x66, 0x90\n\tret\n" nopRet
    (.reject "`nop` must be encoded as the single byte 90")
  caseSource c "prefix_2e_nop" "\t.byte\t0x2e, 0x90\n\tret\n" nopRet
    (.reject "`nop` must be encoded as the single byte 90")
  caseSource c "rex_nop" "\t.byte\t0x48, 0x90\n\tret\n" nopRet
    (.reject "`nop` must be encoded as the single byte 90")
  caseSource c "prefix_ds_add" "\t.byte\t0x3e, 0x48, 0x01, 0xf0\n\tret\n" addRsi
    (.reject "unexpected legacy prefixes")
  caseSource c "prefix_66_rexw_add" "\t.byte\t0x66, 0x48, 0x01, 0xf0\n\tret\n" addRsi
    (.reject "unexpected legacy prefixes")
  caseSource c "prefix_lock_add" "\t.byte\t0xf0, 0x48, 0x01, 0xf0\n\tret\n" addRsi
    (.reject "the object has 3 instructions, but the literal has 2")
  caseSource c "prefix_repne_add" "\t.byte\t0xf2, 0x48, 0x01, 0xf0\n\tret\n" addRsi
    (.reject "decodes as `repne")
  caseSource c "rex_then_rex" "\t.byte\t0x40, 0x48, 0x01, 0xf0\n\tret\n" addRsi
    (.reject "the object has 3 instructions, but the literal has 2")
  caseSource c "addr32_lea_abs" "\t.byte\t0x67, 0x48, 0x8d, 0x04, 0x25, 0xf8, 0xff, 0xff, 0xff\n\tret\n"
    ⸨prog| f: leaq -8, %rax; ret⸩ (.reject "instruction 1")
  caseSource c "addr32_lea_base" "\t.byte\t0x67, 0x48, 0x8d, 0x47, 0x08\n\tret\n"
    ⸨prog| f: leaq 8(%rdi), %rax; ret⸩ (.reject "instruction 1 decodes as `leaq 8(%edi), %rax`")
  -- `66 0f 85 rel16`: LLVM decodes a 16-bit displacement, which is where the layout puts `l`.
  caseSource c "prefix_66_jne" "\t.byte\t0x66, 0x0f, 0x85, 0x00, 0x00\n\tret\n"
    ⸨prog| f: jne l; l: ret⸩ (.reject "this instruction takes no prefixes")
  caseSource c "rexw_jmp" "\t.byte\t0x48, 0xeb, 0x00\n\tret\n"
    ⸨prog| f: jmp l; l: ret⸩ (.reject "this instruction takes no prefixes")
  caseSource c "prefix_66_jmp" "\t.byte\t0x66, 0xeb, 0x00\n\tret\n"
    ⸨prog| f: jmp l; l: ret⸩ (.reject "this instruction takes no prefixes")
  -- From adversarial testing: `f2`/`f3` on `0f` opcodes, `66` on 8-bit and widthless forms,
  -- and a legacy prefix after REX (which makes the CPU ignore the REX).
  caseSource c "f3_cmove" "\t.byte\t0xf3, 0x0f, 0x44, 0xc7\n\tret\n" ⸨prog| f: cmovel %edi, %eax; ret⸩
    (.reject "instruction 1")
  caseSource c "f2_bswap" "\t.byte\t0xf2, 0x0f, 0xc8\n\tret\n" ⸨prog| f: bswapl %eax; ret⸩
    (.reject "instruction 1")
  -- `f3 0f bc` and `f3 0f bd` are `tzcnt` and `lzcnt`, which run as `bsf` and `bsr` only on CPUs
  -- without BMI1 and LZCNT; and the two opcodes must not be swapped.
  caseSource c "f3_bsf_is_tzcnt" "\t.byte\t0xf3, 0x0f, 0xbc, 0xc7\n\tret\n"
    ⸨prog| f: bsfl %edi, %eax; ret⸩ (.reject "instruction 1")
  caseSource c "f3_bsr_is_lzcnt" "\t.byte\t0xf3, 0x48, 0x0f, 0xbd, 0xc7\n\tret\n"
    ⸨prog| f: bsrq %rdi, %rax; ret⸩ (.reject "instruction 1")
  caseSource c "bsr_for_bsf" "\t.byte\t0x0f, 0xbd, 0xc7\n\tret\n"
    ⸨prog| f: bsfl %edi, %eax; ret⸩ (.reject "instruction 1")
  caseSource c "bsf_operands_swapped" "\t.byte\t0x0f, 0xbc, 0xf8\n\tret\n"
    ⸨prog| f: bsfl %edi, %eax; ret⸩ (.reject "instruction 1")
  caseSource c "f3_sete" "\t.byte\t0xf3, 0x0f, 0x94, 0xc0\n\tret\n" ⸨prog| f: sete %al; ret⸩
    (.reject "instruction 1")
  caseSource c "f3_imul" "\t.byte\t0xf3, 0x48, 0x0f, 0xaf, 0xc7\n\tret\n"
    ⸨prog| f: imulq %rdi, %rax; ret⸩ (.reject "instruction 1")
  caseSource c "f2_je_rel32" "\t.byte\t0xf2, 0x0f, 0x84, 0, 0, 0, 0\n\tret\n"
    ⸨prog| f: je l; l: ret⸩ (.reject "instruction 1")
  caseSource c "66_addb" "\t.byte\t0x66, 0x40, 0x00, 0xf8\n\tret\n" ⸨prog| f: addb %dil, %al; ret⸩
    (.reject "instruction 1 (`addb %dil, %al`) is not accepted: unexpected legacy prefixes")
  caseSource c "66_sete" "\t.byte\t0x66, 0x0f, 0x94, 0xc0\n\tret\n" ⸨prog| f: sete %al; ret⸩
    (.reject "unexpected legacy prefixes")
  caseSource c "66_cld" "\t.byte\t0x66, 0xfc\n\tret\n" ⸨prog| f: cld; ret⸩
    (.reject "instruction 1")
  caseSource c "rex_then_cs" "\t.byte\t0x48, 0x2e, 0x01, 0xf8\n\tret\n" ⸨prog| f: addq %rdi, %rax; ret⸩
    (.reject "the object has 3 instructions, but the literal has 2")
  caseSource c "rep_ret" "\tnop\n\t.byte\t0xf3, 0xc3\n" nopRet (.reject "instruction 2")
  caseSource c "retw" "\tnop\n\t.byte\t0x66, 0xc3\n" nopRet (.reject "instruction 2 decodes as `retw`")
  -- Immediate extension: the 64-bit `movq` form sign-extends its imm32, `movabsq` does not.
  caseSource c "movq_sext_vs_movabs" "\tmovq\t$-1, %rax\n\tret\n"
    ⸨prog| f: movabsq $4294967295, %rax; ret⸩
    (.reject "instruction 1 decodes as `movq $-1, %rax`, but the literal has `movabsq $4294967295, %rax`")
  caseSource c "movl_vs_movabs" "\tmovl\t$-1, %eax\n\tret\n"
    ⸨prog| f: movabsq $4294967295, %rax; ret⸩ (.reject "instruction 1 decodes as `movl $4294967295, %eax`")
  -- A negative sign-extended imm8 (`83 /0 ib`): its effective bits are the extended value.
  caseEmit c "imm8_sext" ⸨prog| f: addl $-1, %ecx; addw $-128, %cx; addq $-1, %r9; ret⸩ .accept
  pin c "imm8_sext" "\taddl\t$-1, %ecx\n\taddw\t$-1, %cx\n"
    [("83 c1 ff", "addl\t$-1, %ecx"), ("66 83 c1 ff", "addw\t$-1, %cx")]
  caseSource c "imm8_sext_vs_255" "\taddl\t$-1, %ecx\n\tret\n" ⸨prog| f: addl $255, %ecx; ret⸩
    (.reject "instruction 1 decodes as `addl $-1, %ecx`, but the literal has `addl $255, %ecx`")
  -- Section roles: an allowed name with the wrong flags (an executable-stack note) is rejected.
  caseEmit c "exec_stack_note" nopRet
    (.reject "section `.note.GNU-stack` does not have the expected type, flags")
    (edit := replace "\t.section\t.note.GNU-stack,\"\"" "\t.section\t.note.GNU-stack,\"x\"")
  -- Whole-program admission.
  -- Injection: a label, symbol or header text carrying a line break and an instruction.
  let inj : Kraken.Label := "x\n\tmovq\t$1, %rax\n#"
  let injProg : Program := [.label "f", .instr (.regular .W64 .W64 (.jcc .z inj)),
    .label inj, .instr (.regular .W64 .W64 .ret)]
  caseEmitRejects c "label_injection" injProg "is not of the form"
  caseSource c "label_injection_literal" "\tjz\t.Lx\n.Lx:\n\tmovq\t$1, %rax\n\tret\n" injProg
    (.reject "is not of the form")
  caseEmitRejects c "entry_injection" [.label "f\n\tnop", .instr (.regular .W64 .W64 .ret)]
    "is not of the form"
  caseEmitRejects c "label_quote" [.label "f", .instr (.regular .W64 .W64 (.jmp
    (.rel (.sub (.label "a\"b") .after_current_instruction)))), .label "a\"b", .instr (.regular .W64 .W64 .ret)]
    "is not of the form"
  report c "symbol_injection" (emit "f\n\tnop" "d" "M" nopRet "f" []).toOption.isNone "accepted"
  -- The header comment stays one line: the next line is the section directive.
  let hdrOk : Bool := match emit "asm_extern_h" "a\n\tmovq\t$1, %rax" "M\r\n\tnop" nopRet "f" [] with
    | .ok s => ((s.splitOn "\n").drop 1).head? == some "\t.section\t.text.asm_extern_h,\"ax\",@progbits"
    | .error _ => false
  report c "header_injection" hdrOk "the header comment let a line break through"
  caseEmitRejects c "trailing_jump_emit" ⸨prog| f: jz e; ret; e:⸩ "label `e` follows the last instruction"
  caseSource c "trailing_jump" "\tjz\t.Lx\n\tret\n.Lx:\n" ⸨prog| f: jz e; ret; e:⸩
    (.reject "label `e` follows the last instruction")
  caseEmitRejects c "no_final_ret" ⸨prog| f: nop⸩ "the program must end in `ret`"
  caseSource c "no_final_ret_literal" "\tnop\n" ⸨prog| f: nop⸩ (.reject "the program must end in `ret`")
  -- The literal: layout, closedness, entry, and the admitted forms.
  caseEmit c "duplicate_label" dupRet (.reject "label `f` is defined more than once") (lit := dupLabel)
  caseEmitRejects c "duplicate_label_emit" dupLabel "label `f` is defined more than once"
  caseEmit c "undefined_label" ⸨prog| f: jmp l; l: ret⸩ (.reject "refers to label `nowhere`")
    (lit := undefinedLabel)
  caseEmitRejects c "undefined_label_emit" undefinedLabel "refers to label `nowhere`"
  caseEmitRejects c "entry_not_first" entryNotFirst "must be the first directive"
  caseEmitRejects c "btc" btcId.prog "`btc` is not supported"
  caseEmitRejects c "memory_operand" addMem "memory destinations are not allowed"
  caseEmitRejects c "rsp_write" rspWrite "`rsp` may not be written"
  caseSource c "btc_literal" "\tbtcq\t$5, %rax\n\tret\n" btcId.prog
    (.reject "`btc` is not supported")
  -- Q16: a `%cl` count at 32 bits is admitted.
  caseEmit c "shl_cl_32" shlCl32 .accept
  caseSource c "shl_cl_32_literal" "\tshll\t%cl, %eax\n\tret\n" shlCl32 .accept

/-- SSE rows: the emitter, the object check and the record on SSE rows and constants. -/
def floatCases (c : Ctx) : IO Unit := do
  caseEmit c "float_fmin" fminLike .accept
  caseEmit c "float_forms" floatForms .accept
  caseEmit c "float_load_b" loadB .accept
  -- SSE rows and no constants: LLVM still prints lane comments (`# xmm0 = xmm1[0],xmm0[1,2,3]`).
  caseEmit c "float_movss_noconst" (⸨prog| f: movss %xmm1, %xmm0; ret⸩) .accept
  caseEmit c "float_movsd_noconst" (⸨prog| f: movsd %xmm1, %xmm0; ret⸩) .accept
  caseEmit c "float_movq_noconst" (⸨prog| f: movq %xmm1, %xmm0; ret⸩) .accept
  -- A constant byte changed in the source (an emitter fault the certificate does not share).
  caseEmit c "float_data_byte" fminLike
    (.reject "the section's bytes after the code and the padding (offset 19) are not the literal's constants")
    (edit := replace "\t.byte\t0,0,192,127\n" "\t.byte\t0,0,192,126\n")
  -- A constant missing, or one byte too many.
  caseEmit c "float_data_short" fminLike
    (.reject "the code covers 19 bytes, the padding 0 and the constants 4, but the section has 22")
    (edit := replace "\t.byte\t0,0,192,127\n" "\t.byte\t0,0,192\n")
  caseEmit c "float_data_long" fminLike
    (.reject "the code covers 19 bytes, the padding 0 and the constants 4, but the section has 24")
    (edit := replace "\t.byte\t0,0,192,127\n" "\t.byte\t0,0,192,127,0\n")
  -- The RIP target is the wrong constant.
  caseEmit c "float_rip_target" loadB (.reject "instruction 1 decodes as `movss") (lit := loadA)
  -- Prefixes on SSE rows (`checkEncoding`).
  caseSource c "float_rexw_addss" "\t.byte\t0xf3, 0x48, 0x0f, 0x58, 0xc1\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    addssProg (.reject "the REX.W bit does not match")
  caseSource c "float_66_addss" "\t.byte\t0x66, 0xf3, 0x0f, 0x58, 0xc1\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    addssProg (.reject "instruction 1")
  caseSource c "float_ds_addss" "\t.byte\t0x3e, 0xf3, 0x0f, 0x58, 0xc1\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    addssProg (.reject "instruction 1")
  caseSource c "float_addr32_movss"
    "\t.byte\t0x67, 0xf3, 0x0f, 0x10, 0x05, 0x01, 0x00, 0x00, 0x00\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    (⸨prog| f: movss LC(%rip), %xmm0; ret⸩ ++ nanConst) (.reject "instruction 1")
  -- The packed SSE2 rows (`ssePrefix`), and encodings of other instructions with their text.
  caseEmit c "packed_forms" packedForms .accept
  caseSource c "packed_pcmpeqw" "\t.byte\t0x66, 0x0f, 0x75, 0xc1\n\tret\n" pcmpeqbProg
    (.reject "instruction 1")
  caseSource c "packed_mmx_pcmpeqb" "\t.byte\t0x0f, 0x74, 0xc1\n\tret\n" pcmpeqbProg
    (.reject "instruction 1")
  caseSource c "packed_rexw_pcmpeqb" "\t.byte\t0x66, 0x48, 0x0f, 0x74, 0xc1\n\tret\n" pcmpeqbProg
    (.reject "the REX.W bit does not match")
  caseSource c "packed_movdqa_for_movdqu" "\t.byte\t0x66, 0x0f, 0x6f, 0x07\n\tret\n" movdquProg
    (.reject "instruction 1")
  caseSource c "packed_lddqu_for_movdqu" "\t.byte\t0xf2, 0x0f, 0xf0, 0x07\n\tret\n" movdquProg
    (.reject "instruction 1")
  caseSource c "packed_66_movdqu" "\t.byte\t0x66, 0xf3, 0x0f, 0x6f, 0x07\n\tret\n" movdquProg
    (.reject "instruction 1")
  caseSource c "packed_rexw_pmovmskb" "\t.byte\t0x66, 0x48, 0x0f, 0xd7, 0xd1\n\tret\n"
    pmovmskbProg (.reject "instruction 1")
  caseSource c "packed_mmx_pmovmskb" "\t.byte\t0x0f, 0xd7, 0xd1\n\tret\n" pmovmskbProg
    (.reject "instruction 1")
  caseEmitRejects c "packed_movdqa_mem" (⸨prog| f: movdqa (%rdi), %xmm0; ret⸩)
    "its source must be a constant"
  caseEmitRejects c "packed_pcmpeqb_mem" (⸨prog| f: pcmpeqb (%rdi), %xmm0; ret⸩)
    "its source must be a constant"
  caseEmitRejects c "packed_movdqu_store" (⸨prog| f: movdqu %xmm0, (%rdi); ret⸩)
    "stores are not allowed"
  caseEmitRejects c "packed_pmovmskb_64" (⸨prog| f: pmovmskb %xmm0, %rdx; ret⸩)
    "32-bit destination only"
  caseEmitRejects c "packed_movdqu_span" (⸨prog| f: movdqu LC(%rip), %xmm0; ret⸩ ++ nanConst)
    "the 16-byte load at label `LC` does not lie inside the constants"
  -- `66 0f d6`, the other `movq xmm, xmm` encoding, is not the one the emitter produces.
  caseSource c "float_movq_66d6" "\t.byte\t0x66, 0x0f, 0xd6, 0xc8\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    (⸨prog| f: movq %xmm1, %xmm0; ret⸩ ++ nanConst) (.reject "instruction 1")
  -- `andps` and `andpd` differ only in the `66` prefix, so each decodes as the other's form.
  caseSource c "float_andpd_no66" "\t.byte\t0x0f, 0x54, 0xc1\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    (⸨prog| f: andpd %xmm1, %xmm0; ret⸩ ++ nanConst) (.reject "instruction 1")
  caseSource c "float_andps_66" "\t.byte\t0x66, 0x0f, 0x54, 0xc1\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    (⸨prog| f: andps %xmm1, %xmm0; ret⸩ ++ nanConst) (.reject "instruction 1")
  caseSource c "float_rexw_xorps" "\t.byte\t0x48, 0x0f, 0x57, 0xc1\n\tret\n.Lc:\n\t.byte\t0,0,192,127\n"
    (⸨prog| f: xorps %xmm1, %xmm0; ret⸩ ++ nanConst) (.reject "the REX.W bit does not match")
  -- `orps` and `xorps` differ in the opcode byte only.
  caseEmit c "float_orps_xorps" (⸨prog| f: orps %xmm1, %xmm0; ret⸩) (.reject "instruction 1")
    (lit := ⸨prog| f: xorps %xmm1, %xmm0; ret⸩)
  -- The emitter (and the literal check) reject what the profile does not admit.
  caseEmitRejects c "float_store" (⸨prog| f: movss %xmm0, LC(%rip); ret⸩ ++ nanConst)
    "stores are not allowed"
  caseEmitRejects c "float_movd_store" (⸨prog| f: movd %xmm0, (%rdi); ret⸩ ++ nanConst)
    "stores are not allowed"
  caseEmitRejects c "float_load_rsp" (⸨prog| f: movss (%rsp), %xmm0; ret⸩ ++ nanConst)
    "the 4-byte stack load at 0(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 0, outside the reservation"
  -- Stack memory: red-zone stores and loads at every width, `movss`/`movsd`
  -- to and from the red zone, loads of stack argument words, and both displacement sizes.
  caseEmit c "stack_spill" (⸨prog| f: movq %rdi, -8(%rsp); movq -8(%rsp), %rax; ret⸩) .accept
    (stack := 8)
  caseEmit c "stack_widths" (⸨prog|
    f: movb %dil, -1(%rsp); movw %si, -4(%rsp); movl %edx, -8(%rsp); movq %rcx, -16(%rsp)
       movb -1(%rsp), %al; movw -4(%rsp), %ax; movl -8(%rsp), %eax; movq -16(%rsp), %rax
       ret⸩) .accept (stack := 16)
  caseEmit c "stack_sse" (⸨prog|
    f: movss %xmm0, -4(%rsp); movsd %xmm1, -16(%rsp); movss -4(%rsp), %xmm2
       movsd -16(%rsp), %xmm3; addsd -16(%rsp), %xmm3; ret⸩) .accept (stack := 16)
  caseEmit c "stack_args" (⸨prog|
    f: movq 8(%rsp), %rax; movl 16(%rsp), %ecx; movsd 8(%rsp), %xmm0; ret⸩) .accept (args := 2)
  caseEmit c "stack_disp32" (⸨prog|
    f: movq %rdi, -128(%rsp); movq -128(%rsp), %rax; movq 128(%rsp), %rcx; ret⸩) .accept
    (stack := 128) (args := 16)
  -- An edited displacement, or a store turned into a load, is not the literal.
  caseEmit c "stack_disp_edit" (⸨prog| f: movq %rdi, -8(%rsp); movq -8(%rsp), %rax; ret⸩)
    (.reject "instruction 1") (stack := 16)
    (edit := replace "%rdi, -8(%rsp)" "%rdi, -16(%rsp)")
  caseEmit c "stack_dir_edit" (⸨prog| f: movq %rdi, -8(%rsp); movq -8(%rsp), %rax; ret⸩)
    (.reject "instruction 1") (stack := 8)
    (edit := replace "%rdi, -8(%rsp)" "-8(%rsp), %rdi")
  -- Stack accesses outside the reservation and the stack arguments.
  caseEmitRejects c "stack_ret_store" (⸨prog| f: movq %rdi, (%rsp); ret⸩)
    "the 8-byte stack store at 0(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 0, outside the reservation" (stack := 8) (args := 1)
  caseEmitRejects c "stack_arg_store" (⸨prog| f: movq %rdi, 8(%rsp); ret⸩)
    "the 8-byte stack store at 8(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 8, outside the reservation" (stack := 8) (args := 1)
  caseEmitRejects c "stack_below_reserve" (⸨prog| f: movq %rdi, -16(%rsp); ret⸩)
    "the 8-byte stack store at -16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset -16, outside the reservation [-8, 0)"
    (stack := 8)
  caseEmitRejects c "stack_straddle" (⸨prog| f: movq %rdi, -4(%rsp); ret⸩)
    "the 8-byte stack store at -4(%rsp), with `rsp` at the entry `rsp`, lies at entry offset -4, outside the reservation" (stack := 8)
  caseEmitRejects c "stack_past_args" (⸨prog| f: movq 16(%rsp), %rax; ret⸩)
    "the 8-byte stack load at 16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 16, outside" (args := 1)
  caseEmitRejects c "stack_index" (⸨prog| f: movq -8(%rsp,%rax), %rcx; ret⸩)
    "takes no index register" (stack := 8)
  caseEmitRejects c "stack_sub_rsp" (⸨prog| f: subq $8, %rsp; ret⸩)
    "`ret` with `rsp` 8 bytes below the entry `rsp`" (stack := 8)
  -- Frames: `push` and `pop` (with and without a REX prefix), `sub` and `add` of `rsp` with 8-
  -- and 32-bit immediates, immediate stores at every width, and stack accesses inside a frame.
  caseEmit c "frame_push_pop" (⸨prog|
    f: pushq %r14; pushq %rbx; movq 24(%rsp), %rax; movq 32(%rsp), %rbx; addq %rbx, %rax
       popq %rbx; popq %r14; ret⸩) .accept (stack := 16) (args := 3)
  caseEmit c "frame_sub_add" (⸨prog|
    f: subq $8, %rsp; subq $200, %rsp; movb $-1, (%rsp); movw $300, 2(%rsp); movl $-5, 4(%rsp)
       movq $-2147483648, 200(%rsp); movq %rdi, -128(%rsp); movq 200(%rsp), %rax
       addq $200, %rsp; movq 0(%rsp), %rcx; addq $8, %rsp; ret⸩) .accept (stack := 336)
  -- An edited immediate, register or adjustment is not the literal.
  caseEmit c "frame_imm_edit" (⸨prog| f: subq $16, %rsp; movq $7, 8(%rsp); addq $16, %rsp; ret⸩)
    (.reject "instruction 2") (stack := 16) (edit := replace "$7, 8(%rsp)" "$8, 8(%rsp)")
  caseEmit c "frame_sub_edit" (⸨prog| f: subq $16, %rsp; movq $7, 8(%rsp); addq $16, %rsp; ret⸩)
    (.reject "instruction 1") (stack := 32) (edit := replace "subq\t$16" "subq\t$32")
  caseEmit c "frame_pop_edit" (⸨prog| f: pushq %rbx; popq %rbx; ret⸩)
    (.reject "instruction 2") (stack := 8) (edit := replace "popq\t%rbx" "popq\t%rbp")
  -- `push` with REX.W or an operand-size prefix, which the emitter never writes.
  caseSource c "frame_push_rexw" "\t.byte\t0x48, 0x53\n\tpopq\t%rbx\n\tret\n"
    (⸨prog| f: pushq %rbx; popq %rbx; ret⸩) (.reject "take no REX.W bit") (stack := 8)
  caseSource c "frame_pop_rexw" "\tpushq\t%rbx\n\t.byte\t0x48, 0x5b\n\tret\n"
    (⸨prog| f: pushq %rbx; popq %rbx; ret⸩) (.reject "take no REX.W bit") (stack := 8)
  caseSource c "frame_push_66" "\t.byte\t0x66, 0x53\n\tpopq\t%rbx\n\tret\n"
    (⸨prog| f: pushq %rbx; popq %rbx; ret⸩) (.reject "instruction 1") (stack := 8)
  caseSource c "frame_push_ds" "\t.byte\t0x3e, 0x53\n\tpopq\t%rbx\n\tret\n"
    (⸨prog| f: pushq %rbx; popq %rbx; ret⸩) (.reject "instruction 1") (stack := 8)
  -- The frame rules, in the emitter.
  caseEmitRejects c "frame_over_budget" (⸨prog| f: pushq %rbx; pushq %rbp; popq %rbp; popq %rbx; ret⸩)
    "past the stack budget of 8 bytes" (stack := 8)
  caseEmitRejects c "frame_ret_in_frame" (⸨prog| f: pushq %rbx; ret⸩)
    "`ret` with `rsp` 8 bytes below the entry `rsp`" (stack := 8)
  caseEmitRejects c "frame_load_after_up" (⸨prog| f: pushq %rbx; popq %rbx; movq -8(%rsp), %rax; ret⸩)
    "lies below `rsp` after `rsp` has moved up" (stack := 8)
  caseEmitRejects c "stack_store_rip" (⸨prog| f: movq %rdi, LC(%rip); ret⸩ ++ nanConst)
    "memory destinations are not allowed" (stack := 8)
  caseEmitRejects c "stack_store_sse_rdi" (⸨prog| f: movsd %xmm0, (%rdi); ret⸩)
    "stores are not allowed" (stack := 8)
  caseEmitRejects c "float_load_code_label" (⸨prog| f: movss f(%rip), %xmm0; ret⸩ ++ nanConst)
    "must name a label after the last instruction"
  caseEmitRejects c "float_load_span"
    (⸨prog| f: movss LC(%rip), %xmm0; ret⸩ ++
      ([.byteArray ⟨#[0, 0]⟩, .label "LC", .byteArray ⟨#[0, 0]⟩] : Program))
    "the 4-byte load at label `LC` does not lie inside the constants"
  caseEmitRejects c "float_data_in_code"
    ([.label "f", .byteArray ⟨#[0]⟩] ++ ⸨prog| ret⸩) "data must follow the last instruction"
  caseEmitRejects c "float_jump_to_const" (⸨prog| f: jmp LC; ret⸩ ++ nanConst)
    "label `LC` follows the last instruction"
  caseEmitRejects c "float_addps" (⸨prog| f: addps %xmm1, %xmm0; ret⸩)
    "`addps` is outside the profile"
  caseEmitRejects c "float_xmm16"
    [.label "f", .instr (.avx .W64 .W128 (.adds .W32 (.xmm .mm16) (.avx (.xmm .mm0)))), retI]
    "need an EVEX encoding"
  caseEmitRejects c "float_movaps_mem" (⸨prog| f: movaps LC(%rip), %xmm0; ret⸩ ++ nanConst)
    "the 16-byte load at label `LC` does not lie inside the constants"
  -- Aligned 16-byte loads: the constants start at a multiple of 16 from the start of the
  -- section, after zero padding.
  caseEmit c "aligned_movaps" alignedPs .accept
  caseEmit c "aligned_movapd" alignedPd .accept
  caseEmit c "aligned_movdqa" alignedDqa .accept
  caseEmit c "aligned_pcmpeqb" alignedEqb .accept
  -- Code of exactly 16 bytes: the padding is empty.
  caseEmit c "aligned_pad_empty"
    (⸨prog| f: movaps LC(%rip), %xmm0; movq %xmm0, %rax; xorq %rdi, %rax; ret⸩ ++ const16) .accept
  caseEmit c "aligned_pad_nonzero" alignedPs
    (.reject "the 8 bytes of padding after the code (offset 8) are not zero")
    (edit := replace "&15, 1, 0\n" "&15, 1, 1\n")
  caseEmit c "aligned_pad_missing" alignedPs
    (.reject "the code covers 8 bytes, the padding 8 and the constants 16, but the section has 24")
    (edit := replace "&15, 1, 0\n" "&0, 1, 0\n")
  caseEmit c "aligned_pad_long" alignedPs
    (.reject "the code covers 8 bytes, the padding 8 and the constants 16, but the section has 36")
    (edit := replace "&15, 1, 0\n" "&15, 1, 0\n\t.byte\t0,0,0,0\n")
  -- Padding where the literal needs none: the constants are not where the literal puts them.
  caseSource c "aligned_pad_unneeded"
    "\tmovss\t.Lc(%rip), %xmm0\n\tret\n\t.skip\t7, 0\n.Lc:\n\t.byte\t1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16\n"
    unalignedSs (.reject "the code covers 9 bytes, the padding 0 and the constants 16")
  caseEmitRejects c "aligned_offset"
    (⸨prog| f: movaps LC(%rip), %xmm0; ret⸩ ++
      ([.byteArray ⟨#[0, 0, 0, 0]⟩, .label "LC", .byteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
        12, 13, 14, 15, 16]⟩] : Program))
    "is at offset 4 of the constants, which is not a multiple of 16"
  caseEmitRejects c "aligned_indexed"
    (⸨prog| f: leaq LC(%rip), %rax; movaps (%rax), %xmm0; ret⸩ ++ const16)
    "its source must be a constant `L(%rip)`"
  caseEmitRejects c "float_andps_mem" (⸨prog| f: andps LC(%rip), %xmm0; ret⸩ ++ nanConst)
    "`andps` from memory is not admitted yet"
  caseEmitRejects c "float_xorpd_mem_dst"
    [.label "f", .instr (.avx .W64 .W128 (.xorpd (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
      (.avx (.xmm .mm0)))), retI] "stores are not allowed"
  caseEmitRejects c "float_pand" (⸨prog| f: pand %xmm1, %xmm0; ret⸩)
    "`pand` is outside the profile"
  caseEmitRejects c "float_word" ([.label "f", retI, .word 4 (.int64 0)]) "`word` directives"
  -- Indexed loads and `lea` of a data label.
  caseEmit c "idx_forms" indexedForms .accept
  caseEmit c "idx_int_table" intTable .accept
  caseEmit c "idx_lea_empty_data" (⸨prog| f: leaq T(%rip), %rax; ret; T:⸩) .accept
  caseEmit c "idx_disp" (movssIdx 4 .rcx .W32) (.reject "instruction 1 decodes as")
    (lit := movssIdx 8 .rcx .W32)
  caseEmit c "idx_scale" (movssIdx 4 .rcx .W32) (.reject "instruction 1 decodes as")
    (lit := movssIdx 4 .rcx .W64)
  caseEmit c "idx_index" (movssIdx 4 .rcx .W32) (.reject "instruction 1 decodes as")
    (lit := movssIdx 4 .rdx .W32)
  caseEmit c "idx_lea_target" leaB (.reject "instruction 1 decodes as") (lit := leaA)
  caseSource c "idx_addr32_movss" "\t.byte\t0x67, 0xf3, 0x0f, 0x10, 0x04, 0x88\n\tret\n.LT:\n\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    movssIdx4 (.reject "instruction 1")
  caseSource c "idx_rexw_movss" "\t.byte\t0xf3, 0x48, 0x0f, 0x10, 0x04, 0x88\n\tret\n.LT:\n\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    movssIdx4 (.reject "the REX.W bit does not match")
  caseSource c "idx_fs_movss" "\t.byte\t0x64, 0xf3, 0x0f, 0x10, 0x04, 0x88\n\tret\n.LT:\n\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    movssIdx4 (.reject "instruction 1")
  caseSource c "idx_addr32_movl" "\t.byte\t0x67, 0x8b, 0x04, 0x88\n\tret\n.LT:\n\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    movlIdx (.reject "instruction 1")
  caseSource c "idx_rexw_movl" "\t.byte\t0x48, 0x8b, 0x04, 0x88\n\tret\n.LT:\n\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    movlIdx (.reject "instruction 1")
  caseSource c "idx_ds_movl" "\t.byte\t0x3e, 0x8b, 0x04, 0x88\n\tret\n.LT:\n\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    movlIdx (.reject "instruction 1")
  caseEmitRejects c "idx_store" (⸨prog| f: movl %eax, (%r10); ret⸩ ++ table)
    "memory destinations are not allowed"
  caseEmitRejects c "idx_absolute" (⸨prog| f: movss (,%rcx,8), %xmm0; ret⸩ ++ table)
    "needs a base register"
  caseEmitRejects c "idx_label_disp" (⸨prog| f: movss T(%rax), %xmm0; ret⸩ ++ table)
    "must be an integer"
  caseEmitRejects c "idx_rip_index"
    ([.label "f", .instr (.avx .W64 .W128 (.movScalar .W32 (.avx (.xmm .mm0))
      (.mem ⟨some .rip, some ⟨.rcx, .W32⟩, .sub (.label "T") .after_current_instruction⟩))),
      retI] ++ table)
    "`%rip`-relative operand must be"
  caseEmitRejects c "idx_lea_code" (⸨prog| f: leaq f(%rip), %rax; ret⸩ ++ table)
    "`%rip`-relative addresses are not allowed"
  caseEmitRejects c "idx_lea_32" (⸨prog| f: leal T(%rip), %eax; ret⸩ ++ table) "must be 64-bit"
  caseEmitRejects c "idx_rsp_dest" (⸨prog| f: movq (%rax), %rsp; ret⸩ ++ table)
    "`rsp` may not be written"
  -- Integer rows with a memory source.
  caseEmit c "alu_mem_forms" aluMemForms .accept (stack := 8) (args := 2)
  caseSource c "alu_mem_forms_text" ((← IO.FS.readFile "tests/AsmExternTests/AluMemForms.s") ++
    "\t.byte\t0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n") aluMemForms .accept (stack := 8) (args := 2)
  caseEmit c "alu_mem_rip_target" addB (.reject "instruction 1 decodes as `addl") (lit := addA)
  caseEmit c "alu_mem_disp_edit" aluMemForms (.reject "decodes as") (stack := 8) (args := 2)
    (edit := replace "addq\t8(%rsp), %rax" "addq\t16(%rsp), %rax")
  caseEmit c "alu_mem_dir_edit" aluMemForms (.reject "decodes as") (stack := 8) (args := 2)
    (edit := replace "cmpq\t(%rdi), %rax" "cmpq\t%rax, (%rdi)")
  caseEmit c "alu_mem_width_edit" aluMemForms (.reject "decodes as") (stack := 8) (args := 2)
    (edit := replace "cmpb\t$2, 28(%rdi)" "cmpw\t$2, 28(%rdi)")
  caseEmit c "alu_mem_op_edit" aluMemForms (.reject "decodes as") (stack := 8) (args := 2)
    (edit := replace "subw\t2(%rdi), %cx" "addw\t2(%rdi), %cx")
  caseSource c "alu_mem_lock" "\t.byte\t0xf0, 0x48, 0x03, 0x07\n\tret\n"
    ⸨prog| f: addq (%rdi), %rax; ret⸩ (.reject "the disassembly covers 4 bytes, but the section has 5")
  caseSource c "alu_mem_fs" "\t.byte\t0x64, 0x48, 0x03, 0x07\n\tret\n"
    ⸨prog| f: addq (%rdi), %rax; ret⸩ (.reject "instruction 1")
  caseSource c "alu_mem_addr32" "\t.byte\t0x67, 0x48, 0x03, 0x07\n\tret\n"
    ⸨prog| f: addq (%rdi), %rax; ret⸩ (.reject "instruction 1")
  caseEmitRejects c "alu_mem_test_src" (⸨prog| f: testq (%rdi), %rax; ret⸩)
    "`test` with a memory operand takes it as its destination"
  caseEmitRejects c "alu_mem_adc_rmw" (⸨prog| f: adcq %rax, (%rdi); ret⸩)
    "memory destinations are not allowed"
  caseEmitRejects c "alu_mem_rmw" (⸨prog| f: xorq %rax, -8(%rsp); ret⸩)
    "memory destinations are not allowed" (stack := 8)
  caseEmitRejects c "alu_mem_rsp_dest" (⸨prog| f: addq 8(%rsp), %rsp; ret⸩)
    "`add` of `rsp` takes an integer immediate" (args := 1)
  caseEmitRejects c "alu_mem_past_args" (⸨prog| f: cmpq 16(%rsp), %rax; ret⸩)
    "the 8-byte stack load at 16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 16, outside"
    (args := 1)
  caseEmitRejects c "alu_mem_span" (⸨prog| f: addq B(%rip), %rax; ret⸩ ++ twoConsts)
    "the 8-byte load at label `B` does not lie inside the constants"
  -- `Emit.admitInstr` agrees with `Profile.instr` (the subset check) on these instructions.
  let progs : List Program := [fminLike, floatForms, packedForms, alignedDqa, alignedEqb, loadA,
    ⸨prog| f: movdqa (%rdi), %xmm0; pcmpeqb (%rdi), %xmm0; pcmpeqb C16(%rip), %xmm0;
      movdqu %xmm0, (%rdi); movdqu %xmm0, %xmm16; pmovmskb %xmm0, %rdx; pmovmskb %xmm0, %esp;
      movdqu -16(%rsp), %xmm0; movdqu 8(%rsp), %xmm0; movdqu (%rsp,%rax), %xmm0; ret⸩ ++
      ([.label "C16", .byteArray ⟨#[0, 1, 2, 3, 4, 5, 6, 7]⟩] : Program),
    ⸨prog| f: movss %xmm0, LC(%rip); movd %xmm0, (%rdi); movss (%rdi), %xmm0; movss f(%rip), %xmm0;
      addps %xmm1, %xmm0; movaps LC(%rip), %xmm0; jmp LC; movd %xmm0, %esp; cvttss2si %xmm0, %rsp;
      cvtsi2ssl LC(%rip), %xmm0; andps LC(%rip), %xmm0; xorpd (%rdi), %xmm1; pxor %xmm1, %xmm0;
      ret⸩ ++ nanConst,
    [.label "f", .instr (.avx .W64 .W128 (.xorpd (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
      (.avx (.xmm .mm0)))), retI], allForms, branches, indexedForms, intTable,
    ⸨prog| f: movl %eax, (%r10); movss (%rsp), %xmm0; movss (,%rcx,8), %xmm0;
      movss T(%rax), %xmm0; leaq f(%rip), %rax; leal T(%rip), %eax; movw (%rax), %ax;
      movq (%rax), %rsp; movq 8(%rax,%rsp), %rax; addq (%rdi), %rax; leaq 4(%rax,%rcx,2), %rax;
      cvtsi2ssl (%rax), %xmm0; movss %xmm0, (%rax); ret⸩ ++ table,
    [.label "f", .instr (.avx .W64 .W128 (.movScalar .W32 (.avx (.xmm .mm0))
      (.mem ⟨some .rip, some ⟨.rcx, .W32⟩, .sub (.label "T") .after_current_instruction⟩))),
      retI] ++ table,
    ⸨prog| f: movq %rdi, -8(%rsp); movq -8(%rsp), %rax; movb %dil, -1(%rsp); movw -2(%rsp), %ax;
      movl %edx, -12(%rsp); movq %rcx, -16(%rsp); movq %rcx, -17(%rsp); movq %rcx, (%rsp);
      movq (%rsp), %rax; movq 8(%rsp), %rax; movl 12(%rsp), %eax; movq 16(%rsp), %rax;
      movq 24(%rsp), %rax; movq %rax, 8(%rsp); movss %xmm0, -4(%rsp); movsd %xmm0, -8(%rsp);
      movsd %xmm0, -20(%rsp); movss -4(%rsp), %xmm1; movsd 8(%rsp), %xmm1; movsd 16(%rsp), %xmm1;
      addsd -8(%rsp), %xmm0; addss 8(%rsp), %xmm0; cvtsi2sdq -8(%rsp), %xmm0;
      movq -8(%rsp,%rax), %rcx; movq -128(%rsp), %rax; movq -129(%rsp), %rax;
      movq 128(%rsp), %rax; movq %rdi, -128(%rsp); ret⸩, aluMemForms,
    ⸨prog| f: testq (%rdi), %rax; adcq (%rdi), %rax; sbbl 8(%rsp), %eax; addq %rax, (%rdi);
      xorq %rax, -8(%rsp); addq 8(%rsp), %rsp; cmpq 16(%rsp), %rax; addq T(%rip), %rax;
      addq f(%rip), %rax; imulq $3, -8(%rsp), %rax; cmpq $-129, (%rdi); testb $256, (%rdi);
      imulq -24(%rsp), %rax; orq 8(%rsp,%rax), %rax; ret⸩ ++ table,
    ⸨prog| f: pushq %rbx; pushq %r15; pushq %rsp; pushq $1; pushq (%rdi); pushw %bx; popq %rbx;
      popq %rsp; popw %bx; popq (%rdi); subq $8, %rsp; subq $-8, %rsp; addq $8, %rsp;
      addq $-8, %rsp; subq $0, %rsp; subq $256, %rsp; subq %rax, %rsp; subl $8, %esp;
      addq $2147483647, %rsp; leaq -8(%rsp), %rsp; movq %rdi, %rsp; movb $-1, -1(%rsp);
      movw $65535, -2(%rsp); movl $-1, -4(%rsp); movq $-1, -8(%rsp); movq $1, 8(%rsp);
      movq $1, -136(%rsp); movq $1, (%rdi); movq -8(%rsp), %rax; movq (%rsp), %rax; ret⸩]
  -- Frames at, below and above the entry `rsp`, before and after it has moved up.
  let frames : List Profile.Frame := [{}, ⟨0, true⟩, ⟨8, false⟩, ⟨8, true⟩, ⟨136, false⟩,
    ⟨256, true⟩]
  let mut n := 0
  let mut bad := []
  for p in progs do
    let t := Profile.tail p
    for d in p do
      if let .instr i := d then
        for (stack, args) in [(0, 0), (8, 1), (16, 2), (128, 16), (256, 1)] do
          for f in frames do
            n := n + 1
            unless (Emit.admitInstr t [] stack args f i).isOk ==
                Profile.instr t [] stack args false f i do
              bad := bad ++ [s!"{reprStr i} (stack {stack}, args {args}, frame {reprStr f})"]
  report c s!"admitInstr agrees with Profile.instr ({n} instruction, budget and frame triples)"
    bad.isEmpty s!"{bad}"
  for (name, p) in [("fmin", fminLike), ("forms", floatForms), ("packed", packedForms),
      ("aligned_movdqa", alignedDqa), ("aligned_pcmpeqb", alignedEqb), ("all_forms", allForms),
      ("branches", branches), ("indexed", indexedForms), ("int_table", intTable)] do
    report c s!"Profile admits {name}" (Profile.admits p (entryOf p) []) "rejected"
  report c "Profile admits alu_mem_forms" (Profile.admits aluMemForms ".Lf" [] 8 2) "rejected"
  -- The record round-trips SSE rows and data.
  for (name, p) in [("fmin", fminLike), ("forms", floatForms), ("packed", packedForms),
      ("aligned_pcmpeqb", alignedEqb), ("indexed", indexedForms)] do
    let e : Expected := { symbol := "asm_extern_x", entry := entryOf p, program := p }
    let r := do
      let j ← e.toJson
      let e' ← Json.Expected.fromJson (← Lean.Json.parse j.compress)
      pure (decide (e'.program = e.program))
    report c s!"json round trip {name}" (r.toOption == some true) (match r with | .error m => m | _ => "differs")
  -- The listing grammar: lane comments and RIP targets, only for listings with SSE rows or constants.
  let hdr := "x.o:\tfile format elf64-x86-64\n\nDisassembly of section .text.S:\n\n0000000000000000 <S>:\n"
  let lane := "       0: f3 0f 10 05 01 00 00 00      \tmovss\t1(%rip), %xmm0        # xmm0 = mem[0],zero,zero,zero\n                                                                        # 0x9 <S+0x9>\n       8: c3                           \tretq\n       9: 00 00                        \taddb\t%al, (%rax)\n"
  let ok (name out : String) (limit : Option Nat) (expect : Bool) :=
    report c s!"listing {name}" ((parseListing "S" "x.o" out limit).isOk == expect)
      (match parseListing "S" "x.o" out limit with | .ok _ => "accepted" | .error m => m)
  ok "float lane" (hdr ++ lane) (some 2) true
  ok "float lane, integer listing" (hdr ++ lane) none false
  ok "float bad comment" (hdr ++ "       0: f3 0f 58 c1   \taddss\t%xmm1, %xmm0 # hello\n") (some 1) false
  ok "float orphan continuation" (hdr ++ "        # 0x9 <S+0x9>\n") (some 1) false
  let targets := (parseListing "S" "x.o" (hdr ++ lane) (some 2)).toOption.map (·.toList.map (·.target))
  report c "listing float target" (targets == some [some 9, none]) s!"{targets}"

def listingCases (c : Ctx) : IO Unit := do
  let hdr := "x.o:\tfile format elf64-x86-64\n\nDisassembly of section .text.S:\n\n0000000000000000 <S>:\n"
  let ok (name out : String) (expect : Bool) :=
    report c s!"listing {name}" ((parseListing "S" "x.o" out).isOk == expect)
      (match parseListing "S" "x.o" out with | .ok _ => "accepted" | .error m => m)
  ok "good" (hdr ++ "       0: c3                           \tretq\n") true
  ok "header twice" (hdr ++ "x.o:\tfile format elf64-x86-64\n       0: c3   \tretq\n") false
  ok "header late" ("Disassembly of section .text.S:\nx.o:\tfile format elf64-x86-64\n0000000000000000 <S>:\n       0: c3   \tretq\n") false
  ok "other file" ("y.o:\tfile format elf64-x86-64\nDisassembly of section .text.S:\n0000000000000000 <S>:\n       0: c3   \tretq\n") false
  ok "empty imm comment" (hdr ++ "       0: b8 01 00 00 00   \tmovl\t$1, %eax # imm = 0x\n") false
  ok "imm comment" (hdr ++ "       0: b8 01 00 00 00   \tmovl\t$1, %eax # imm = 0x1\n") true
  ok "relocation row" (hdr ++ "       0: e8 00 00 00 00   \tcallq\t0x5 <S+0x5>\n\t\t0000000000000001:  R_X86_64_PLT32\tf-0x4\n") false
  let tgt (name text : String) (expect : Option Nat) :=
    report c s!"target {name}" (parseTarget? "S" text == expect) s!"got {parseTarget? "S" text}"
  tgt "start" "0x0 <S>" (some 0)
  tgt "offset" "0x20 <S+0x20>" (some 32)
  tgt "other symbol" "0x20 <S_other+0x20>" none
  tgt "wrong offset" "0x20 <S+0x99>" none
  tgt "start with offset" "0x0 <S+0x0>" none
  tgt "leading zero" "0x020 <S+0x20>" none

/-- `Emit.admitInstr` agrees with `Profile.instr` (the subset check) on every instruction of the
integer test programs, admitted or not. -/
def admissionCases (c : Ctx) : IO Unit := do
  let progs : List Program := [allForms, branches, xchgId.prog, alignId.prog, shlCl32, memLoad,
    rspWrite, ⸨prog| f: addb $300, %al; shlq $64, %rax; movb %ah, %al; popcntq %rdi, %rax;
      shll $0, %eax; leaw 1(%rax), %ax; imulw %cx; pushq %rax; bsfq (%rax), %rcx;
      bsrl %eax, %esp; ret⸩] ++
    boundaryPrograms.map (·.2)
  let mut n := 0
  let mut bad := []
  for p in progs do
    let t := Profile.tail p
    for d in p do
      if let .instr i := d then
        n := n + 1
        unless (Emit.admitInstr t [] 0 0 {} i).isOk == Profile.instr t [] 0 0 false {} i do
          bad := bad ++ [reprStr i]
  report c s!"admitInstr agrees with Profile.instr ({n} instructions)" bad.isEmpty s!"{bad}"
  for (name, p) in [("all_forms", allForms), ("branches", branches)] ++ boundaryPrograms do
    report c s!"admits {name}" (Profile.admits p (entryOf p) []) "Profile.admits rejects it"

/-- The capability rows: the record's capability set, the assembler's `-march`, the encodings
the object check accepts, and the gate in front of them. Every routine with a capability row is a
gated in-place routine (`gated`). -/
def capCases (c : Ctx) : IO Unit := do
  let both : Profile.Caps := [.bmi2, .adx]
  let ip : Option (String × Reg64) := some (fbSym, .rdi)
  -- Accepted: every form, with exactly the capabilities the program needs.
  caseEmit c "cap_forms" capForms .accept (stack := 8) (args := 1) (caps := both) (inPlace := ip)
  caseEmit c "cap_mulx" mulxProg .accept (caps := [.bmi2]) (inPlace := ip)
  caseEmit c "cap_adcx" adcxProg .accept (caps := [.adx]) (inPlace := ip)
  caseEmit c "cap_adox" adoxProg .accept (caps := [.adx]) (inPlace := ip)
  -- Not in place: the emitter and the object check both refuse a capability row outside a gated
  -- in-place routine (mutant: `Profile.admits` without `capsSited`, or the object check without
  -- its `inPlace` condition).
  caseEmitRejects c "cap_bare_emit" mulxBare
    "a capability is admitted only in an in-place routine" (caps := [.bmi2])
  caseSource c "cap_bare_object" "\tmulxq\t%rdi, %rax, %rcx\n\tret\n" mulxBare
    (.reject "but is not an in-place routine") (caps := [.bmi2])
  -- The record's set must be exactly the program's: a capability row without its capability, and
  -- a capability the program does not use, are both rejected.
  caseEmit c "cap_record_empty" mulxProg
    (.reject "the record's capability set [] is not [bmi2]") (caps := [.bmi2]) (recorded := [])
    (inPlace := ip)
  caseEmit c "cap_record_other" mulxProg
    (.reject "the record's capability set [adx] is not [bmi2]") (caps := [.bmi2])
    (recorded := [.adx]) (inPlace := ip)
  caseEmit c "cap_record_extra" mulxProg
    (.reject "the record's capability set [bmi2, adx] is not [bmi2]") (caps := [.bmi2])
    (recorded := both) (inPlace := ip)
  caseEmit c "cap_record_v1" double
    (.reject "the record's capability set [bmi2] is not []") (recorded := [.bmi2])
  -- `as` checks the set too: `-march=generic64` refuses the rows.
  caseEmit c "cap_as_generic64" mulxProg (.reject "`mulx' is not supported on `generic64'")
    (caps := [.bmi2]) (flags := some (asFlagsFor [])) (inPlace := ip)
  caseEmit c "cap_as_adx_only" mulxProg
    (.reject "`mulx' is not supported on `generic64.adx'") (caps := [.bmi2])
    (flags := some (asFlagsFor [.adx])) (inPlace := ip)
  caseEmit c "cap_as_bmi2_only" adcxProg
    (.reject "`adcx' is not supported on `generic64.bmi2'") (caps := [.adx])
    (flags := some (asFlagsFor [.bmi2])) (inPlace := ip)
  -- Outside the profile even with the capability: the 32-bit forms and `mulx` with the same
  -- register for both halves.
  caseEmitRejects c "cap_mulx32" (gated [.bmi2] ⸨prog| mulxl %edi, %eax, %ecx⸩)
    "`mulx` is admitted at 64 bits only" (caps := [.bmi2]) (inPlace := ip)
  caseEmitRejects c "cap_adcx32" (gated [.adx] ⸨prog| adcxl %edi, %eax⸩)
    "`adcx` is admitted at 64 bits only" (caps := [.adx]) (inPlace := ip)
  caseEmitRejects c "cap_adox32" (gated [.adx] ⸨prog| adoxl %edi, %eax⸩)
    "`adox` is admitted at 64 bits only" (caps := [.adx]) (inPlace := ip)
  caseEmitRejects c "cap_mulx_same" (gated [.bmi2] ⸨prog| mulxq %rdi, %rax, %rax⸩)
    "`mulx` with the same register for both halves is not admitted" (caps := [.bmi2])
    (inPlace := ip)
  -- Objects that differ from the literal. The 32-bit forms and `hi = lo` decode, and differ.
  caseEmit c "cap_mulx_hi_lo" mulxProg (.reject "decodes as `mulxq %rdi, %rax, %rax`")
    (caps := [.bmi2]) (edit := replace "mulxq\t%rdi, %rax, %rcx" "mulxq\t%rdi, %rax, %rax")
    (inPlace := ip)
  caseEmit c "cap_mulx_swapped" mulxProg (.reject "decodes as `mulxq %rdi, %rcx, %rax`")
    (caps := [.bmi2]) (edit := replace "mulxq\t%rdi, %rax, %rcx" "mulxq\t%rdi, %rcx, %rax")
    (inPlace := ip)
  -- The row written out: the bytes `as` emits are accepted.
  caseGated c "cap_mulx_bytes" [.bmi2] "\t.byte\t0xc4, 0xe2, 0xfb, 0xf6, 0xcf\n" mulxProg .accept
  -- VEX.W = 0: the 32-bit `mulxl`.
  caseGated c "cap_mulx_vex_w0" [.bmi2] "\t.byte\t0xc4, 0xe2, 0x7b, 0xf6, 0xcf\n" mulxProg
    (.reject "decodes as `mulxl %edi, %eax, %ecx`")
  -- VEX.L = 1 (`#UD`), another map and another `pp`: LLVM decodes none of them (`<unknown>`), so
  -- its listing does not cover the section.
  let more := "the disassembly covers"
  caseGated c "cap_mulx_vex_l1" [.bmi2] "\t.byte\t0xc4, 0xe2, 0xff, 0xf6, 0xcf\n" mulxProg
    (.reject more)
  caseGated c "cap_mulx_map" [.bmi2] "\t.byte\t0xc4, 0xe3, 0xfb, 0xf6, 0xcf\n" mulxProg
    (.reject more)
  caseGated c "cap_mulx_pp" [.bmi2] "\t.byte\t0xc4, 0xe2, 0xfa, 0xf6, 0xcf\n" mulxProg
    (.reject more)
  -- A prefix before the VEX prefix (`#UD`), which LLVM decodes as `mulxq` all the same.
  caseGated c "cap_mulx_66_vex" [.bmi2] "\t.byte\t0x66, 0xc4, 0xe2, 0xfb, 0xf6, 0xcf\n"
    mulxProg (.reject "`mulx` must start with the three-byte VEX prefix `c4`")
  -- No REX.W: the 32-bit `adcxl` and `adoxl`.
  caseGated c "cap_adcx_no_rexw" [.adx] "\t.byte\t0x66, 0x0f, 0x38, 0xf6, 0xc7\n" adcxProg
    (.reject "decodes as `adcxl %edi, %eax`")
  caseGated c "cap_adox_no_rexw" [.adx] "\t.byte\t0xf3, 0x0f, 0x38, 0xf6, 0xc7\n" adoxProg
    (.reject "decodes as `adoxl %edi, %eax`")
  -- Extra legacy prefixes, which LLVM decodes as `adcxq` and `adoxq`.
  caseGated c "cap_adcx_66_66" [.adx] "\t.byte\t0x66, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc7\n"
    adcxProg (.reject "unexpected legacy prefixes [66, 66] for `adcx`")
  caseGated c "cap_adcx_cs" [.adx] "\t.byte\t0x2e, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc7\n"
    adcxProg (.reject "unexpected legacy prefixes [2e, 66] for `adcx`")
  caseGated c "cap_adox_66_f3" [.adx] "\t.byte\t0x66, 0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc7\n"
    adoxProg (.reject "unexpected legacy prefixes [66, f3] for `adox`")
  -- `lock`, which LLVM prints as an instruction of its own, so that its listing does not cover
  -- the section.
  caseGated c "cap_adcx_lock" [.adx] "\t.byte\t0xf0, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc7\n"
    adcxProg (.reject more)
  -- The encoding check on its own, for bytes LLVM would not decode as these rows: each field of
  -- the VEX prefix, and the REX prefix of `adcx`.
  let r64 (r : Reg64) : NReg := ⟨r, .W64⟩
  let mx : NInstr := .mulx (r64 .rcx) (r64 .rax) (.gpr (r64 .rdi))
  let ax : NInstr := .adx false (r64 .rax) (.gpr (r64 .rdi))
  for (n, i, bs, msg) in [
      ("ok", mx, [0xc4, 0xe2, 0xfb, 0xf6, 0xcf], ""),
      ("L1", mx, [0xc4, 0xe2, 0xff, 0xf6, 0xcf], "`mulx` must have VEX.L = 0"),
      ("W0", mx, [0xc4, 0xe2, 0x7b, 0xf6, 0xcf], "the VEX.W bit of `mulx`"),
      ("map", mx, [0xc4, 0xe3, 0xfb, 0xf6, 0xcf], "the VEX opcode map `0f 38`"),
      ("pp", mx, [0xc4, 0xe2, 0xfa, 0xf6, 0xcf], "`pp = f2`"),
      ("opcode", mx, [0xc4, 0xe2, 0xfb, 0xf7, 0xcf], "the opcode `f6`"),
      ("c5", mx, [0xc5, 0xfb, 0xf6, 0xcf], "must start with the three-byte VEX prefix `c4`"),
      ("rex", mx, [0x48, 0xc4, 0xe2, 0xfb, 0xf6, 0xcf],
        "must start with the three-byte VEX prefix `c4`"),
      ("adcx ok", ax, [0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc7], ""),
      ("adcx no rex", ax, [0x66, 0x0f, 0x38, 0xf6, 0xc7], "a 64-bit operation without REX.W"),
      ("adcx rex w0", ax, [0x66, 0x40, 0x0f, 0x38, 0xf6, 0xc7], "the REX.W bit"),
      ("adcx two rex", ax, [0x66, 0x40, 0x48, 0x0f, 0x38, 0xf6, 0xc7], "the opcode `0f 38 f6`"),
      ("adcx rex first", ax, [0x48, 0x66, 0x0f, 0x38, 0xf6, 0xc7], "unexpected legacy prefixes"),
      ("adox prefix", .adx true (r64 .rax) (.gpr (r64 .rdi)), [0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc7],
        "it needs exactly [f3]")] do
    let r := checkEncoding i (bs.map (·.toUInt8))
    let ok := match r with
      | .ok _ => msg.isEmpty
      | .error m => !msg.isEmpty && (m.splitOn msg).length > 1
    report c s!"cap encoding {n}" ok (match r with | .ok _ => "accepted" | .error m => m)
  -- `adcx` and `adox` swapped: the mandatory prefix decides which.
  caseGated c "cap_adcx_as_adox" [.adx] "\t.byte\t0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc7\n"
    adcxProg (.reject "decodes as `adoxq %rdi, %rax`")

/-- The gate in the object: `cmpb $0, flag(%rip)` is exactly the bytes `80 3d d32 00`, with one
`R_X86_64_PC32` against the flag at `d32` and addend -5, as GNU `as` emits it; the flag is an
undefined hidden symbol. Each rejection names the mutant it kills. -/
def gateCases (c : Ctx) : IO Unit := do
  let row := "\tmulxq\t%rdi, %rax, %rcx\n"
  let g := Profile.gateFlag [.bmi2]
  let sym (n : String) := s!"asm_extern_{n}"
  -- `gatedBody` with the gate `cmpb $0, g(%rip)` replaced by `gate`.
  let withGate (gate : String) : String :=
    (gatedBody [.bmi2] row).replace s!"\tcmpb\t$0, {g}(%rip)\n" gate
  let raw (pre : String) (reloc : String) : String :=
    s!"\t.byte\t{pre}0x80, 0x3d\n\t.reloc\t., {reloc}\n\t.long\t0\n\t.byte\t0\n"
  let case (n body : String) (v : Verdict) : IO Unit := do
    let r ← checkSource c (sym n) (wrap (sym n) body) mulxProg "f" (caps := [.bmi2])
      (inPlace := some (fbSym, .rdi))
    let (ok, d) := verdictOk v r
    report c n ok d
  case "gate_as" (gatedBody [.bmi2] row) .accept
  -- The same bytes and relocation written out, as the cases below build them.
  case "gate_raw" (withGate (raw "" s!"R_X86_64_PC32, {g}-5")) .accept
  -- A REX prefix: LLVM decodes the same `cmpb`, with its displacement one byte later (mutant: the
  -- gate's bytes are not pinned).
  case "gate_rex" (withGate (raw "0x40, " s!"R_X86_64_PC32, {g}-5"))
    (.reject "the gate, is not exactly the bytes `80 3d 00 00 00 00 00`")
  -- The addend -4, which reads the flag one byte off (mutant: the addend is not checked).
  case "gate_addend" (withGate (raw "" s!"R_X86_64_PC32, {g}-4"))
    (.reject "does not have the addend -5")
  -- `R_X86_64_PLT32` against the flag (mutant: the type is not checked).
  case "gate_plt32" (withGate (raw "" s!"R_X86_64_PLT32, {g}-5"))
    (.reject "not R_X86_64_PC32")
  -- The relocation one byte late, at the immediate's position (mutant: its offset is not checked).
  case "gate_offset" (withGate
      s!"\t.byte\t0x80, 0x3d, 0\n\t.reloc\t., R_X86_64_PC32, {g}-5\n\t.long\t0\n")
    (.reject "does not follow the instruction it relocates")
  -- The flag of another capability set (mutant: the flag's name is not checked).
  let other := Profile.gateFlag [.adx]
  case "gate_wrong_flag" ((withGate (raw "" s!"R_X86_64_PC32, {other}-5")).replace
      s!"\t.hidden\t{g}\n" s!"\t.hidden\t{other}\n")
    (.reject s!"the object's second symbol is not `{g}`")
  -- No relocation at the gate: the routine would read a zero displacement, at its own code
  -- (mutant: the gate's relocation is optional).
  case "gate_no_reloc" (withGate "\t.byte\t0x80, 0x3d, 0, 0, 0, 0, 0\n")
    (.reject "is not two relocation entries")
  -- The flag not hidden, so that the link may resolve it outside the image (mutant: the
  -- visibility is not checked).
  case "gate_visible" ((gatedBody [.bmi2] row).replace s!"\t.hidden\t{g}\n" "")
    (.reject "is not STV_HIDDEN")
  -- The flag defined in the routine's object, in a section of its own or in the routine's code
  -- (mutant: the flag may be defined anywhere).
  case "gate_defined" (gatedBody [.bmi2] row ++
      s!"\t.pushsection\t.bss.flag,\"aw\",@nobits\n{g}:\n\t.zero\t1\n\t.popsection\n")
    (.reject "unexpected section `.bss.flag`")
  case "gate_defined_text" (s!"\t.globl\t{g}\n" ++ gatedBody [.bmi2] row ++ s!"{g}:\n")
    (.reject s!"`{g}` is defined in the object")
  -- The aggregate (`checkAggregate`) of two gated routines that share the flag `g`, with their
  -- own fallback symbols: accepted with the members their checks give, and rejected with a
  -- member whose gate is recorded at another offset or not at all.
  let fb2 := "asm_extern__fallback_g"
  let lit2 := mulxProg.map (Profile.retarget fbSym fb2)
  let r1 ← checkSource c (sym "agg_a") (wrap (sym "agg_a") (gatedBody [.bmi2] row)) mulxProg "f"
    (caps := [.bmi2]) (inPlace := some (fbSym, .rdi))
  let r2 ← checkSource c (sym "agg_b") (wrap (sym "agg_b") (gatedBody [.bmi2] row fb2)) lit2 "f"
    (caps := [.bmi2]) (inPlace := some (fb2, .rdi))
  match r1, r2 with
  | .ok s1, .ok s2 =>
    let agg := c.dir / "gate_agg.o"
    let ld ← runTool "ld" #["-r", "-o", agg.toString, (c.dir / s!"{sym "agg_a"}.o").toString,
      (c.dir / s!"{sym "agg_b"}.o").toString]
    let raw ← IO.FS.readBinFile agg
    let m (n : String) (s : Summary) : Checked :=
      { symbol := sym n, bytes := s.bytes, fallback := s.fallback, gate := s.gate }
    let aggCase (n : String) (ms : Array Checked) (msg : String) : IO Unit := do
      let r ← checkAggregateBytes ms raw
      report c n (ld.isOk && match r with
        | .ok () => msg.isEmpty
        | .error e => !msg.isEmpty && (e.splitOn msg).length > 1)
        (match ld, r with
          | .error e, _ => e
          | _, .ok () => "accepted"
          | _, .error e => e)
    aggCase "gate_aggregate" #[m "agg_a" s1, m "agg_b" s2] ""
    aggCase "gate_aggregate_offset" #[m "agg_a" s1,
      { m "agg_b" s2 with gate := s2.gate.map fun (g, o) => (g, o + 1) }]
      "is not R_X86_64_PC32 against"
    aggCase "gate_aggregate_ungated" #[m "agg_a" s1, { m "agg_b" s2 with gate := none }]
      "is not one relocation entry"
  | _, _ => report c "gate_aggregate" false s!"a member was rejected"

/-- The expected-object record round-trips through JSON. -/
def jsonCases (c : Ctx) : IO Unit := do
  for (n, p) in [("all_forms", allForms), ("branches", branches), ("xchg", xchgId.prog),
      ("align", alignId.prog), ("mem", memLoad), ("caps", capForms)] ++ boundaryPrograms do
    let e : Expected := { symbol := "asm_extern_x", entry := entryOf p, program := p,
                          caps := Profile.capsOf p }
    let r := do
      let j ← e.toJson
      let e' ← Json.Expected.fromJson (← Lean.Json.parse j.compress)
      pure (e'.symbol == e.symbol && e'.entry == e.entry && decide (e'.program = e.program) &&
        e'.caps == e.caps)
    report c s!"json round trip {n}" (r.toOption == some true) (match r with | .error m => m | _ => "differs")
  -- A capability set must list known capabilities, once each, in the order of `Cap.all`.
  for (caps, msg) in [("[\"adx\", \"bmi2\"]", "are not distinct names in the order"),
      ("[\"bmi2\", \"bmi2\"]", "are not distinct names in the order"),
      ("[\"avx2\"]", "unknown capability `avx2`"), ("\"bmi2\"", "must be an array")] do
    let j := s!"\{\"schema\": \"asm_extern.expected-object\", \"version\": 1, \"symbol\": \"s\", \
      \"entry\": \"f\", \"capabilities\": {caps}, \"program\": []}"
    let r := Lean.Json.parse j >>= Json.Expected.fromJson
    report c s!"json capabilities {caps}"
      (match r with | .error m => (m.splitOn msg).length > 1 | .ok _ => false)
      (match r with | .error m => m | .ok _ => "accepted")

public def run : IO Nat := do
  let dir ← IO.FS.createTempDir
  let c : Ctx := { dir, failures := ← IO.mkRef 0, count := ← IO.mkRef 0 }
  for tool in ["as", "llvm-objdump", "llvm-readobj"] do
    match ← runTool tool #["--version"] with
    | .ok v => IO.println s!"objcheck tests: {tool}: {(v.splitOn "\n").find? (fun l => l.contains "LLVM version" || l.startsWith "GNU assembler") |>.getD v |>.trimAscii}"
    | .error m => report c s!"{tool} --version" false m
  runCases c
  listingCases c
  floatCases c
  admissionCases c
  capCases c
  gateCases c
  jsonCases c
  IO.FS.removeDirAll dir
  IO.println s!"objcheck tests: {← c.count.get} cases"
  c.failures.get

end AsmExternTests.ObjCheck
