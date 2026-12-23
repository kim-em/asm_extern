/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Subset
public import AsmExtern.Spec

/-!
# The profile (ISA baseline x86-64-v1, and the BMI2 and ADX rows)

`Profile.admits p entry caps stack args` is the subset check. It is a Boolean function, and the
attribute has the kernel evaluate it on the frozen literal
(`foo._asm_subset : Profile.admits lit entry [] d k = true := Eq.refl true`), so its code is not
trusted, only its meaning.

An admitted program is `code ++ tail`:
- `code` starts with the entry label, ends with `ret`, and contains only labels, integer
  instructions (`Profile.intInstr`), the SSE/SSE2 rows of `sseOp`, and the rows of `capOp` that
  the capability set allows;
- `tail` contains only labels and `byteArray` directives: the routine's read-only constants,
  one contiguous block right after the code;
- a memory operand is a source of an SSE row, of a `mov` to a register, or of an integer row
  (`aluLoad`: `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`, `cmp`, `test`, `imul`) or of a
  capability row (`capOp`), and is either
  a constant `L(%rip)`, with `L` a label of the tail whose access span lies inside the data block
  (`constOk`), or an indexed address `disp(%base,%index,scale)` (`indexedOk`), whose value is
  not known here: that its span lies in the data is proved with the routine;
- the source of `movaps`, `movapd`, `movdqa` and `pcmpeqb` is an xmm register or a 16-byte
  constant `L(%rip)` at an offset that is a multiple of 16 (`alignedConstOk`), which is then
  16-byte aligned in every layout that the statement quantifies over (`ConstsAligned`);
- `lea L(%rip), %reg` with `L` a label of the tail (`dataLabel`) takes the address of the data;
- with a stack budget `stack` and `args` stack argument words, `rsp` may move: `pushq` and `popq`
  of a register, and `subq $c, %rsp` and `addq $c, %rsp` (`rspDelta`). Each instruction has a
  frame (`Frame`): `rsp` is `depth` bytes below the entry `rsp`, with `depth ≤ stack`. `rsp` moves
  down only until it first moves up (`adjust`), never above the entry `rsp`, and is back at the
  entry `rsp` at each `ret`. The frame of each label is an annotation (`labelFrames`, not trusted)
  that `codeOk` checks against every way into the label;
- a memory operand may also be `disp(%rsp)`, at the entry offset `disp - depth`: a load of `n`
  bytes inside the reservation `[-stack, 0)` or the stack arguments `[8, 8 + 8 * args)`, with
  `disp ≥ -128`, or `disp ≥ 0` once `rsp` has moved up (`stackRead`), as a source wherever a load
  is admitted; or a store of `n` bytes inside the reservation with `disp ≥ -128` (`stackWrite`),
  from a general-purpose register or an immediate (`mov`, any width) or an xmm register (`movss`,
  `movsd`);
- with `stores`, a `mov` of any width from a general-purpose register or an immediate may also
  store to an indexed address `disp(%base,%index,scale)` (`heapStore`). The profile cannot know
  where such a store lands: the routine declares a write span, and its theorem shows, at every
  step, that each store lies inside that span (`AsmExtern.Access.Checked`). Without `stores` (the
  default, and what `@[asm_extern]` checks) the only stores are the stack stores above;
- no other integer instruction refers to a tail label (so no jump goes past the last instruction);
- the program is closed, defines each label once, and its labels are assembler identifiers.

Every check takes the routine's capability set `caps` (`Caps`): the CPU features beyond
x86-64-v1 that its rows may need. With `caps = []`, the profile is the x86-64-v1 baseline. The
rows of `capOp` need a capability: `mulx` needs BMI2, and `adcx` and `adox` need ADX. `admits`
does not check that the CPU has the features in `caps`: an in-place routine is kept off CPUs
without them by its gate (`admitsInPlace`, below), and `@[asm_extern]` passes `[]` until the
build checks the gate's flag.

`Profile.admitsFallback p entry fb caps` admits a program whose one other exit is the direct jump
`jmp fb` to a symbol `fb` outside it: the same conditions, checked on the program with that jump
retargeted to the entry label.

`Profile.admitsInPlace p entry fb owned caps` admits a routine that updates the object at register
`owned` in place: `admitsFallback` with stores, and the guard (`guardOk`). Instruction 0 is
`cmpl $1, 0(%owned)`, instruction 1 is `jne l` with `l: jmp fb`, no jump goes to either, and no
other memory operand based on `owned` has a displacement below 8.

**The gate.** For a nonempty `caps`, instructions 2 and 3 of an in-place routine are
`cmpb $0, flag(%rip)` and `je l`, with `flag = gateFlag caps` and `l: jmp fb` (`gateOk`). The
flag is a byte outside the program that is nonzero only if the CPU has every feature of `caps`, so
a run that reaches instruction 4 runs on such a CPU. The gate read is the one admitted reference to
a label outside the program other than `fb` (`gateOp`, `namedLabels`), and no label of an admitted
program is a gate flag. `admits` takes a gate read only with `stores` and only as instruction 2,
after the form of the guard and before `je` (`gateSited`), so no routine other than an in-place one
reads a flag, and none reads one anywhere else. With a nonempty `caps`, `admits` requires that
gate (`capsSited`): capability rows stand only in gated in-place routines.
-/

open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile

/-- A CPU feature beyond the x86-64-v1 baseline that a row of the profile needs. -/
inductive Cap where
  /-- BMI2, `CPUID.(EAX=07H,ECX=0):EBX[bit 8]`: `mulx`. -/
  | bmi2
  /-- ADX, `CPUID.(EAX=07H,ECX=0):EBX[bit 19]`: `adcx` and `adox`. -/
  | adx
  deriving DecidableEq, Repr

/-- A routine's capability set: the CPU features beyond x86-64-v1 that its rows may need. `[]` is
the x86-64-v1 baseline. -/
abbrev Caps := List Cap

/-- Every capability, in the order in which records list them. -/
def Cap.all : List Cap := [.bmi2, .adx]

/-- The name of a capability in records and in the assembler's `-march` extensions. -/
def Cap.name : Cap → String
  | .bmi2 => "bmi2"
  | .adx => "adx"

def Cap.ofName? (s : String) : Option Cap := Cap.all.find? (·.name == s)

/-- The capability an instruction needs, if any: BMI2 for `mulx`, ADX for `adcx` and `adox`, at
any width (the profile admits them at 64 bits only). -/
def Instr.cap? : Instr → Option Cap
  | .regular _ _ (.mulx ..) => some .bmi2
  | .regular _ _ (.adcx ..) | .regular _ _ (.adox ..) => some .adx
  | _ => none

/-- The capabilities that the instructions of `p` need, in the order of `Cap.all`. A record's
capability set must be exactly this (the object check and the reader): it lists no feature the
routine does not use. -/
def capsOf (p : Program) : Caps :=
  Cap.all.filter fun c => p.any fun | .instr i => Instr.cap? i == some c | _ => false

/-- A directive of the tail: a label or a data directive. -/
def isTail : Directive → Bool
  | .label _ | .byteArray _ => true
  | _ => false

/-- The directives after the last instruction. -/
def tail (p : Program) : Program := (p.reverse.takeWhile isTail).reverse

/-- The directives up to and including the last instruction. -/
def code (p : Program) : Program := (p.reverse.dropWhile isTail).reverse

/-- The number of data bytes in `t` before the label `l`, if `l` is a label of `t`. -/
def labelOffset (t : Program) (l : Kraken.Label) : Option Nat :=
  go t 0
where
  go : Program → Nat → Option Nat
    | [], _ => none
    | .label l' :: ds, n => if l' = l then some n else go ds n
    | .byteArray a :: ds, n => go ds (n + a.size)
    | _ :: ds, n => go ds n

/-- The total number of data bytes in `t`. -/
def dataSize (t : Program) : Nat := (dataBytes t).length

/-- `L(%rip)`, with `L` a label of the tail and the `n`-byte span `[L, L + n)` inside the data. -/
def constOk (t : Program) (n : Nat) (a : AddrExpr) : Bool :=
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ =>
    match labelOffset t l with
    | some o => decide (o + n ≤ dataSize t)
    | none => false
  | _ => false

/-- `L(%rip)` as the operand of an `n`-byte load that needs `n`-byte alignment: `constOk`, with
`L` at an offset that is a multiple of `n`. In a layout where the constants are aligned
(`ConstsAligned`, whose alignment `constAlign` is at least that of every instruction), `L` is
then a multiple of `n`. -/
def alignedConstOk (t : Program) (n : Nat) (a : AddrExpr) : Bool :=
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ =>
    match labelOffset t l with
    | some o => decide (o + n ≤ dataSize t) && decide (o % n = 0)
    | none => false
  | _ => false

/-- `disp(%base,%index,scale)`: a base register other than `rsp`, no index or an index other than
`rsp`, any scale (1, 2, 4 or 8), and an integer displacement that fits in 32 bits (signed). No
`%rip`, no absolute address (a base is required) and no label. The address is computed from
registers, so whether the access lies inside the data is not decided here: the proof of the
routine shows it at the step that reads. -/
def indexedOk (a : AddrExpr) : Bool :=
  match a with
  | ⟨some (.reg b), idx, .int64 d⟩ =>
    b != .rsp && (match idx with | none => true | some ⟨r, _⟩ => r != .rsp) &&
      Profile.immFits .W64 d
  | _ => false

/-- A memory source of `n` bytes: a constant `L(%rip)` or an indexed address. -/
def memOk (t : Program) (n : Nat) (a : AddrExpr) : Bool := constOk t n a || indexedOk a

/-- `disp(%rsp)`, with no index and an integer displacement that fits in 32 bits (signed): the
displacement. -/
def stackDisp? (a : AddrExpr) : Option Int :=
  match a with
  | ⟨some (.reg .rsp), none, .int64 d⟩ => if Profile.immFits .W64 d then some d.toInt else none
  | _ => none

/-- An `n`-byte access at entry offset `o` (from the entry `rsp`) inside the reservation
`[-stack, 0)`. -/
def inReserve (stack n : Nat) (o : Int) : Bool :=
  decide (-(stack : Int) ≤ o) && decide (o + n ≤ 0)

/-- An `n`-byte access at entry offset `o` inside the stack arguments `[8, 8 + 8 * args)`. -/
def inArgs (args n : Nat) (o : Int) : Bool :=
  decide (8 ≤ o) && decide (o + n ≤ 8 + 8 * (args : Int))

/-- The frame of an instruction: there `rsp` is `depth` bytes below the entry `rsp`, and `up`
records that `rsp` has moved up since the entry (by a `pop` or an `add`), after which it never
moves down again. -/
structure Frame where
  depth : Nat := 0
  up : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The lowest displacement from the current `rsp` that a load may use in frame `f`: the red zone,
`-128`, until `rsp` moves up, and `0` after. -/
def loadFloor (f : Frame) : Int := if f.up then 0 else -128

/-- A load of `n ≥ 1` bytes at `disp(%rsp)` in frame `f`: the displacement is at or above the load
floor, and the entry offset `disp - depth` is inside the reservation or the stack arguments. -/
def stackRead (stack args : Nat) (f : Frame) (n : Nat) (a : AddrExpr) : Bool :=
  match stackDisp? a with
  | some d => decide (0 < n) && decide (loadFloor f ≤ d) &&
      (inReserve stack n (d - f.depth) || inArgs args n (d - f.depth))
  | none => false

/-- A store of `n ≥ 1` bytes at `disp(%rsp)` in frame `f`: inside the red zone of the current
`rsp` or above it, and at an entry offset inside the reservation. -/
def stackWrite (stack : Nat) (f : Frame) (n : Nat) (a : AddrExpr) : Bool :=
  match stackDisp? a with
  | some d => decide (0 < n) && decide (-128 ≤ d) && inReserve stack n (d - f.depth)
  | none => false

/-- A memory source of `n` bytes: a constant, an indexed address, or a stack load. -/
def memOkS (t : Program) (stack args : Nat) (f : Frame) (n : Nat) (a : AddrExpr) : Bool :=
  memOk t n a || stackRead stack args f n a

/-- `L(%rip)` with `L` a label of the tail: the address of the data, for `lea`. -/
def dataLabel (t : Program) (a : AddrExpr) : Bool :=
  match a with
  | ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ => (labelOffset t l).isSome
  | _ => false

/-- `xmm0`–`xmm15` (`xmm16`–`31` need an EVEX encoding). -/
def lowMm : RegMm → Bool
  | .mm0 | .mm1 | .mm2 | .mm3 | .mm4 | .mm5 | .mm6 | .mm7
  | .mm8 | .mm9 | .mm10 | .mm11 | .mm12 | .mm13 | .mm14 | .mm15 => true
  | _ => false

def xmm : AvxReg .W128 → Bool
  | .xmm r => lowMm r

/-- An xmm register destination (no store). -/
def xdst : AvxRegOrMem .W128 → Bool
  | .avx r => xmm r
  | .mem _ => false

/-- An xmm register, or an `n`-byte constant, indexed or stack load. -/
def xsrc (t : Program) (stack args : Nat) (f : Frame) (n : Nat) : AvxRegOrMem .W128 → Bool
  | .avx r => xmm r
  | .mem a => memOkS t stack args f n a

/-- An xmm register, or an `n`-byte constant at an `n`-aligned offset (`alignedConstOk`): the
source of a load that needs `n`-byte alignment. -/
def xsrcA (t : Program) (n : Nat) : AvxRegOrMem .W128 → Bool
  | .avx r => xmm r
  | .mem a => alignedConstOk t n a

/-- `movss`/`movsd` from an xmm register to an `n`-byte stack slot in the reservation. -/
def xstore (stack : Nat) (f : Frame) (n : Nat) : AvxDst .W128 → AvxRegOrMem .W128 → Bool
  | .mem a, .avx r => stackWrite stack f n a && xmm r
  | _, _ => false

/-- A general-purpose source of width `n`: a readable register. -/
def gsrc {n} : RegOrMem n → Bool
  | .reg r => Profile.rd r
  | .mem _ => false

/-- A general-purpose source of width `n`: a readable register, or an `n`-byte constant, indexed
or stack load. -/
def gsrcC (t : Program) (stack args : Nat) (f : Frame) {n : Width} : RegOrMem n → Bool
  | .reg r => Profile.rd r
  | .mem a => memOkS t stack args f n.bytes a

/-- A general-purpose destination of width `n`: a writable register (not `rsp`). -/
def gdst {n} : RegOrMem n → Bool
  | .reg r => Profile.wr r
  | .mem _ => false

def w32or64 (n : Width) : Bool := n == .W32 || n == .W64

/-- The admitted SSE/SSE2 rows, at operation width `W128`: the scalar rows, the packed rows
`movdqu`, `movdqa`, `pcmpeqb` and `pmovmskb`, and the bitwise rows (`andps`, `andnps`, `orps`,
`xorps` and the `pd` forms) between xmm registers. -/
def sseOp (t : Program) (stack args : Nat) (f : Frame) : AvxOperation .W128 → Bool
  | .movScalar fw d s =>
    (xdst d && xsrc t stack args f fw.toWidth.bytes s) || xstore stack f fw.toWidth.bytes d s
  | .movaps d s | .movapd d s | .movdqa d s | .pcmpeqb d s => xdst d && xsrcA t 16 s
  | .movdqu d s => xdst d && xsrc t stack args f 16 s
  | .pmovmskb n d s => n == .W32 && Profile.wr d && xmm s
  | .andps d s | .andpd d s | .andnps d s | .andnpd d s | .orps d s | .orpd d s | .xorps d s
  | .xorpd d s => xdst d && xdst s
  | .movq d s => xmm d && xmm s
  | .movIn n d s => w32or64 n && xmm d && gsrcC t stack args f s
  | .movOut n d s => w32or64 n && gdst d && xmm s
  | .adds fw d s | .subs fw d s | .muls fw d s | .divs fw d s | .sqrts fw d s | .mins fw d s
  | .maxs fw d s | .cvts2s fw d s | .ucomis fw d s | .comis fw d s =>
    xmm d && xsrc t stack args f fw.toWidth.bytes s
  | .cvtsi2s _ n d s => w32or64 n && xmm d && gsrc s
  | .cvtts2si fw n d s => w32or64 n && Profile.wr d && xsrc t stack args f fw.toWidth.bytes s
  | _ => false

/-! ### The CPU feature gate -/

/-- The gate's flag for the capability set `caps`: the one-byte symbol `asm_extern__cpu_` followed
by the names of the set, in the order of `Cap.all`, joined by `_` (`asm_extern__cpu_bmi2`,
`asm_extern__cpu_adx`, `asm_extern__cpu_bmi2_adx`). The byte is nonzero only if the CPU has every
feature of the set. No routine symbol has this form: a mangled name never starts with `_c`. Any
other list, such as the empty set or one out of order, has the empty label, which is not a flag
(`gateFlags`), so no gate admits it. The names are literals so that `decide` evaluates them. -/
def gateFlag : Caps → Kraken.Label
  | [.bmi2] => "asm_extern__cpu_bmi2"
  | [.adx] => "asm_extern__cpu_adx"
  | [.bmi2, .adx] => "asm_extern__cpu_bmi2_adx"
  | _ => ""

/-- The flags of the nonempty capability sets. -/
def gateFlags : List Kraken.Label :=
  ["asm_extern__cpu_bmi2", "asm_extern__cpu_adx", "asm_extern__cpu_bmi2_adx"]

def isGateFlag (l : Kraken.Label) : Bool := gateFlags.contains l

/-- The gate read `cmpb $0, flag(%rip)`, which sets `ZF` exactly when the flag byte is 0. -/
def gateInstr (flag : Kraken.Label) : Instr :=
  .regular .W64 .W8
    (.cmp (.mem ⟨some .rip, none, .sub (.label flag) .after_current_instruction⟩) (.imm (.int64 0)))

/-- A memory operand `flag(%rip)` naming a gate flag. -/
def gateMem {w} : RegOrMem w → Bool
  | .mem ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ => isGateFlag l
  | _ => false

/-- The gate row of the capability set `caps`: `cmpb $0, (gateFlag caps)(%rip)`, for a nonempty
set in the order of `Cap.all` (so that `gateFlag caps` is a gate flag). It reads the flag byte,
an address outside the program, so it counts as a read of the entry memory (`instrIndexed`).
`admits` takes the row only as instruction 2 of an in-place routine (`gateSited`), and `gateOk`
checks that it is the one directive there that names the flag. -/
def gateOp (caps : Caps) {w : Width} : Operation w → Bool
  | .cmp (.mem ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩) (.imm (.int64 c)) =>
    w == .W8 && isGateFlag l && l == gateFlag caps && c == 0
  | _ => false

/-- Whether `d` is a gate read of some flag (`gateInstr`). -/
def isGateD : Directive → Bool
  | .instr (.regular .W64 .W8 (.cmp (.mem ⟨some .rip, none, .sub (.label l)
      .after_current_instruction⟩) (.imm (.int64 0)))) => isGateFlag l
  | _ => false

/-- The labels that the directives of `p` name, except the flag of a gate read: those must be
labels of `p` (`admits`). -/
def namedLabels (p : Program) : List Kraken.Label := Program.usedLabels (p.filter (!isGateD ·))

/-- A memory source that is neither a constant `L(%rip)` nor a stack load `disp(%rsp)`: an
indexed load. -/
def idxM (a : AddrExpr) : Bool := !(a.base matches some .rip) && !(a.base matches some (.reg .rsp))

def xIdx : AvxRegOrMem .W128 → Bool
  | .mem a => idxM a
  | .avx _ => false

def gIdx {n} : RegOrMem n → Bool
  | .mem a => idxM a
  | .reg _ => false

def oIdx {n} : Operand n → Bool
  | .regOrMem s => gIdx s
  | .imm _ => false

/-- The instruction reads through an indexed address, or reads a gate flag (`gateMem`): either way
an address of the entry memory that the profile does not bound. -/
def instrIndexed : Instr → Bool
  | .regular .W64 _ (.mov _ (.regOrMem s)) => gIdx s
  | .regular .W64 _ (.add _ s) | .regular .W64 _ (.adc _ s) | .regular .W64 _ (.sub _ s)
  | .regular .W64 _ (.sbb _ s) | .regular .W64 _ (.and _ s)
  | .regular .W64 _ (.or _ s) | .regular .W64 _ (.xor _ s) => oIdx s
  | .regular .W64 _ (.cmp a b) => gIdx a || oIdx b || gateMem a
  | .regular .W64 _ (.test a b) | .regular .W64 _ (.imul _ a b) =>
    gIdx a || oIdx b
  | .regular .W64 _ (.mulx _ _ s) | .regular .W64 _ (.adcx _ s) | .regular .W64 _ (.adox _ s) =>
    gIdx s
  | .avx .W64 .W128 o =>
    match o with
    | .movScalar _ _ s | .adds _ _ s | .subs _ _ s | .muls _ _ s | .divs _ _ s | .sqrts _ _ s
    | .mins _ _ s | .maxs _ _ s | .cvts2s _ _ s | .ucomis _ _ s | .comis _ _ s
    | .cvtts2si _ _ _ s => xIdx s
    | .movdqu _ s => xIdx s
    | .movIn _ _ s => gIdx s
    | _ => false
  | _ => false

/-- The program reads through an indexed address somewhere in its code. -/
def indexed (p : Program) : Bool :=
  (code p).any fun
    | .instr i => instrIndexed i
    | _ => false

/-- The integer rows that read data: `mov` of any width into a writable register from a
constant, an indexed address or a stack load. -/
def movLoad (t : Program) (stack args : Nat) (f : Frame) (w : Width) (d : RegOrMem w)
    (a : AddrExpr) : Bool :=
  gdst d && (memOk t w.bytes a || stackRead stack args f w.bytes a)

/-- The integer store: `mov` of any width into the reservation from a general-purpose register
or an immediate that fits the width. -/
def movStore (stack : Nat) (f : Frame) (w : Width) (a : AddrExpr) (s : Operand w) : Bool :=
  stackWrite stack f w.bytes a && (match s with
    | .regOrMem (.reg r) => Profile.rd r
    | .imm c => Profile.imm w c
    | _ => false)

/-- The store to an indexed address, admitted only with `stores`: `mov` of any width to
`disp(%base,%index,scale)` (`indexedOk`) from a general-purpose register or an immediate that fits
the width. -/
def heapStore (w : Width) (a : AddrExpr) (s : Operand w) : Bool :=
  indexedOk a && (match s with
    | .regOrMem (.reg r) => Profile.rd r
    | .imm c => Profile.imm w c
    | _ => false)

/-- A readable register or an immediate that fits the width: the other operand of an integer
row with a memory source. -/
def regImm {w : Width} : Operand w → Bool
  | .regOrMem (.reg r) => Profile.rd r
  | .imm c => Profile.imm w c
  | .regOrMem (.mem _) => false

/-- The integer rows with a memory source, `n` bytes at the operation width from a constant, an
indexed address or a stack load (`memOkS`): `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor`
into a writable register; `cmp` of a register with memory, and `cmp` and `test` of memory with a register or an
immediate; `imul` of a writable register by memory, and `imul` of memory by an immediate into a
writable register (16, 32 or 64 bits). The destination is a register: none of these rows
writes memory. -/
def aluLoad (t : Program) (stack args : Nat) (f : Frame) {w : Width} (o : Operation w) : Bool :=
  match o with
  | .add d (.regOrMem (.mem a)) | .adc d (.regOrMem (.mem a)) | .sub d (.regOrMem (.mem a))
  | .sbb d (.regOrMem (.mem a)) | .and d (.regOrMem (.mem a)) | .or d (.regOrMem (.mem a))
  | .xor d (.regOrMem (.mem a)) =>
    gdst d && memOkS t stack args f w.bytes a
  | .cmp (.reg r) (.regOrMem (.mem a)) => Profile.rd r && memOkS t stack args f w.bytes a
  | .cmp (.mem a) b | .test (.mem a) b => memOkS t stack args f w.bytes a && regImm b
  | .imul none d (.regOrMem (.mem a)) =>
    Profile.wide w && gdst d && memOkS t stack args f w.bytes a
  | .imul (some d) (.mem a) (.imm c) =>
    Profile.wide w && gdst d && memOkS t stack args f w.bytes a && Profile.imm w c
  | _ => false

/-- The rows that need a capability (`Cap`), each at 64 bits only, with a readable register or an
8-byte constant, indexed or stack load as the source (`gsrcC`): `mulx` (BMI2) into two different
writable registers, and `adcx` and `adox` (ADX) into a writable register. None writes memory or
names a label. -/
def capOp (t : Program) (caps : Caps) (stack args : Nat) (f : Frame) {w : Width}
    (o : Operation w) : Bool :=
  w == .W64 &&
    match o with
    | .mulx hi lo s =>
      caps.contains .bmi2 && Profile.wr hi && Profile.wr lo && hi != lo && gsrcC t stack args f s
    | .adcx d s | .adox d s => caps.contains .adx && Profile.wr d && gsrcC t stack args f s
    | _ => false

/-- An integer row that names no tail label (so no jump goes past the last instruction) and no gate
flag (so no jump goes to the flag). -/
def intRow (t : Program) {w : Width} (o : Operation w) : Bool :=
  Profile.intInstr (.regular .W64 w o) &&
    (Operation.usedLabels o).all fun l => (labelOffset t l).isNone && !isGateFlag l

/-- An admitted general-purpose instruction that does not write `rsp`: `lea` of a tail label, a
load into a register, a store to the stack (or, with `stores`, to an indexed address), an integer
row with a memory source, a row of the capability set `caps`, the gate row of `caps`, or an
integer row. -/
def regularOp (t : Program) (caps : Caps) (stack args : Nat) (stores : Bool) (f : Frame)
    {w : Width} (o : Operation w) : Bool :=
  match o with
  | .lea d a => if dataLabel t a then w == .W64 && Profile.wr d else intRow t (.lea d a)
  | .mov d (.regOrMem (.mem a)) => movLoad t stack args f w d a
  | .mov (.mem a) s => movStore stack f w a s || (stores && heapStore w a s)
  | o => aluLoad t stack args f o || capOp t caps stack args f o || gateOp caps o || intRow t o

/-! ### Moving `rsp` -/

/-- The change of frame depth made by an instruction that writes `rsp`: `pushq` (`8`) and `popq`
(`-8`) of a 64-bit register other than `rsp`, and `subq $c, %rsp` (`c`) and `addq $c, %rsp`
(`-c`) with an immediate `c` that fits in 32 bits (signed). `none` for every other instruction. -/
def rspDelta : Instr → Option Int
  | .regular .W64 .W64 (.push (.regOrMem (.reg r))) => if Profile.wr r then some 8 else none
  | .regular .W64 .W64 (.pop (.reg r)) => if Profile.wr r then some (-8) else none
  | .regular .W64 .W64 (.sub (.reg (.low .rsp _)) (.imm (.int64 i))) =>
    if Profile.immFits .W64 i then some i.toInt else none
  | .regular .W64 .W64 (.add (.reg (.low .rsp _)) (.imm (.int64 i))) =>
    if Profile.immFits .W64 i then some (-i.toInt) else none
  | _ => none

/-- The frame after a change of depth `c` in frame `f`, with stack budget `stack`. A move down
(`0 < c`) is allowed only before `rsp` has moved up, and must stay inside the reservation; a move
up (`c < 0`) must not go above the entry `rsp`, and sets `up`. -/
def adjust (stack : Nat) (f : Frame) (c : Int) : Option Frame :=
  if 0 < c then
    if !f.up && f.depth + c.toNat ≤ stack then some ⟨f.depth + c.toNat, false⟩ else none
  else if c < 0 && c.natAbs ≤ f.depth then some ⟨f.depth - c.natAbs, true⟩ else none

def isRetI : Instr → Bool | .regular .W64 .W64 .ret => true | _ => false
def isJmpI : Instr → Bool | .regular .W64 .W64 (.jmp _) => true | _ => false

/-- An admitted instruction of the code part, in frame `f`. -/
def instr (t : Program) (caps : Caps) (stack args : Nat) (stores : Bool) (f : Frame) (i : Instr) :
    Bool :=
  match rspDelta i with
  | some c => (adjust stack f c).isSome
  | none =>
    match i with
    | .regular .W64 _ o => regularOp t caps stack args stores f o
    | .avx .W64 .W128 o => sseOp t stack args f o
    | _ => false

/-- The frame after an instruction in frame `f`, if it falls through: `none` after `ret` and
`jmp`. -/
def after (stack : Nat) (f : Frame) (i : Instr) : Option Frame :=
  match rspDelta i with
  | some c => adjust stack f c
  | none => if isRetI i || isJmpI i then none else some f

/-- The frame of each label, from an annotation (the frame `{}`, at the entry `rsp`, for a label
it does not list). -/
def labelFrame (L : List (Kraken.Label × Frame)) (l : Kraken.Label) : Frame := (L.lookup l).getD {}

/-- An instruction in frame `f`: the frame lies inside the reservation, the instruction is
admitted, a `ret` is only at the entry `rsp`, and every label of the code it names (a jump target)
has the frame `f`. -/
def instrOk (t : Program) (caps : Caps) (stack args : Nat) (stores : Bool)
    (L : List (Kraken.Label × Frame)) (f : Frame) (i : Instr) : Bool :=
  decide (f.depth ≤ stack) && instr t caps stack args stores f i && (!isRetI i || f.depth == 0) &&
    (Instr.usedLabels i).all fun l => (labelOffset t l).isSome || labelFrame L l == f

/-- The frame check of the code `c`, for the label annotation `L`. `cur` is the frame that falls
through into the next directive (`none` after `ret` and `jmp`). Each label has its annotated
frame, which must be the frame falling through into it; each instruction is checked in the frame
of the directive before it, or `{}` if nothing falls through into it (unreachable code). -/
def codeOk (t : Program) (caps : Caps) (stack args : Nat) (stores : Bool)
    (L : List (Kraken.Label × Frame)) : Program → Option Frame → Bool
  | [], _ => true
  | .label l :: ds, cur =>
    cur.all (· == labelFrame L l) && codeOk t caps stack args stores L ds (some (labelFrame L l))
  | .instr i :: ds, cur =>
    instrOk t caps stack args stores L (cur.getD {}) i &&
      codeOk t caps stack args stores L ds (after stack (cur.getD {}) i)
  | _ :: _, _ => false

/-- One forward pass of the label annotation: each label not yet annotated gets the frame that
falls through into it or that a jump to it carries. Not trusted: `codeOk` checks the result. -/
def solvePass (t : Program) (stack : Nat) :
    Program → Option Frame → List (Kraken.Label × Frame) → List (Kraken.Label × Frame)
  | [], _, acc => acc
  | .label l :: ds, cur, acc =>
    match acc.lookup l, cur with
    | some g, _ => solvePass t stack ds (some g) acc
    | none, some g => solvePass t stack ds (some g) ((l, g) :: acc)
    | none, none => solvePass t stack ds none acc
  | .instr i :: ds, cur, acc =>
    let f := cur.getD {}
    let acc := (Instr.usedLabels i).foldl (fun acc l =>
      if (labelOffset t l).isNone && (acc.lookup l).isNone then (l, f) :: acc else acc) acc
    solvePass t stack ds (after stack f i) acc
  | _ :: ds, cur, acc => solvePass t stack ds cur acc

/-- Passes until the annotation no longer grows, at most `n`. -/
def solve (t : Program) (stack : Nat) (c : Program) :
    Nat → List (Kraken.Label × Frame) → List (Kraken.Label × Frame)
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := solvePass t stack c (some {}) acc
    if acc'.length == acc.length then acc else solve t stack c n acc'

/-- The label annotation of `p` with stack budget `stack`. -/
def labelFrames (p : Program) (stack : Nat) : List (Kraken.Label × Frame) :=
  solve (tail p) stack (code p) ((code p).length + 1) []

/-- `cmpl $1, 0(%r)` for some register `r`: the form of the in-place guard (`isGuard`). -/
def isGuardRow : Instr → Bool
  | .regular .W64 .W32 (.cmp (.mem ⟨some (.reg _), none, .int64 d⟩) (.imm (.int64 c))) =>
    d == 0 && c == 1
  | _ => false

/-- Where a gate read (`isGateD`) may stand in an admitted program: only with `stores`, which only
an in-place routine uses (`admitsInPlace`), and only as instruction 2 of a program that starts with
the entry label and the form of the in-place guard (`cmpl $1, 0(%r)`, then `jne`), with `je` as
instruction 3. No other directive is a gate read. `gateOk` checks the rest of the gate. -/
def gateSited (stores : Bool) : Program → Bool
  | .label _ :: .instr i0 :: .instr (.regular .W64 .W64 (.jcc .nz _)) :: d3 ::
      .instr (.regular .W64 .W64 (.jcc .z _)) :: rest =>
    !isGateD (.instr i0) && (!isGateD d3 || (stores && isGuardRow i0)) && !rest.any isGateD
  | p => !p.any isGateD

/-- Where capability rows may stand: with a nonempty capability set, only in a program whose
instruction 2 is a gate read, which `gateSited` places after the form of the in-place guard and
before `je`, with `stores`. So `admits` takes the rows of `capOp` only in a gated in-place
routine; `admitsInPlace` checks the rest of the gate (`gateOk`). -/
def capsSited (caps : Caps) (stores : Bool) (p : Program) : Bool :=
  caps.isEmpty || (stores && match p with
    | _ :: _ :: _ :: d3 :: _ => isGateD d3
    | _ => false)

/-- The rows of the subset check, for the capability set `caps`, a stack budget `stack` and `args`
stack argument words (both `0` by default: no stack access at all), and, with `stores` (`false` by
default), stores to indexed addresses (`heapStore`) for a routine that declares a write span, and
the gate read of an in-place routine at its place (`gateSited`). Every fact about a program's
shape that the proofs use comes from it (`Shape`), so `asm_exec` checks it with every capability,
on bodies whose gate a proof has replaced (`bridgeGate`). -/
def admitsRows (p : Program) (entry : Kraken.Label) (caps : Caps) (stack : Nat := 0)
    (args : Nat := 0) (stores : Bool := false) : Bool :=
  let c := code p
  let t := tail p
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((c.reverse.head?.map isRet).getD false) &&                    -- the last instruction is `ret`
  codeOk t caps stack args stores (labelFrames p stack) c (some {}) && -- the frame check
  (namedLabels p).all (· ∈ Kraken.Program.labels p) &&           -- closed, but for gate flags
  ((Kraken.Program.labels p).Nodup &&
    (Kraken.Program.labels p).all labelOk &&                      -- printable as identifiers
    !(Kraken.Program.labels p).any isGateFlag) &&                 -- no label is a gate flag
  gateSited stores p                                             -- the gate read at its place

/-- The subset check: `admitsRows`, and, for a nonempty `caps`, the gate that capability rows
need (`capsSited`). -/
def admits (p : Program) (entry : Kraken.Label) (caps : Caps) (stack : Nat := 0) (args : Nat := 0)
    (stores : Bool := false) : Bool :=
  admitsRows p entry caps stack args stores && capsSited caps stores p

/-! ### The fallback exit -/

/-- Whether `d` is the direct jump `jmp fb`. A conditional jump to `fb` is not one: the fallback
exit is a single `jmp`, whose encoding `e9 rel32` carries the one relocation the object check
admits. -/
def jumpsTo (fb : Kraken.Label) : Directive → Bool
  | .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))) => l == fb
  | _ => false

/-- `d` with the direct jump `jmp fb` made a jump to `l`. -/
def retarget (fb l : Kraken.Label) (d : Directive) : Directive :=
  match d with
  | .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l') .after_current_instruction)))) =>
    if l' == fb then .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l)
      .after_current_instruction)))) else d
  | d => d

/-- The subset check for a routine with the fallback exit `fb`, a symbol outside the program:
`fb` is a valid label, not a gate flag and not a local one (`.L…`), that `p` does not define, exactly one directive
of `p` names it, that directive is the direct jump `jmp fb`, and `p` with that jump retargeted to
the entry label is admitted (`admits`). So every other condition is `admits`'s, and the frame
check gives the jump the entry frame `{}`: `rsp` is at its entry value, as the fallback's caller
needs. -/
def admitsFallback (p : Program) (entry fb : Kraken.Label) (caps : Caps) (stack : Nat := 0)
    (args : Nat := 0) (stores : Bool := false) : Bool :=
  (labelOk fb && !isGateFlag fb) && fb.toList.head? != some '.' &&
    !(Kraken.Program.labels p).contains fb &&
    (p.filter fun d => d.usedLabels.contains fb).length == 1 &&
    (p.filter (jumpsTo fb)).length == 1 &&
    admits (p.map (retarget fb entry)) entry caps stack args stores

/-! ### The in-place guard -/

/-- `cmpl $1, 0(%r)`: the 32-bit compare of the reference count `m_rc`, the word at offset 0 of
the object that `r` points to, with 1. -/
def isGuard (r : Reg64) : Instr → Bool
  | .regular .W64 .W32 (.cmp (.mem ⟨some (.reg b), none, .int64 d⟩) (.imm (.int64 c))) =>
    b == r && d == 0 && c == 1
  | _ => false

/-- Whether the code at label `l` of `p` is `jmp fb`: the label is followed directly by that
jump, which never falls through, so it is the label's only instruction. -/
def stubAt (l fb : Kraken.Label) : Program → Bool
  | .label l' :: d :: ds => (l' == l && jumpsTo fb d) || stubAt l fb (d :: ds)
  | _ :: ds => stubAt l fb ds
  | [] => false

/-! The memory operands of an instruction, every one that names an address (`lea`'s too). -/

def rmAddrs {w} : RegOrMem w → List AddrExpr
  | .reg _ => []
  | .mem a => [a]

def avxAddrs {w} : AvxRegOrMem w → List AddrExpr
  | .avx _ => []
  | .mem a => [a]

def operandAddrs {w} : Operand w → List AddrExpr
  | .regOrMem o => rmAddrs o
  | .imm _ => []

def avxCountAddrs : AvxShiftCount → List AddrExpr
  | .regOrMem o => avxAddrs o
  | .imm8 _ => []

def relAddrs : RelRegOrMem → List AddrExpr
  | .mem a => [a]
  | .rel _ | .reg _ => []

def opAddrs {w} : Operation w → List AddrExpr
  | .mov d o | .add d o | .adc d o | .sub d o | .sbb d o | .and d o | .or d o | .xor d o
  | .cmp d o | .test d o | .btc d o => rmAddrs d ++ operandAddrs o
  | .movsx d m | .movzx d m => rmAddrs d ++ rmAddrs m
  | .push o => operandAddrs o
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .xchg d _ => rmAddrs d
  | .cmovcc _ _ m | .adcx _ m | .adox _ m | .mulx _ _ m
  | .tzcnt _ m | .lzcnt _ m | .bsf _ m | .bsr _ m | .popcnt _ m
  | .shlx _ m _ | .shrx _ m _ | .sarx _ m _ | .rorx _ m _ => rmAddrs m
  | .imul d m o => (d.elim [] rmAddrs) ++ rmAddrs m ++ operandAddrs o
  | .lea _ a | .prefetch _ a => [a]
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _
  | .shld d _ _ | .shrd d _ _ => rmAddrs d
  | .jmp t | .call t => relAddrs t
  | .jcc _ _ | .jrcxz _ | .movs _ | .stos _ | .bswap _ | .cld | .std | .ret | .nop _
  | .nopalign _ _ => []

def avxOpAddrs {w} : AvxOperation w → List AddrExpr
  | .movups d m | .vmovups d m | .movaps d m | .vmovaps d m | .vmovdqa d m | .subps d m
  | .addps d m | .movdqu d m | .andps d m | .andpd d m | .andnps d m | .andnpd d m | .orps d m
  | .orpd d m | .xorps d m | .xorpd d m | .movdqa d m | .padd _ d m | .pshufb d m
  | .pcmpeqb d m | .pand d m | .pandn d m | .por d m | .pxor d m | .punpckl _ d m
  | .punpckh _ d m | .vmovdqu d m | .sha256rnds2 d m | .sha256msg1 d m | .sha256msg2 d m
  | .vmovdqu32 d m | .vmovdqa32 d m | .movapd d m | .movScalar _ d m
  | .pshufd d m _ | .palignr d m _ | .pblendw d m _ | .vpror _ d m _ =>
    avxAddrs d ++ avxAddrs m
  | .vpadd _ d m₁ m₂ | .vpshufb d m₁ m₂ | .vpermi2 _ d m₁ m₂ | .vpand d m₁ m₂ | .vpandn d m₁ m₂
  | .vpor d m₁ m₂ | .vpxor d m₁ m₂ | .vpunpckl _ d m₁ m₂ | .vpunpckh _ d m₁ m₂
  | .vpternlogd d m₁ m₂ _ | .vshufps d m₁ m₂ _ | .vinserti64x4 d m₁ m₂ _
  | .vperm2i128 d m₁ m₂ _ => avxAddrs d ++ avxAddrs m₁ ++ avxAddrs m₂
  | .adds _ _ m | .subs _ _ m | .muls _ _ m | .divs _ _ m | .sqrts _ _ m | .mins _ _ m
  | .maxs _ _ m | .cvts2s _ _ m | .ucomis _ _ m | .comis _ _ m | .cvtts2si _ _ _ m => avxAddrs m
  | .psll _ d c | .psrl _ d c => avxAddrs d ++ avxCountAddrs c
  | .vpsll _ d m c | .vpsrl _ d m c => avxAddrs d ++ avxAddrs m ++ avxCountAddrs c
  | .vmovIn _ _ m | .movIn _ _ m | .cvtsi2s _ _ _ m => rmAddrs m
  | .vmovOut _ d _ | .movOut _ d _ => rmAddrs d
  | .vmovq _ _ | .movq _ _ | .pmovmskb _ _ _ | .vzeroupper => []

def instrAddrs : Instr → List AddrExpr
  | .regular _ _ o => opAddrs o
  | .avx _ _ o => avxOpAddrs o

/-- A memory operand based on `r` whose displacement is not an integer of at least 8: it may name
the header word `[r, r + 8)`, which holds the reference count at `[r, r + 4)`. -/
def nearHeader (r : Reg64) (a : AddrExpr) : Bool :=
  a.base == some (.reg r) && (match a.disp with | .int64 d => decide (d.toInt < 8) | _ => true)

/-- The CPU feature gate of a routine with the capability set `caps` and the fallback exit `fb`,
on the directives after the guard's `jne`: nothing for the empty set; for a nonempty set,
instruction 2 is `cmpb $0, flag(%rip)` with `flag = gateFlag caps` (`gateInstr`) and instruction
3 is `je l` with `l: jmp fb` (`stubAt`), with no label between them, and no other directive names
`flag`. With `guardOk`'s other clauses no jump goes to instructions 2 and 3, so every run that
gets past the guard reads the flag and leaves for the fallback if it is 0. -/
def gateOk (caps : Caps) (fb : Kraken.Label) (rest : Program) : Bool :=
  match caps, rest with
  | [], _ => true
  | _ :: _, .instr i2 :: .instr (.regular .W64 .W64 (.jcc .z l)) :: body =>
    i2 == gateInstr (gateFlag caps) && gateFlag caps != fb && stubAt l fb body &&
      !(Program.usedLabels body).contains (gateFlag caps)
  | _ :: _, _ => false

/-- The guard of a routine that updates the object at `owned` in place, with the fallback exit
`fb` and the capability set `caps`:
- the program starts with the entry label, then instruction 0, `cmpl $1, 0(%owned)` (`isGuard`),
  then instruction 1, `jne l`, with no label between them;
- the code at `l` is `jmp fb` (`stubAt`);
- for a nonempty `caps`, the gate follows (`gateOk`);
- no directive names the entry label, so no jump goes to instruction 0 (the only label at its
  address) and none to instruction 1 (no label is at its address);
- no instruction after instruction 0 has a memory operand based on `owned` with a displacement
  below 8 (`nearHeader`), whatever `owned` holds there.

This is a syntactic filter. The last clause does not see an access through an index register,
through a copy of the pointer or through `owned` after it has changed; that no step other than
instruction 0 reads the count cell, and no step writes it, is the per-step access rule of the
routine's theorem. -/
def guardOk (p : Program) (entry fb : Kraken.Label) (owned : Reg64) (caps : Caps) : Bool :=
  match p with
  | .label e :: .instr i0 :: .instr (.regular .W64 .W64 (.jcc .nz l)) :: rest =>
    e == entry && isGuard owned i0 && stubAt l fb rest && gateOk caps fb rest &&
      !(Program.usedLabels p).contains entry &&
      rest.all fun
        | .instr i => (instrAddrs i).all (!nearHeader owned ·)
        | _ => true
  | _ => false

/-- The subset check for a routine that updates the object at `owned` in place: the guard and, for
a nonempty capability set, the gate (`guardOk`), and the fallback exit `fb` with stores to indexed
addresses (`admitsFallback … true`), since the routine writes the object's data. -/
def admitsInPlace (p : Program) (entry fb : Kraken.Label) (owned : Reg64) (caps : Caps)
    (stack : Nat := 0) (args : Nat := 0) : Bool :=
  guardOk p entry fb owned caps && admitsFallback p entry fb caps stack args true

end AsmExtern.Profile
