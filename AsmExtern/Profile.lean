/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Subset
public import AsmExtern.Spec

/-!
# The profile (ISA baseline x86-64-v1)

`Profile.admits p entry stack args` is the subset check. It is a Boolean function, and the
attribute has the kernel evaluate it on the frozen literal
(`foo._asm_subset : Profile.admits lit entry d k = true := Eq.refl true`), so its code is not
trusted, only its meaning.

An admitted program is `code ++ tail`:
- `code` starts with the entry label, ends with `ret`, and contains only labels, integer
  instructions (`Profile.intInstr`) and the SSE/SSE2 rows of `sseOp`;
- `tail` contains only labels and `byteArray` directives: the routine's read-only constants,
  one contiguous block right after the code;
- a memory operand is a source of an SSE row, of a `mov` to a register, or of an integer row
  (`aluLoad`: `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`, `cmp`, `test`, `imul`), and is either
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

`Profile.admitsFallback p entry fb` admits a program whose one other exit is a direct jump to a
symbol `fb` outside it: the same conditions, checked on the program with that jump retargeted to
the entry label.
-/

open Kraken.X64

@[expose] public section

namespace AsmExtern.Profile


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

/-- The instruction reads through an indexed address. -/
def instrIndexed : Instr → Bool
  | .regular .W64 _ (.mov _ (.regOrMem s)) => gIdx s
  | .regular .W64 _ (.add _ s) | .regular .W64 _ (.adc _ s) | .regular .W64 _ (.sub _ s)
  | .regular .W64 _ (.sbb _ s) | .regular .W64 _ (.and _ s)
  | .regular .W64 _ (.or _ s) | .regular .W64 _ (.xor _ s) => oIdx s
  | .regular .W64 _ (.cmp a b) | .regular .W64 _ (.test a b) | .regular .W64 _ (.imul _ a b) =>
    gIdx a || oIdx b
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

/-- An integer row that names no tail label (so no jump goes past the last instruction). -/
def intRow (t : Program) {w : Width} (o : Operation w) : Bool :=
  Profile.intInstr (.regular .W64 w o) &&
    (Operation.usedLabels o).all fun l => (labelOffset t l).isNone

/-- An admitted general-purpose instruction that does not write `rsp`: `lea` of a tail label, a
load into a register, a store to the stack (or, with `stores`, to an indexed address), an integer
row with a memory source, or an integer row. -/
def regularOp (t : Program) (stack args : Nat) (stores : Bool) (f : Frame) {w : Width}
    (o : Operation w) : Bool :=
  match o with
  | .lea d a => if dataLabel t a then w == .W64 && Profile.wr d else intRow t (.lea d a)
  | .mov d (.regOrMem (.mem a)) => movLoad t stack args f w d a
  | .mov (.mem a) s => movStore stack f w a s || (stores && heapStore w a s)
  | o => aluLoad t stack args f o || intRow t o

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
def instr (t : Program) (stack args : Nat) (stores : Bool) (f : Frame) (i : Instr) : Bool :=
  match rspDelta i with
  | some c => (adjust stack f c).isSome
  | none =>
    match i with
    | .regular .W64 _ o => regularOp t stack args stores f o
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
def instrOk (t : Program) (stack args : Nat) (stores : Bool) (L : List (Kraken.Label × Frame))
    (f : Frame) (i : Instr) : Bool :=
  decide (f.depth ≤ stack) && instr t stack args stores f i && (!isRetI i || f.depth == 0) &&
    (Instr.usedLabels i).all fun l => (labelOffset t l).isSome || labelFrame L l == f

/-- The frame check of the code `c`, for the label annotation `L`. `cur` is the frame that falls
through into the next directive (`none` after `ret` and `jmp`). Each label has its annotated
frame, which must be the frame falling through into it; each instruction is checked in the frame
of the directive before it, or `{}` if nothing falls through into it (unreachable code). -/
def codeOk (t : Program) (stack args : Nat) (stores : Bool) (L : List (Kraken.Label × Frame)) :
    Program → Option Frame → Bool
  | [], _ => true
  | .label l :: ds, cur =>
    cur.all (· == labelFrame L l) && codeOk t stack args stores L ds (some (labelFrame L l))
  | .instr i :: ds, cur =>
    instrOk t stack args stores L (cur.getD {}) i &&
      codeOk t stack args stores L ds (after stack (cur.getD {}) i)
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

/-- The subset check, for a stack budget `stack` and `args` stack argument words (both `0` by
default: no stack access at all), and, with `stores` (`false` by default), stores to indexed
addresses (`heapStore`) for a routine that declares a write span. -/
def admits (p : Program) (entry : Kraken.Label) (stack : Nat := 0) (args : Nat := 0)
    (stores : Bool := false) : Bool :=
  let c := code p
  let t := tail p
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((c.reverse.head?.map isRet).getD false) &&                    -- the last instruction is `ret`
  codeOk t stack args stores (labelFrames p stack) c (some {}) && -- the frame check
  p.usedLabels.all (· ∈ Kraken.Program.labels p) &&               -- closed
  ((Kraken.Program.labels p).Nodup &&
    (Kraken.Program.labels p).all labelOk)                        -- printable as identifiers

/-! ### The fallback exit -/

/-- Whether `d` is a direct jump to `fb`: `jmp fb` or `jcc fb`. -/
def jumpsTo (fb : Kraken.Label) : Directive → Bool
  | .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))) => l == fb
  | .instr (.regular .W64 .W64 (.jcc _ l)) => l == fb
  | _ => false

/-- `d` with a direct jump to `fb` made a jump to `l`. -/
def retarget (fb l : Kraken.Label) (d : Directive) : Directive :=
  match d with
  | .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l') .after_current_instruction)))) =>
    if l' == fb then .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l)
      .after_current_instruction)))) else d
  | .instr (.regular .W64 .W64 (.jcc cc l')) =>
    if l' == fb then .instr (.regular .W64 .W64 (.jcc cc l)) else d
  | d => d

/-- The subset check for a routine with the fallback exit `fb`, a symbol outside the program:
`fb` is a valid label, not a local one (`.L…`), that `p` does not define, exactly one directive of `p` names it, that
directive is a direct `jmp` or `jcc` to it, and `p` with that jump retargeted to the entry label is
admitted (`admits`). So every other condition is `admits`'s, and the frame check gives the jump
the entry frame `{}`: `rsp` is at its entry value, as the fallback's caller needs. -/
def admitsFallback (p : Program) (entry fb : Kraken.Label) (stack : Nat := 0) (args : Nat := 0)
    (stores : Bool := false) : Bool :=
  labelOk fb && fb.toList.head? != some '.' && !(Kraken.Program.labels p).contains fb &&
    (p.filter fun d => d.usedLabels.contains fb).length == 1 &&
    (p.filter (jumpsTo fb)).length == 1 &&
    admits (p.map (retarget fb entry)) entry stack args stores

end AsmExtern.Profile
