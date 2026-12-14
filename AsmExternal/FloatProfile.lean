/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Subset
public import AsmExternal.ABI.Float

/-!
# The float profile `float-v1` (ISA baseline x86-64-v1)

`FloatProfile.admits p entry` is the subset check of `docs/floats.md` §5–6, a Boolean function
the kernel evaluates on the frozen literal, like `IntProfile.admits` (`docs/soundness.md` §6).

An admitted program is `code ++ tail`:
- `code` starts with the entry label, ends with `ret`, and contains only labels, `int-v1`
  instructions (`IntProfile.instr`) and the SSE/SSE2 scalar rows of `sseOp`;
- `tail` contains only labels and `byteArray` directives: the routine's read-only constants,
  one contiguous block right after the code;
- a memory operand is a source of an SSE row or of a 32- or 64-bit `mov` to a register, and is
  either a constant `L(%rip)`, with `L` a label of the tail whose access span lies inside the data
  block (`constOk`), or an indexed address `disp(%base,%index,scale)` (`indexedOk`), whose value is
  not known here: that its span lies in the data is proved with the routine (`docs/floats.md` §6.2);
- `lea L(%rip), %reg` with `L` a label of the tail (`dataLabel`) takes the address of the data;
- with a stack budget `stack` and `args` stack argument words (`docs/stack.md`), a memory operand
  may also be `disp(%rsp)`: a load of `n` bytes inside the reservation `[rsp - stack, rsp)` or the
  stack arguments `[rsp + 8, rsp + 8 + 8 * args)` (`stackRead`), as a source wherever a load is
  admitted and as the source of a `mov` of any width into a register; or a store of `n` bytes
  inside the reservation (`stackWrite`), from a general-purpose register (`mov`, any width) or an
  xmm register (`movss`, `movsd`). `rsp` itself is still written only by `ret`, so these spans are
  fixed offsets from the entry `rsp`;
- no other `int-v1` instruction refers to a tail label (so no jump goes past the last instruction);
- the program is closed, defines each label once, and its labels are assembler identifiers.
-/

open Kraken.X64

@[expose] public section

namespace AsmExternal.FloatProfile

open IntProfile (isLabel isRet labelOk)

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

/-- `disp(%base,%index,scale)`: a base register other than `rsp`, no index or an index other than
`rsp`, any scale (1, 2, 4 or 8), and an integer displacement that fits in 32 bits (signed). No
`%rip`, no absolute address (a base is required) and no label. The address is computed from
registers, so whether the access lies inside the data is not decided here: the proof of the
routine shows it at the step that reads (`docs/floats.md` §6.2). -/
def indexedOk (a : AddrExpr) : Bool :=
  match a with
  | ⟨some (.reg b), idx, .int64 d⟩ =>
    b != .rsp && (match idx with | none => true | some ⟨r, _⟩ => r != .rsp) &&
      IntProfile.immFits .W64 d
  | _ => false

/-- A memory source of `n` bytes: a constant `L(%rip)` or an indexed address. -/
def memOk (t : Program) (n : Nat) (a : AddrExpr) : Bool := constOk t n a || indexedOk a

/-- `disp(%rsp)`, with no index and an integer displacement that fits in 32 bits (signed): the
displacement. -/
def stackDisp? (a : AddrExpr) : Option Int :=
  match a with
  | ⟨some (.reg .rsp), none, .int64 d⟩ => if IntProfile.immFits .W64 d then some d.toInt else none
  | _ => none

/-- An `n`-byte access at `disp(%rsp)` inside the reservation `[rsp - stack, rsp)`. -/
def inReserve (stack n : Nat) (o : Int) : Bool :=
  decide (-(stack : Int) ≤ o) && decide (o + n ≤ 0)

/-- An `n`-byte access at `disp(%rsp)` inside the stack arguments `[rsp + 8, rsp + 8 + 8 * args)`. -/
def inArgs (args n : Nat) (o : Int) : Bool :=
  decide (8 ≤ o) && decide (o + n ≤ 8 + 8 * (args : Int))

/-- A load of `n ≥ 1` bytes at `disp(%rsp)`, inside the reservation or the stack arguments. -/
def stackRead (stack args n : Nat) (a : AddrExpr) : Bool :=
  match stackDisp? a with
  | some o => decide (0 < n) && (inReserve stack n o || inArgs args n o)
  | none => false

/-- A store of `n ≥ 1` bytes at `disp(%rsp)`, inside the reservation. -/
def stackWrite (stack n : Nat) (a : AddrExpr) : Bool :=
  match stackDisp? a with
  | some o => decide (0 < n) && inReserve stack n o
  | none => false

/-- A memory source of `n` bytes: a constant, an indexed address, or a stack load. -/
def memOkS (t : Program) (stack args n : Nat) (a : AddrExpr) : Bool :=
  memOk t n a || stackRead stack args n a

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
def xsrc (t : Program) (stack args n : Nat) : AvxRegOrMem .W128 → Bool
  | .avx r => xmm r
  | .mem a => memOkS t stack args n a

/-- `movss`/`movsd` from an xmm register to an `n`-byte stack slot in the reservation. -/
def xstore (stack n : Nat) : AvxDst .W128 → AvxRegOrMem .W128 → Bool
  | .mem a, .avx r => stackWrite stack n a && xmm r
  | _, _ => false

/-- A general-purpose source of width `n`: a readable register. -/
def gsrc {n} : RegOrMem n → Bool
  | .reg r => IntProfile.rd r
  | .mem _ => false

/-- A general-purpose source of width `n`: a readable register, or an `n`-byte constant, indexed
or stack load. -/
def gsrcC (t : Program) (stack args : Nat) {n : Width} : RegOrMem n → Bool
  | .reg r => IntProfile.rd r
  | .mem a => memOkS t stack args n.bytes a

/-- A general-purpose destination of width `n`: a writable register (not `rsp`). -/
def gdst {n} : RegOrMem n → Bool
  | .reg r => IntProfile.wr r
  | .mem _ => false

def w32or64 (n : Width) : Bool := n == .W32 || n == .W64

/-- The admitted SSE/SSE2 scalar rows (`docs/floats.md` §5), at operation width `W128`. -/
def sseOp (t : Program) (stack args : Nat) : AvxOperation .W128 → Bool
  | .movss d s => (xdst d && xsrc t stack args 4 s) || xstore stack 4 d s
  | .movsd d s => (xdst d && xsrc t stack args 8 s) || xstore stack 8 d s
  | .movaps d s | .movapd d s => xdst d && xsrc t stack args 0 s && !(s matches .mem _)
  | .movq d s => xmm d && xmm s
  | .movIn n d s => w32or64 n && xmm d && gsrcC t stack args s
  | .movOut n d s => w32or64 n && gdst d && xmm s
  | .addss d s | .subss d s | .mulss d s | .divss d s | .sqrtss d s | .minss d s | .maxss d s
  | .cvtss2sd d s | .ucomiss d s | .comiss d s => xmm d && xsrc t stack args 4 s
  | .addsd d s | .subsd d s | .mulsd d s | .divsd d s | .sqrtsd d s | .minsd d s | .maxsd d s
  | .cvtsd2ss d s | .ucomisd d s | .comisd d s => xmm d && xsrc t stack args 8 s
  | .cvtsi2ss n d s | .cvtsi2sd n d s => w32or64 n && xmm d && gsrc s
  | .cvttss2si n d s => w32or64 n && IntProfile.wr d && xsrc t stack args 4 s
  | .cvttsd2si n d s => w32or64 n && IntProfile.wr d && xsrc t stack args 8 s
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

/-- The instruction reads through an indexed address. -/
def instrIndexed : Instr → Bool
  | .regular .W64 _ (.mov _ (.regOrMem s)) => gIdx s
  | .avx .W64 .W128 o =>
    match o with
    | .movss _ s | .movsd _ s | .addss _ s | .subss _ s | .mulss _ s | .divss _ s
    | .sqrtss _ s | .minss _ s | .maxss _ s | .cvtss2sd _ s | .ucomiss _ s | .comiss _ s
    | .addsd _ s | .subsd _ s | .mulsd _ s | .divsd _ s | .sqrtsd _ s | .minsd _ s
    | .maxsd _ s | .cvtsd2ss _ s | .ucomisd _ s | .comisd _ s
    | .cvttss2si _ _ s | .cvttsd2si _ _ s => xIdx s
    | .movIn _ _ s => gIdx s
    | _ => false
  | _ => false

/-- The program reads through an indexed address somewhere in its code. -/
def indexed (p : Program) : Bool :=
  (code p).any fun
    | .instr i => instrIndexed i
    | _ => false

/-- The `float-v1` integer rows that read data: `mov` of 4 or 8 bytes into a writable register
from a constant or an indexed address, and `mov` of any width from a stack load. -/
def movLoad (t : Program) (stack args : Nat) (w : Width) (d : RegOrMem w) (a : AddrExpr) : Bool :=
  gdst d && ((w32or64 w && memOk t w.bytes a) || stackRead stack args w.bytes a)

/-- The integer store: `mov` of any width from a general-purpose register into the reservation. -/
def movStore (stack : Nat) (w : Width) (a : AddrExpr) (s : Operand w) : Bool :=
  stackWrite stack w.bytes a && (match s with | .regOrMem (.reg r) => IntProfile.rd r | _ => false)

/-- An `int-v1` row that names no tail label (so no jump goes past the last instruction). -/
def intRow (t : Program) {w : Width} (o : Operation w) : Bool :=
  IntProfile.instr (.regular .W64 w o) &&
    (Operation.usedLabels o).all fun l => (labelOffset t l).isNone

/-- An admitted general-purpose instruction: `lea` of a tail label, a load into a register, or an
`int-v1` row. -/
def regularOp (t : Program) (stack args : Nat) {w : Width} (o : Operation w) : Bool :=
  match o with
  | .lea d a => if dataLabel t a then w == .W64 && IntProfile.wr d else intRow t (.lea d a)
  | .mov d (.regOrMem (.mem a)) => movLoad t stack args w d a
  | .mov (.mem a) s => movStore stack w a s
  | o => intRow t o

/-- An admitted instruction of the code part. -/
def instr (t : Program) (stack args : Nat) : Instr → Bool
  | .regular .W64 _ o => regularOp t stack args o
  | .avx .W64 .W128 o => sseOp t stack args o
  | _ => false

/-- A directive of the code part: a label or an admitted instruction (no data). -/
def codeDirective (t : Program) (stack args : Nat) : Directive → Bool
  | .label _ => true
  | .instr i => instr t stack args i
  | .byteArray _ | .word _ _ => false

/-- The subset check, for a stack budget `stack` and `args` stack argument words (both `0` by
default: no stack access at all). -/
def admits (p : Program) (entry : Kraken.Label) (stack : Nat := 0) (args : Nat := 0) : Bool :=
  let c := code p
  let t := tail p
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((c.reverse.head?.map isRet).getD false) &&                    -- the last instruction is `ret`
  c.all (codeDirective t stack args) &&
  p.usedLabels.all (· ∈ Kraken.Program.labels p) &&               -- closed
  ((Kraken.Program.labels p).Nodup &&
    (Kraken.Program.labels p).all labelOk)                        -- printable as identifiers

end AsmExternal.FloatProfile
