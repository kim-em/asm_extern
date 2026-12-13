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
- the only memory operand is a source of an SSE row, of the form `L(%rip)`, with `L` a label of the
  tail whose access span lies inside the data block (`constOk`);
- no `int-v1` instruction refers to a tail label (so no jump goes past the last instruction);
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

/-- An xmm register, or an `n`-byte constant. -/
def xsrc (t : Program) (n : Nat) : AvxRegOrMem .W128 → Bool
  | .avx r => xmm r
  | .mem a => constOk t n a

/-- A general-purpose source of width `n`: a readable register. -/
def gsrc {n} : RegOrMem n → Bool
  | .reg r => IntProfile.rd r
  | .mem _ => false

/-- A general-purpose source of width `n`: a readable register, or an `n`-byte constant. -/
def gsrcC (t : Program) {n : Width} : RegOrMem n → Bool
  | .reg r => IntProfile.rd r
  | .mem a => constOk t n.bytes a

/-- A general-purpose destination of width `n`: a writable register (not `rsp`). -/
def gdst {n} : RegOrMem n → Bool
  | .reg r => IntProfile.wr r
  | .mem _ => false

def w32or64 (n : Width) : Bool := n == .W32 || n == .W64

/-- The admitted SSE/SSE2 scalar rows (`docs/floats.md` §5), at operation width `W128`. -/
def sseOp (t : Program) : AvxOperation .W128 → Bool
  | .movss d s => xdst d && xsrc t 4 s
  | .movsd d s => xdst d && xsrc t 8 s
  | .movaps d s | .movapd d s => xdst d && xsrc t 0 s && !(s matches .mem _)
  | .movq d s => xmm d && xmm s
  | .movIn n d s => w32or64 n && xmm d && gsrcC t s
  | .movOut n d s => w32or64 n && gdst d && xmm s
  | .addss d s | .subss d s | .mulss d s | .divss d s | .sqrtss d s | .minss d s | .maxss d s
  | .cvtss2sd d s | .ucomiss d s | .comiss d s => xmm d && xsrc t 4 s
  | .addsd d s | .subsd d s | .mulsd d s | .divsd d s | .sqrtsd d s | .minsd d s | .maxsd d s
  | .cvtsd2ss d s | .ucomisd d s | .comisd d s => xmm d && xsrc t 8 s
  | .cvtsi2ss n d s | .cvtsi2sd n d s => w32or64 n && xmm d && gsrc s
  | .cvttss2si n d s => w32or64 n && IntProfile.wr d && xsrc t 4 s
  | .cvttsd2si n d s => w32or64 n && IntProfile.wr d && xsrc t 8 s
  | _ => false

/-- An admitted instruction of the code part. -/
def instr (t : Program) : Instr → Bool
  | .regular .W64 w o => IntProfile.instr (.regular .W64 w o) &&
      (Operation.usedLabels o).all fun l => (labelOffset t l).isNone
  | .avx .W64 .W128 o => sseOp t o
  | _ => false

/-- A directive of the code part: a label or an admitted instruction (no data). -/
def codeDirective (t : Program) : Directive → Bool
  | .label _ => true
  | .instr i => instr t i
  | .byteArray _ | .word _ _ => false

def admits (p : Program) (entry : Kraken.Label) : Bool :=
  let c := code p
  let t := tail p
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((c.reverse.head?.map isRet).getD false) &&                    -- the last instruction is `ret`
  c.all (codeDirective t) &&
  p.usedLabels.all (· ∈ Kraken.Program.labels p) &&               -- closed
  ((Kraken.Program.labels p).Nodup &&
    (Kraken.Program.labels p).all labelOk)                        -- printable as identifiers

end AsmExternal.FloatProfile
