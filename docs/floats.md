<!-- Copyright (c) 2026 Lean FRO, LLC. Released under Apache 2.0 license as described in the file LICENSE. -->

# Milestone 5 design note: the float ABI (`float-v1`)

Status: design gate for milestone 5 (PLAN.md, *Process → Design gates*). It extends
`docs/soundness.md` (cited as S§n) and changes nothing there for the integer profile: `int-v1`
routines, their statement, certificate and checks are untouched. Scope: **`Float32`**.
`Float` (binary64) was designed for here (§3.3) and added in milestone 5c. Snippets marked **[elaborated]**
were type-checked against Lean `v4.37.0-rc2` and the pinned Kraken (`kim-em/kraken`
`combined/asm-external-open-premises` @ `7547a0fa4`: AeneasVerif/kraken#359, #360, #361 and the SSE scalar
branch, with hardwarefloat at `6e4f0bc`). Unmarked snippets are specifications that PR 5b implements.
Indexed loads from read-only data (§6.2) extend the profile after 5b; the pinned Kraken already
parses and models them, so they need no Kraken change.

## 1. What changes

| Area | Integer profile (S) | Float profile `float-v1` |
|---|---|---|
| Statement | `Implements` | `ImplementsFloat` (§2): xmm arguments and result, constants in the frame |
| Types | `UInt8`…`UInt64`, `Bool`, `USize` | those, plus `Float32` (C `float`) |
| Argument counters | 6 INTEGER | 6 INTEGER and 8 SSE, independent (§2.2) |
| Result | `rax` | `rax`, or the low 32 bits of `xmm0` for `Float32` |
| NaNs | — | any encoding in, exactly `0x7fc00000` out (§3) |
| Entry assumption | B1–B13 | plus B14 (MXCSR in the default mode) and B15 (no alignment checking) (§4) |
| Instructions | `int-v1` (S§6.2) | `int-v1` plus SSE/SSE2 scalar rows (§5) |
| Memory | only the `ret` slot | plus reads of the routine's own constants, placed after the code, at `L(%rip)` or at an address computed from registers (§6) |
| Certificate | `Certified` | `CertifiedFloat` (§8), profile recorded as `float-v1` |

The profile is chosen by the statement: a spec of type `Implements …` is an `int-v1` routine, one
of type `ImplementsFloat …` a `float-v1` routine. A signature with a `Float32` requires
`ImplementsFloat`; an integer-only signature may use either.

## 2. The statement [elaborated]

### 2.1 The `SysVScalar` analogue for xmm

```lean
/-- A Lean type passed in the low `width` bits of an xmm register. `decode` gives the value every
pattern denotes (total, so an argument premise is never empty); `encode` gives the one pattern a
result must have. -/
class SysVSSE (α : Type) where
  width : Nat
  decode : BitVec width → α
  encode : α → BitVec width

instance instSysVSSEFloat32 : SysVSSE Float32 :=
  ⟨32, fun b => Float32.ofBits (UInt32.ofBitVec b), fun x => x.toBits.toBitVec⟩

/-- The xmm register `v` (its low 128 bits) holds an argument denoting `x`. -/
def HoldsIn {α} [SysVSSE α] (v : BitVec 128) (x : α) : Prop :=
  SysVSSE.decode (v.setWidth (SysVSSE.width α)) = x

/-- The xmm register `v` holds exactly the encoding of the result `x`. -/
def HoldsOut {α} [SysVSSE α] (v : BitVec 128) (x : α) : Prop :=
  v.setWidth (SysVSSE.width α) = SysVSSE.encode x
```

Only the low `width` bits are read, so nothing is assumed about bits 32–127 of an argument
register, nor about bits 128 and up (the psABI passes `float` in the low 32 bits and leaves the
rest unspecified; B7′ in §4). Kraken's `MachineData.zmms` holds 512-bit registers; the statement
reads their low 128 bits (`xmmOf`).

### 2.2 Counters, result and the statement

```lean
structure ArgRegs where
  gpr : List UInt64           -- rdi, rsi, rdx, rcx, r8, r9, not yet consumed
  xmm : List (BitVec 128)     -- xmm0 … xmm7, not yet consumed

def xmmOf (t : MachineData) (r : RegMm) : BitVec 128 := (t.zmms.get512 r).setWidth 128
def entryArgs (t : MachineData) : ArgRegs :=
  ⟨argRegs t, [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7].map (xmmOf t)⟩

class SysVFnF (α : Type) where
  Spec : α → ArgRegs → MachineData → Prop

instance (priority := low) instSysVFnFRetInt [SysVScalar α] : SysVFnF α :=
  ⟨fun v _ s => Holds s.regs.rax v⟩
instance (priority := low) instSysVFnFRetSSE [SysVSSE α] : SysVFnF α :=
  ⟨fun v _ s => HoldsOut (xmmOf s .mm0) v⟩
instance instSysVFnFArgInt [SysVScalar α] [SysVFnF β] : SysVFnF (α → β) :=
  ⟨fun f a s => match a.gpr with
    | [] => False
    | r :: rs => ∀ x : α, Holds r x → SysVFnF.Spec (f x) { a with gpr := rs } s⟩
instance instSysVFnFArgSSE [SysVSSE α] [SysVFnF β] : SysVFnF (α → β) :=
  ⟨fun f a s => match a.xmm with
    | [] => False
    | v :: vs => ∀ x : α, HoldsIn v x → SysVFnF.Spec (f x) { a with xmm := vs } s⟩
```

Each argument consumes the head of its own class's list, so `f : Float32 → UInt64 → Float32 → …`
reads `xmm0`, `rdi`, `xmm1`: the psABI's independent INTEGER and SSE counters. A seventh INTEGER
or ninth SSE argument meets `[]` and makes the spec `False`; the attribute rejects such signatures
first (§7). As in S§12 check 5, the attribute does not trust instance search: it builds this
canonical instance from the declaration's type and requires the spec's instance to be defeq.

```lean
/-- The routine's read-only data at its laid-out address (§6). -/
def Consts (p : Program) [WellFormedLayout p] : Mem 64 → Prop :=
  fun m => m = (dataBytes p).At (p.toExecutable.addrOf (dataIdx p)).toBitVec

def ImplementsFloatWith [SysVFnF α] (d : Nat) (prog : Program) (entry : Kraken.Label) (f : α) :
    Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call d (Consts prog ⋆ R) ra t)
        (fun t s => SysV.Ret d (Consts prog ⋆ R) ra t s ∧ SysVFnF.Spec f (entryArgs t) s) h

def ImplementsFloat [SysVFnF α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ ImplementsFloatWith stack prog entry f
```

`dataBytes p` is the concatenation of the program's `byteArray` contents and `dataIdx p` the index
of its first data directive. Each `byteArray a` contributes `a.data.toList`, which is
`a.toList` (`FloatStep.dataBytes_eq_toList`); the definition reads the underlying array because
`ByteArray.toList` is defined by well-founded recursion, which `decide` and `whnf` do not unfold. (Until the constant-load fix it was written with
`a.toList`; the change is definitional only, and the value is the same.) Kraken's `SysV.Call`/`Ret` are reused with frame `Consts prog ⋆ R`:
the constants are owned by the call like the caller's frame, and must be unchanged on return
(they are; §6 admits no store). Everything else is S§2: every layout, every `R`, every `ra`,
`Eventually` (total correctness, demonic `undefined`), the first-return boundary (S§2.2, here
§8), the budget `stack ≤ 128` (unused by `float-v1`, which has no stores; kept for uniformity).
As in S§2, the bare `CallSpec` constrains the final state only; that every step reads only the
constants and the return slot is the certificate's first-return theorem (§6.3, §8).

The proof shape is the integer one: `ImplementsFloat.intro`, `sym => kstep`, then the frame
goals and the functional goal.

## 3. NaNs

### 3.1 The rule, against `Float32.Model`

In `v4.37.0-rc2`, `Float32` is a structure over `Float32.Model`, whose `toBits : UInt32` carries
`valid : Format.binary32.Valid toBits.toBitVec`: a NaN pattern must be exactly
`UnpackedFloat.packedNaN .binary32` (`Init/Data/Float/Model/Format/Valid.lean`). That pattern is
`packComponents .positive (-1#8) (1#23 <<< 22)`, i.e. `0x7fc00000`; `Float32.ofBits`
canonicalizes every NaN to it (`Model/Float32.lean`, `ofBits := pack (unpack …)`), and
`Float32.toBits` returns the model's bits. So, by construction:

- **In.** `decode b = Float32.ofBits b`: every NaN encoding, signalling or quiet, any sign or
  payload, denotes Lean's one NaN. The routine must be correct for all of them.
- **Out.** `encode x = x.toBits`, which is exactly `0x7fc00000` for a NaN; every other value is
  bit-exact, including the sign of zero.

[elaborated] `Float32.nan.toBits = 0x7fc00000 := by decide` (and `Float.nan.toBits =
0x7ff8000000000000 := by decide`).

The lemmas a proof uses (PR 5b, `AsmExtern/ABI/Float32Bits.lean`, all proved without native
evaluation):

```lean
def isNaNBits (b : BitVec 32) : Bool := 0x7f800000#32 < (b &&& 0x7fffffff#32)
def canon (b : BitVec 32) : BitVec 32 := if isNaNBits b then 0x7fc00000#32 else b
theorem toBits_ofBits (b : UInt32) : (Float32.ofBits b).toBits.toBitVec = canon b.toBitVec
theorem ofBits_toBits (x : Float32) : Float32.ofBits x.toBits = x
theorem canon_toBits (x : Float32) : canon x.toBits.toBitVec = x.toBits.toBitVec
```

So `HoldsIn v x ↔ x.toBits.toBitVec = canon (v.setWidth 32)`, and `HoldsOut` of a result implies
`HoldsIn` of the same register (`ofBits_toBits`): the guarantee is about Lean values, and stronger
than "any NaN" on output (PLAN.md, *NaNs*: `toBits` canonicalizes, other observers do not).

### 3.2 Consequence for routines

The proof obligation is the final bit pattern. The SSE default NaN (an invalid operation on
non-NaN operands) is `0xffc00000`, not `0x7fc00000`; arithmetic on a NaN operand returns that
operand quieted, so it propagates `0x7fc00000` only when that is the NaN it was given; and scalar
`minss`/`maxss` return the second operand unchanged when either is NaN, even a signalling one
(hardwarefloat's `X86Float.F32` rules, which the scalar rows call). Since an argument NaN may be
any encoding, a routine whose result can be NaN typically has to canonicalize it explicitly, by a
test (`ucomiss`, or integer tests on the bits) and a load of `0x7fc00000` from its constants
(§6). The `fabs` and `fmin` fixtures do (§9). This is the cost of the "out" rule, and it is
deliberate.

### 3.3 `Float` (milestone 5c)

```lean
instance instSysVSSEFloat : SysVSSE Float :=
  ⟨64, fun b => Float.ofBits (UInt64.ofBitVec b), fun x => x.toBits.toBitVec⟩
```

`Float` is C `double`, in the low 64 bits of an xmm register, with the same counters as
`Float32` (§2.2). In `v4.37.0-rc2`, `Float` is a structure over `Float.Model`, the binary64
counterpart of `Float32.Model`, so the rule is the same: any NaN encoding in, exactly
`0x7ff8000000000000` (`Float.nan.toBits`, checked by `decide` in §3.1) out.
`AsmExtern/ABI/FloatBits.lean` gives the binary64 versions of §3.1's lemmas, proved the same
way (`F64.isNaNBits`, `F64.canon`, `F64.toBits_ofBits`, `F64.ofBits_toBits`, `F64.canon_toBits`,
`F64.toBits_abs`). The `sd` rows of §5 were already admitted. The fixture is `fabs64` (§9).

### 3.4 The rule in proofs (`AsmExtern/FloatCanon.lean`)

The functional goal of a routine with a `Float32` result is `r = (f x).toBits.toBitVec`, for the
bits `r` it returns and an argument `x = Float32.ofBits b`. By `toBits_ofBits` (§3.1) the bits of
any value built from `Float32.ofBits` are `canon` of something, so a proof that works on the bits
has to show two facts about `canon` for its prototype: that its result is canonical
(`canon (g b) = g b`) and that it does not tell NaN patterns apart (`g (canon b) = g b`).
`AsmExtern.FloatCanon` reduces both to simple sufficient conditions; the statement
(`HoldsOut`, `ImplementsFloat`) is unchanged.

- **Splitting the goal.** `F32.eq_toBits_iff : r = y.toBits.toBitVec ↔ canon r = r ∧
  Float32.ofBits r = y` (`F32.holdsOut_iff` for `HoldsOut`). The first conjunct is about the
  encoding only. The second is an equation between Lean values, in which the argument appears as
  `Float32.ofBits b`, so no fact about `canon b` is needed. `F32.eq_toBits_of_eq_canon` takes the
  first in the form a routine computes it, `r = canon s`, for the bits `s` of the result before
  the routine replaces a NaN by `0x7fc00000`.
- **The encoding.** `canon r = r` holds when `r` is not a NaN pattern
  (`F32.canon_of_isNaNBits_eq_false`), when it is `0x7fc00000` (`F32.canon_nan`), or when it is
  the bits of a Lean value (`F32.canon_toBits`, `F32.canon_of_eq_toBits`):
  `F32.canon_eq_self_iff` is the exact condition. A routine's canonicalization, an integer test
  on the magnitude and a load of `0x7fc00000`, is `canon s` by `F32.ite_eq_canon` (with
  `F32.canon_eq_ite` and `F32.isNaNBits_eq_false_iff` for the test).
- **The value.** For x86's operations on the bits, the bridge's `FloatBridge.F32.ofBits_add`,
  `ofBits_sub`, `ofBits_mul`, `ofBits_div`, `ofBits_sqrt`, `ofBits_min` and `ofBits_max` (and
  their `F64` forms) are `simp` lemmas: `Float32.ofBits (X86Float.F32.add a b) = Float32.ofBits a
  + Float32.ofBits b` for all patterns `a`, `b`, NaNs included. So are `F32.ofBits_canon`,
  `F32.ofBits_ofBitVec_toBits` and `F32.ofBits_and_abs` (clearing the sign bit is
  `Float32.abs`), and `F32.ofBits_eq_ofBits_iff` says when two patterns denote the same value.
- **A prototype given on the bits.** For `fun x => Float32.ofBits (g x.toBits)`,
  `F32.toBits_ofBits_comp` (and `toBits_ofBits_comp₂` for two arguments) turns the goal into
  `g b` from the two facts above, and they follow from `F32.canon_comp_of_eq` (`g` returns the
  bits of Lean values) and `F32.comp_canon_of_eq` (`g` reads its argument only through
  `Float32.ofBits`).

The `Float` forms are the same lemmas in `AsmExtern.F64`. `tests/AsmExternTests/FloatCanon.lean`
uses them: `fadd` (`addss`, then the canonical NaN if the sum is a NaN) is proved against `x + y`
by `asm_vcgen` and one line, `fmul64` likewise for `Float`, and `fabs` (§9) again with
`asm_vcgen` and the library, against `Float32.abs` and against a prototype on the bits. Without
`ofBits_add`, the proof of `fadd` would need that `addss` turns every NaN operand into a NaN, to
show `canon (add (canon a) (canon b)) = canon (add a b)`.

## 4. MXCSR, x87 and preserved state

Kraken's `MachineData` has no MXCSR, and its SSE semantics is hardwarefloat's default environment
(round to nearest even, all exceptions masked, no FTZ, no DAZ; `X86Float.F32.add := (addWith
.nearestEven a b).1`, flags discarded). The bridge to a real call (S§3.3) gains one fact and
extends three:

| # | Fact | Source |
|---|---|---|
| B7′ | A `float` argument is in the low 32 bits of the next SSE register `xmm0`–`xmm7`, nothing is assumed about the other bits, and the INTEGER and SSE counters are independent | psABI §3.2.3 (classification SSE; register assignment). Lean's C passes `Float32` as `float` (`EmitC`: `float32 => "float"`) |
| B8′ | The caller expects `rbx, rbp, r12–r15`, `rsp`, DF, **the MXCSR control bits** and the x87 control word preserved. Every xmm/ymm/zmm register and the MXCSR status flags are caller-saved | psABI §3.2.1, *Register usage* figure ("mxcsr: SSE2 control and status word: partial" — control bits callee-saved, status bits not). No `float-v1` instruction writes MXCSR's control bits or touches x87/MMX state (§5) |
| B9′ | A `float` result is read from the low 32 bits of `xmm0` | psABI §3.2.3 |
| B14 | **At every call, MXCSR's control bits are the default**: RC = round to nearest even, all six exception masks set, FTZ = 0, DAZ = 0 (MXCSR & 0xffc0 = 0x1f80). Status flags are arbitrary | a per-call environmental assumption, like B1–B13: nothing at build time can establish the live thread's MXCSR. It is the psABI's initial state, control bits are callee-saved (B8′), and Lean's runtime and compiled code never change them. Within the supported configuration (S§3.4), `-ffast-math`/`-Ofast` (which link `crtfastmath.o`, setting FTZ/DAZ at start-up) are not in the `moreLeancArgs` allowlist and link flags must be empty, and the image check admits no foreign link inputs. User FFI that calls `fesetround` or `_mm_setcsr` is outside the guarantee, as FFI that patches code is (S§1) |
| B15 | **Alignment checking is off**: `RFLAGS.AC = 0` (or `CR0.AM = 0`) at the call, so an unaligned constant load (at `L(%rip)` or at a computed address, §6.2) does not raise `#AC` | Linux starts processes with `AC` clear and Lean's runtime never sets it. Needed because a constant need not be naturally aligned in the physical layout (§6.1), and Kraken's scalar load checks only the span and the contents. Checking natural alignment instead is a §15 backlog item |

Status flags set by ordinary arithmetic are not part of the guarantee, exactly as with Lean's own
`Float32` code. `Ret` says nothing about xmm registers or arithmetic flags, which are
caller-saved; of the flags it requires only `df = false`. The B6
fact extends to reads: the routine's section, including its constants, is mapped readable and
unchanged during the call (§6.3).

## 5. The subset `float-v1` (ISA baseline x86-64-v1)

`FloatProfile.admits p entry` is a Boolean function checked by the kernel, as S§6. It admits:

- every `int-v1` row of S§6.2, unchanged (register operands, no stores), plus two integer forms
  that read the constants: a `mov` of any width from memory into a register (8- and 16-bit
  since milestone 8, for the bytes of a borrowed object, `docs/objects.md`), and
  `leaq L(%rip), %reg` with `L` a label of the data (§6.2);
- the SSE/SSE2 scalar rows below, on `xmm0`–`xmm15` only (`AvxReg.xmm r` with `r ∈ mm0…mm15`;
  `xmm16`–`31` need EVEX), always as `Instr.avx .W64 .W128 op` (64-bit addressing, operation
  width `W128`);
- `byteArray` directives after the last instruction (§6);
- the same shape rules: the entry label first, the last *instruction* `ret`, closed, unique
  printable labels, no jump to a label after the last instruction.

| Kraken constructor | Verdict | Operands |
|---|---|---|
| `movss`, `movsd` | admitted | xmm ← xmm; xmm ← constant (§6). No store form |
| `mov` (`movb`, `movw`, `movl`, `movq`) | admitted | GPR ← constant (§6.2), destination other than `rsp`/`esp`. The register forms are `int-v1`'s |
| `lea` (`leaq`) | admitted | GPR ← `L(%rip)` with `L` a data label (§6.2), destination other than `rsp`. The other forms are `int-v1`'s |
| `movaps`, `movapd` | admitted | xmm ← xmm only (the memory forms check 16-byte alignment) |
| `movq` (xmm, xmm) | admitted | xmm ← xmm (zeroes bits 64–127) |
| `movIn n` (`movd`/`movq` to xmm) | admitted | `n ∈ {W32, W64}`; GPR source, or a constant (§6) |
| `movOut n` (`movd`/`movq` from xmm) | admitted | `n ∈ {W32, W64}`; GPR destination other than `rsp`/`esp`. No store form |
| `addss`, `subss`, `mulss`, `divss`, `sqrtss`, `minss`, `maxss` and the `sd` forms | admitted | xmm ← xmm or constant |
| `cvtss2sd`, `cvtsd2ss` | admitted | xmm ← xmm or constant (a constant span has the *source* width: 4 bytes for `cvtss2sd`, 8 for `cvtsd2ss`) |
| `ucomiss`, `comiss`, `ucomisd`, `comisd` | admitted | xmm, xmm or constant. Write ZF, PF, CF; clear OF, SF, AF |
| `cvtsi2ss n`, `cvtsi2sd n` | admitted | `n ∈ {W32, W64}`, GPR source |
| `cvttss2si n`, `cvttsd2si n` | admitted | `n ∈ {W32, W64}`, xmm or constant source, GPR destination other than `rsp`/`esp` |
| every other `AvxOperation` | rejected | packed arithmetic, VEX/EVEX forms (`vmov*`, `vzeroupper`, …), SHA: outside the profile or outside x86-64-v1 |

A "constant" source is either memory operand of §6.2: `L(%rip)` or an indexed address.
The integer ALU rows (`add`, `and`, `cmp`, …) keep register and immediate sources only.

Not in the pinned Kraken, so not expressible: SSE bitwise (`andps`, `xorps`, …: Kraken's
`x64-sse-bitwise` branch, not pinned), rounding (`roundss`, SSE4.1), `ldmxcsr`/`stmxcsr`, any
x87 or MMX instruction. So, syntactically, no admitted instruction writes MXCSR's control bits
or touches x87/MMX state. Arithmetic rows (`divss`, `sqrtss`, the conversions, …) do set MXCSR's
status flags, which are caller-saved (B8′) and not part of the guarantee (§4). All rows are SSE
or SSE2, in x86-64-v1.

**Semantics as Kraken states them** (`Kraken/X64/Semantics.lean`, SSE branch): legacy SSE writes
keep bits 128 and up (`setAvxLegacyReg`); scalar operations replace the low 32 or 64 bits and keep
the rest of the low 128 (`sseScalar`), except `movss`/`movsd` from memory and `movIn` from either
a register or memory, which zero bits `n`–127, and `movq` xmm,xmm, which zeroes bits 64–127. Each admitted row gets a citation to the
Intel SDM and AMD APM in the implementation PR, unverified at first, as `int-v1`'s were (S§6.2);
their verification is a §15 backlog item.

**Edge cases fixed by the encoding, not by the profile.** `cvtsi2ss` keeps bits 32–127 of its
destination (a false dependency, not a semantic issue). `minss`/`maxss` return the second operand
when either is NaN or both are zero; the semantics models this exactly (`X86Float.F32.min`), so a
proof has to handle it.

## 6. Constants after the code

### 6.1 Shape

An admitted program is `entry: …instructions and labels… ret` followed by a tail of labels and
`byteArray` directives only, and no `word` directive anywhere. So the data is one contiguous
block starting right after the last instruction, which is what `Consts` describes (`dataIdx` is
the first data directive; labels between data directives occupy no bytes). Kraken treats
reaching a non-empty data directive as `unimplemented` (`False` in `Effects.All`), and the shape
rules keep control from reaching it (no jump to a tail label; the last instruction is `ret`).

### 6.2 Memory operands: constants and indexed loads

A memory operand is admitted only in a source position of the rows marked "constant" in §5
(the SSE rows, `movIn`, `cvtt*2si`, and the integer `mov` from memory), in one of two forms.

**A constant, `L(%rip)`**, in the RIP-relative form Kraken's parser gives:

```lean
AddrExpr.mk (some .rip) none (.sub (.label L) .after_current_instruction)
```

whose address is `p.upper + (L − p.upper) = L` (`AddrExpr.interp`, `ConstExpr.interp!`). `L`
must be a label of the tail, and the access span `[L, L + n)` (`n` the operand's byte width, 4 or
8) must lie inside the data block: `offset(L) + n ≤ (dataBytes p).length`, where `offset(L)` is
the number of data bytes before `L` in the tail.

**An indexed load, `disp(%base)` or `disp(%base,%index,scale)`**, for lookup tables and, later,
reads of borrowed arrays (milestone 8):

```lean
AddrExpr.mk (some (.reg base)) idx (.int64 disp)   -- idx : Option (Reg64 × Width)
```

with `base` and `index` 64-bit general registers other than `rsp`, any scale of 1, 2, 4 or 8, and
`disp` a sign-extended 32-bit integer (no label). Its address is
`base + index * scale + disp` modulo 2^64. The rule on the operand is syntactic only: no absolute
address (a base register is required), no `%rip`-relative form other than `L(%rip)`, no label in
the displacement, so no reference to a code label. That the access lies inside the data block is
not checked by the profile: it is a proof obligation (§6.3), the bounds goal of the load, which
the proof discharges from what it knows about the registers (for a table, typically an `and` that
masks the index).

**The address of a constant, `leaq L(%rip), %reg`**, with `L` a label of the tail and the
destination any 64-bit register other than `rsp`, gives a base register for an indexed load. It
reads nothing. A `lea` of a code label is still rejected (`int-v1` rejects every RIP-relative
`lea`).

No memory operand is a destination, so there are no stores, and `rsp` is still written only by
`ret`. Labels outside the program are still rejected (closedness, S§4).

### 6.3 The access rule (extends S§7)

S§7 forbids every data request before the first `ret`. `float-v1` allows reads within the
constants:

```lean
/-- `Safe` (S§7) with reads allowed in `ok` spans; writes and `nonmem_*` are still forbidden. -/
def SafeR (ok : Std.Rco Kraken.AddressBound → Prop) (P : MachineState → Prop) : Effects → Prop
  | .done st => P st
  | .require_read_access sp k => ok sp ∧ SafeR ok P (k ())
  | .require_write_access _ _ | .nonmem_load .. | .nonmem_store .. => False
  | .require_exec_access _ k => SafeR ok P (k ())
  | .undefined k => ∀ v, SafeR ok P (k v)
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True
```

with `ok sp` = every address of `sp` is a constant byte (so a span that `require_access` splits
at 2^64 is covered piecewise). Per row, `StepOK` becomes `StepOKA`, under the invariant of S§7
(`rsp` and `dmem` are their entry values) plus: `dmem` contains `Consts prog`. A constant load then
issues one read of `[L, L + n)`, inside the block, which `Mem.loadInt` satisfies from the
precondition (no `nonmem_load`), and keeps `rsp` and `dmem`. The `int-v1` rows' lemmas are reused
unchanged (`Safe` implies `SafeR`). The first-return theorem (S§7, `firstReturn`) is restated
over `SafeR` and proved by the same induction (§8), with one change to the successor relation:
S§7's `Next` allows a successor at every label in `usedLabels`, and Kraken's `usedLabels` of an
SSE row includes its constant's label, which leads to data, not to an instruction. The float
relation keeps every reference for closedness but takes jump successors only from the
control-transfer labels (`jcc`, `jrcxz`, `jmp`), and gives the SSE rows fall-through only.

**Indexed loads.** An indexed load's address depends on the registers, so its row lemma cannot
place it inside the constants. Instead the step's premise does: a proof of `ImplementsFloat`
shows `Effects.All` of every step, and `Effects.All` is `False` at `nonmem_load`, which Kraken
issues when a byte of the span is not in data memory. So every byte an indexed load reads is a
byte of the memory at entry (memory is unchanged before the first `ret`). The rule is

```lean
def ReadOK (base : BitVec 64) (n : Nat) (G : Prop) (m : Mem 64) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  InConsts base n sp ∨ (G ∧ InMem m sp)
```

with `G := indexed p = true` (the program has an indexed load) and `m` the entry memory. A
program without one keeps the constants-only rule, unchanged. The first-return theorem
(`CertifiedFloat.firstReturn`) is stated with `ReadOK`, and its proof takes the `Effects.All`
premise of each step from the spec.

What this gives depends on the frame. `ImplementsFloat` quantifies over every frame `R`; with the
empty frame (`R = emp`), the entry memory is exactly the call's footprint (the reservation, the
return slot and the constants), so every read of a proved routine lies in the footprint, and the
bounds goal of each load is exactly the statement that the load reads inside the constants (the
proof cannot use any other memory). For a frame with more memory, the theorem by itself says
only that each read is of memory that exists. That a run in a larger memory reads what the run in
the footprint reads is `CertifiedFloat.firstReturn_frame` (milestone 8, `docs/objects.md` §4): the
run from the footprint state with any memory added reads only through the footprint run's spans.
So the reads of an indexed load stay inside the constants for every frame.

The step lemma a proof uses is `FloatStep.load_consts`: if memory holds the constants `bs` at
`base`, a `w`-byte load at `addr` with `(addr - base).toNat + w.bytes ≤ bs.length` reads
`(bs.drop (addr - base).toNat).take w.bytes`. `asm_vcgen` applies it at each load and leaves the
inequality, with the address normalized to the registers it is computed from, as a goal tagged
`bound` when `omega` does not close it.

**Stepping a constant load by hand.** An SSE arithmetic row with a constant operand (`mulsd
L(%rip), %xmm0`) is a load inside the row's semantics, at which `kstep` applies Kraken's
`load_sep` and leaves its premises `h_mem` (the bytes at `L`, framed) and `h_len` (their number).
The constants are framed with `consts_frame` (or `tail_slice`) and the bytes at `L` taken with
`consts_slice`, `slice_length` giving `h_len`; the address `kstep` leaves is `L` after
`simp only [BitVec.setWidth_eq, ofInt_int64]`, `asm_vcgen_norm` and `rw [rip_base]`. The proof
then continues with `kstep`, or with any tactic: `tests/AsmExternTests/ConstLoads.lean` is the
worked example. Two things keep this at default `maxHeartbeats` and `maxRecDepth`:

- `kstep` normalizes the main goal before it returns with open premises (the pinned Kraken
  branch). Before, the goal was left as `Effects.All post (require_access … addr …)`, and any term
  elaborated against it (`exact`, `refine e`, `sorry`) put it in weak head normal form at default
  transparency for implicit lambdas: `whnf` unfolds `Effects.All` and `require_access` and
  tries to decide `addr.toNat + n ≤ 2^64`, which evaluates `addrOf` over
  `Layout.apply prog L.toLayout` (every directive's size, again for each occurrence of an
  address, with `Nat` arithmetic unfolded in unary because the layout is a variable) before it
  gets stuck on the layout. That ran out of heartbeats or recursion depth.
- `dataBytes` reads `a.data.toList` (§2.2), so `decide` evaluates `admits`, `dataSize` and
  `(dataBytes p).length`, and `dataBytes p` is the literal byte list by `rfl`
  (`dataBytes_eq_data`).

### 6.4 The emitter, the object check and the image check (extend S§9)

- **Emitter.** After the code, each tail label `.LS_k:` and each `byteArray` as `.byte b₁, …`
  (decimal), in order, before `.LS_end:`. A constant operand is printed `.LS_k(%rip)`, an
  indexed one as written (`disp(%base,%index,scale)`), and `leaq L(%rip)` as `leaq .LS_k(%rip)`.
  Still one section `.text.S`, so the data is inside `[S, S + size)`, and `.size` covers it.
- **Object check.** `as` resolves `.LS_k(%rip)` in the same section with no relocation [observed:
  `movss .Lf_1(%rip), %xmm1` → `f3 0f 10 0d 36 00 00 00`, `llvm-readobj -r` empty]; the
  "no relocations" rule stands. Decoding: `llvm-objdump` decodes the whole section, data
  included, as instructions; the check takes exactly the first `m` decoded instructions (`m` =
  the literal's instruction count), requires them to end at the code length `c`, and requires the
  section's bytes `[c, size)` (from `llvm-readobj --section-data`, not from the decoder) to equal
  `dataBytes` byte for byte. The physical layout gives the tail labels their addresses. A
  RIP-relative operand is compared by target: LLVM prints `disp(%rip)` with `disp` relative to the
  next instruction; the canonical form is the absolute section offset `next + disp`, which must be
  the layout address of `L`; so is the operand of `leaq L(%rip), %reg`. An indexed operand is
  compared exactly: base, index, scale and displacement (LLVM prints the displacement in decimal
  with `--no-print-imm-hex`, omits a zero displacement and a scale of 1). An integer `mov` from
  memory is its own canonical instruction (`NInstr.load`), with the integer prefix rule (REX.W
  exactly for 64 bits; no `66`, `67` or segment prefix). (This is the S§9.2 representation,
  extended by these operand kinds.)
  **Encodings.** S§9.2's prefix rule (`checkEncoding`) admits `66` only for a 16-bit integer
  operation and no `f2`/`f3`. Each SSE row gets its own rule: exactly its mandatory prefix (`f3`
  for `ss` rows, `cvtsi2ss`, `cvttss2si` and `movq` xmm ← xmm/m64; `f2` for the `sd` rows; `66`
  for `movapd`, `movd`/`movq` with a GPR, `ucomisd`, `comisd`; none for `movaps`, `ucomiss`,
  `comiss`), then at most one REX directly before the `0f` opcode, with `W` set exactly when a GPR
  operand is 64 bits wide. Address-size and segment overrides stay rejected, and VEX/EVEX forms
  decode as `v…` mnemonics, which the parser rejects. LLVM prints a lane comment
  (`# xmm1 = mem[0],zero,zero,zero`) and, for a RIP-relative operand, a separate `# 0x… <S+0x…>`
  line; the parser attaches both to their instruction, checks the target line against
  `next + disp`, and counts instructions after that.
- **Image check.** Unchanged in substance: the routine's bytes, now code and data, must equal the
  evidence bytes, lie inside one `PT_LOAD` with `PF_X` and not `PF_W`, and no loader write may
  overlap them. New: the segment must also have `PF_R`. The image check does not receive the
  program, so this is required of every routine, of either profile (a text segment is `R E` in
  every default link).
- **Replay.** The replay accepts a certificate stating `CertifiedFloat` as well as `Certified`.
  (The pinned Kraken imports hardwarefloat's `X86Float` modules, so the replay base includes the
  pinned `x86float` build directory, checked like Kraken's; this is part of the dependency bump,
  #20, since it affects integer replay too.)

### 6.5 Writing constants

Kraken's textual grammar parses `.short`/`.long`/`.quad` as the `word` directive, which the profile
rejects, and `include_asm` rejects `.byte`. In `float-v1` constants are written in Lean: the
program is the `include_asm`/`asm` code followed by `[.label "LC", .byteArray ⟨#[0, 0, 192,
127]⟩]` (the freeze reifies `byteArray`). Accepting `.byte` in `include_asm` is a §15 backlog
item. Write the tail with its type, `code ++ ([.label "LC", …] : Program)`: without it, the
elaboration of `++` unfolds the parsed program while it unifies the types of the two lists, which
raises the memory of the file that defines it.

### 6.6 Loads from the constants in a proof

- With `asm_vcgen`, on an `ImplementsFloat` goal, or on a `Block` goal whose precondition has
  `(Consts p ⋆ R) s.dmem`, loads from the constants are automatic. A region with many loads is
  best proved as a block (`AsmExtern/Block.lean`) and used with `asm_vcgen using`.
- By hand, the steps are those of "Stepping a constant load by hand" (§6.2). From a precondition
  `(Consts p ⋆ R) m` rather than an `ImplementsFloat` goal, `FloatStep.consts_at_code` puts the
  constants at their address in place of `consts_frame`. `FloatStep.dataSize_eq_data` rewrites
  the data size to a literal.

## 7. Signature, reader and prototype

| Lean type | C type | LCNF pure / impure type | Class | Canonical instance |
|---|---|---|---|---|
| `Float32` | `float` | `Float32` / `Float32` | SSE | `instSysVSSEFloat32` |
| `Float` (milestone 5c) | `double` | `Float` / `Float` | SSE | `instSysVSSEFloat` |

- **Attribute (S§12).** Check 1 accepts `ImplementsFloat prog entry f stack` too, and selects the
  profile from it. Check 5 counts INTEGER (≤ 6) and SSE (≤ 8) parameters separately, arity ≥ 1,
  and builds the canonical `SysVFnF` instance (`instSysVFnFArgSSE`/`…ArgInt`/`…RetSSE`/
  `…RetInt` with the `SysVScalar`/`SysVSSE` instances of the table). A `Float32` with `Implements`
  is an error naming `ImplementsFloat`. Checks 8–9 use `FloatProfile.admits` and the float
  layout (§8).
- **Manifest (S§8.1).** `profile: "float-v1"`; the data is part of `program` (the `byteArray`
  directives, leaves `{"u8": "n"}`, the reification grammar's `BA`, S§5.2); `constants` stays
  `[]` (the field is redundant and is dropped in the next schema version); `version` stays 1, as
  the meaning of no existing field changes, and a reader that does not know `float-v1` rejects
  the profile.
- **Reader (S§8.3).** Rebuilds `@CertifiedFloat α inst lit elit (.const X []) n` for
  `float-v1` and compares it with the certificate's type; the rest of the correspondence, the
  axiom walk and the prototype checks are unchanged. Final signatures map `Float32 ↦ Float32`.
- **Prototype (S§10 parts 2–3, S§9.3).** `float` in the C text, e.g.
  `float asm_extern_M_fmin(float, float);`, compared verbatim in the module's C file and every
  caller's.

## 8. Certificate, layout and non-vacuity

```lean
structure CertifiedFloat [SysVFnF α] (lit : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat) : Prop where
  implements : ImplementsFloat lit entry f stack
  subset : FloatProfile.admits lit entry = true
  layout : floatLayoutOk lit = true
```

`floatLayoutOk lit` is S§4's `layoutOk` with byte data allowed: no `word` directive (Kraken
lays one out at its declared size, which `dataBytes` does not count, so without this clause a
program `[.label "f", .word (2^64) _]` would satisfy `ImplementsFloat` vacuously, having no
`WellFormedLayout`), `length + |dataBytes| < 2^32`, and unique labels. From it, the attribute's `mkFloatLayout` builds a `WellFormedLayout` whose start is
chosen so that the data block begins at `2^32` (unit-size instructions): S§4's
`size_unitLayout_le` becomes `size ≤ length + |dataBytes|`.

**Non-vacuity** (S§3.2):

```lean
theorem ImplementsFloat.exists_run [SysVFnF α] {prog entry} {f : α} {d}
    (h : ImplementsFloat prog entry f d) (hl : floatLayoutOk prog = true) (ra : Int64) :
    ∃ (_ : WellFormedLayout prog) (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData),
      SysV.Call d (Consts prog ⋆ emp) ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret d (Consts prog ⋆ emp) ra t st.data ∧
          SysVFnF.Spec f (entryArgs t) st.data)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩
```

Proof: in the layout of `mkFloatLayout`, take `rsp = 2^32 − 8` and put
`zeros d ++ bytes(ra) ++ dataBytes` at `rsp − d` as one list. `Mem.At_append_sep` (twice) splits it
into `Reserve d rsp ⋆ RetCell ra rsp ⋆ Consts prog`, exactly as S§3.1 splits the first two. An
SSE argument premise is never empty, since `decode` is total; an integer one can be (no `Bool`
satisfies `Holds 2 x`), as in S§3.2, and the witness state chooses valid integer registers.
`CertifiedFloat.exists_run` and `CertifiedFloat.firstReturn` (the S§7 first-return theorem over
`SafeR`, with `ra` outside `[S, S + size)`, data included) are the certificate's corollaries.

## 9. Fixtures, and what milestone 5 adds to S§13

Accepted, proved, object- and image-checked, replayed (`tests/AsmExternTests/Float*.lean`):

| Fixture | Program | Proof uses |
|---|---|---|
| `fabs : Float32 → Float32 := Float32.abs` | `movd %xmm0,%eax; andl $0x7fffffff,%eax; cmpl $0x7f800000,%eax; jbe .Ldone; movl $0x7fc00000,%eax; .Ldone: movd %eax,%xmm0; ret` | `toBits_abs` |
| `fmin : Float32 → Float32 → Float32 := Float32.minimum` | integer NaN tests, an order key per operand, `cmova`; a NaN result is `movss .LC(%rip), %xmm0` from a constant `0x7fc00000` | `toBits_minimum` |
| `fminOne : Float32 → Float32 := (Float32.minimum · (Float32.ofBits 0x3f800000))` | `movss .LC1(%rip), %xmm1`, then as `fmin` | the same, and a constant load into an SSE register |
| `pick : UInt32 → Float32`, entry `i &&& 3` of a 4-entry `Float32` table | `andl $3,%edi; leaq .LT(%rip),%rax; movss (%rax,%rdi,4),%xmm0; ret` | `asm_vcgen` (the bounds goal closed by `omega`), then a case split on the masked index |
| `nib : UInt32 → UInt32`, entry `i &&& 3` of a `UInt32` table after a 4-byte prefix | `andl $3,%edi; leaq .LT(%rip),%rcx; movl 4(%rcx,%rdi,4),%eax; ret` | the same, with an integer load and a displacement |
| `one : Float32 → Float32`, the constant `1.0` | `movss .LC1(%rip),%xmm0; ret` | `asm_vcgen`, then `decide` |
| `fabs64 : Float → Float := Float.abs` (milestone 5c, `Float64.lean`) | as `fabs`, in 64 bits: `movq`, `movabsq` masks, `cmpq`, `jbe` | `F64.toBits_abs` |
| `fadd : Float32 → Float32 → Float32 := (· + ·)` (`FloatCanon.lean`) | `addss %xmm1,%xmm0`, then as `fabs`: the canonical NaN if the sum is a NaN | `asm_vcgen`, `F32.eq_toBits_of_eq_canon`, `F32.ite_eq_canon`, `FloatBridge.F32.ofBits_add` (§3.4) |
| `fmul64 : Float → Float → Float := (· * ·)` (`FloatCanon.lean`) | `mulsd %xmm1,%xmm0`, then as `fabs64` | the same, for `Float` |

The table fixtures are in `tests/AsmExternTests/FloatTable.lean`; the test executable checks
them on every index, and on indices with high bits set.

Raw NaNs: a C harness (`tests/floats/rawnan.c`), linked with the module's object-checked
aggregate, copies signalling and quiet NaNs of both signs and several payloads into the argument
registers (as `float`s built from bits), and checks that the returned bits are exactly
`0x7fc00000` for every NaN result and bit-exact otherwise; since milestone 5c, the same for
`fabs64` with `double`s and `0x7ff8000000000000`, and for `fadd` and `fmul64` against the
hardware's sum and product with a NaN result replaced by the canonical NaN. The Lean runtime cannot do this test:
compiled `Float32.ofBits` already replaces every NaN by a quiet NaN, and compiled `toBits`
returns `0x7fc00000` for any NaN, so the image-checked test executable checks values only
(results against the prototypes, on ordinary values and on NaN).

Rejections (`#guard_msgs` in `tests/AsmExternTests/FloatSubset.lean`, and the object-check
unit cases in `tests/AsmExternTests/ObjCheck.lean`):

| Check | Fixture |
|---|---|
| store | `movss %xmm0, .LC(%rip)`; `movd %xmm0, (%rdi)` |
| load outside the constants | `.LC(%rip)` with `.LC` a code label; a 4-byte load at the last 2 data bytes; `movss (%rsp), %xmm0` (`rsp` as a base); an absolute address `16(,%rcx,4)`; a label displacement `.LC(%rax,%rcx,4)`; `%rip` with an index; `leaq f(%rip)` of a code label; `leal` of a data label. An indexed load such as `movss (%rdi), %xmm0` is admitted, and unprovable unless the proof bounds `rdi`: `FloatTable.lean` has an unmasked index whose bounds goal `asm_vcgen` leaves, with `omega`'s counterexample |
| other memory forms | `movl %eax, (%r10,%rcx,4)` (store); `addq (%r10,%rcx,8), %rax` (an ALU memory source); `movq (%rax), %rsp` |
| constants not after the code | a `byteArray` before the last instruction; a jump to a tail label |
| other vector instructions | `addps`, `vmovdqu`; `xmm16` |
| signature | 7 integer arguments (`Errors.lean`). `Float32` with `Implements` and a ninth `Float32` argument are refused by the attribute too, but a spec of either kind cannot be proved with the canonical instances (there is no `SysVScalar Float32`, and a ninth SSE argument makes `Spec` `False`), so they have no fixture |
| object check | a constant byte changed in the source; constants one byte short or long; a RIP target at the wrong constant; extra REX.W, `66`, `3e` or `67` prefixes on SSE rows; the alternative `66 0f d6` `movq` encoding; for indexed loads, a different displacement, scale or index register, a `leaq` to the wrong label, and `67`, REX.W and segment prefixes on `movss` and `movl`. Accepted: SSE rows with and without constants (LLVM's lane comments); every indexed form (no displacement, scale 1, negative and 32-bit displacements, `r8`–`r15`); an integer table; `leaq` of a label at the end of empty data |
| image check | covered by the existing checks: the compared byte range is the whole routine, constants included, so a constant byte patched after linking fails like a code byte. No float-specific fixture |

## 10. Trusted-base changes (S§14)

| Row | After milestone 5 |
|---|---|
| MXCSR in the default mode | **an explicit per-call assumption** (B14), with B8′ for preservation; syntactically no MXCSR or x87/MMX instruction in `float-v1` |
| No alignment checking | **an explicit per-call assumption** (B15) |
| A real call meets `SysV.Call` | B1–B15 with B7′, B8′, B9′; for constants, B6 extended to reads |
| Indexed loads | the result and the absence of faults do not depend on the frame: a real call meets `SysV.Call` with `R` the rest of the process's readable memory, and every read is of a byte of that memory (§6.3). That the reads stay inside the constants is proved for the empty frame, and carried to every larger memory by `CertifiedFloat.firstReturn_frame` (milestone 8, `docs/objects.md` §4) |
| The assembler, linker and loader place code and constants as laid out | constants in `.text.S` after the code; object check compares the data bytes; image check covers them and requires `PF_R` |
| Kraken's x86-64 semantics | now including the SSE scalar rows and hardwarefloat's binary32/binary64 specification (fuzzed against hardware in hardwarefloat; our differential tests) |
| LLVM's decoder and the ISA documentation agree with hardware | the `float-v1` rows' citations (§5) |

## 11. Backlog

Hardening ideas that milestone 5 does not chase are recorded in S§15 (*Milestone-5 backlog*).

## 12. Splitting the implementation

- **5a.** This note.
- **5b.** Everything above: `ABI/Float.lean`, `ABI/Float32Bits.lean`, `FloatProfile`
  (subset, access rows, first return), `CertifiedFloat` and the layout, the attribute and freeze
  changes, the emitter, object check, reader, image check and replay, the fixtures of §9, the README
  trusted-base table, STATUS. The dependency bump (Kraken at `combined/asm-external`) is its
  own PR (#20).

## 13. The bridge to `Float32.Model` and `Float.Model` (milestone 6)

Kraken's scalar SSE rows compute with hardwarefloat's `X86Float.F32` and `X86Float.F64`
(`Kraken/X64/Semantics.lean`); Lean's `Float32` and `Float` are specified by `Float32.Model`
and `Float.Model` in core. `AsmExtern/FloatBridge` proves, for each row of §5 whose Lean
counterpart has a model, how the two results relate. A routine proof can then reason about the
machine's result in terms of Lean's operation instead of the bit-level rounding algorithm.

The proofs are generic over a core `Float.Model.Format` with at least two mantissa bits
(`FloatBridge/Ops.lean`, `Div.lean`, `Sqrt.lean`, `Cmp.lean`, `Conv.lean`, through
hardwarefloat's integer reference implementation `X86Float.Ref` and its proofs `Ref.*_eq_spec`),
and are instantiated for binary32 (`FloatBridge/Float32.lean`) and binary64
(`FloatBridge/Float64.lean`). They use no native evaluation and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and they do not depend on Mathlib.

**Reading the statements.** All theorems are in the namespace `AsmExtern.FloatBridge`, with
`a b : BitVec 32` and `Float32.ofBits (.ofBitVec a)` written `⟦a⟧` here. Since `Float32.ofBits`
maps every NaN encoding to Lean's one NaN (§3.1), an equation `⟦F32.add a b⟧ = ⟦a⟧ + ⟦b⟧` says that
the bits agree, except that where x86 produces a NaN (with whatever sign and payload: the operand
quieted, or the default NaN `0xffc00000`) Lean's result is the canonical NaN `0x7fc00000`. The
`toBits_*` forms say the same on bits: `(x + y).toBits.toBitVec = canon (F32.add x.toBits.toBitVec
y.toBits.toBitVec)`, with `canon` from §3.1. The binary64 table is the same with `F64`, `Float`,
the `sd` instructions, `Int32.toFloat`/`Int64.toFloat` and the canonical NaN
`0x7ff8000000000000`.

| Instruction | Lean | Kraken (`X86Float`) | Theorems | What is proved |
|---|---|---|---|---|
| `addss` | `x + y` | `F32.add` | `F32.ofBits_add`, `F32.toBits_add` | equal modulo the NaN encoding |
| `subss` | `x - y` | `F32.sub` | `F32.ofBits_sub`, `F32.toBits_sub` | equal modulo the NaN encoding |
| `mulss` | `x * y` | `F32.mul` | `F32.ofBits_mul`, `F32.toBits_mul` | equal modulo the NaN encoding |
| `divss` | `x / y` | `F32.div` | `F32.ofBits_div`, `F32.toBits_div` | equal modulo the NaN encoding |
| `sqrtss` | `x.sqrt` | `F32.sqrt` | `F32.ofBits_sqrt`, `F32.toBits_sqrt` | equal modulo the NaN encoding |
| `ucomiss`, `comiss` | `<`, `≤`, `==`, `isNaN` | `F32.cmp` | `F32.lt_iff`, `F32.le_iff`, `F32.beq_iff`, `F32.cmp_unordered_iff` | `⟦a⟧ < ⟦b⟧ ↔ F32.cmp a b = .lt`; `⟦a⟧ ≤ ⟦b⟧ ↔` `.lt` or `.eq`; `(⟦a⟧ == ⟦b⟧) = true ↔ .eq`; `.unordered ↔` either is a NaN |
| `ucomiss`, `comiss` (flags) | the same | `F32.cmpRflags` | `F32.cmpRflags_eq` | the RFLAGS value (`0x45` unordered, `0x01` below, `0x40` equal, `0` above) in terms of `isNaN`, `<` and `==` |
| `minss` | `if x < y then x else y` | `F32.min` | `F32.ofBits_min` | equal modulo the NaN encoding |
| `maxss` | `if y < x then x else y` | `F32.max` | `F32.ofBits_max` | equal modulo the NaN encoding |
| `cvtsi2ss` (32-bit source) | `Int32.toFloat32` | `F32.ofInt32` | `F32.toBits_int32ToFloat32` | bit-exact |
| `cvtsi2ss` (64-bit source) | `Int64.toFloat32` | `F32.ofInt64` | `F32.toBits_int64ToFloat32` | bit-exact |
| `cvttss2si` (32-bit destination) | `Float32.toInt32` | `F32.cvtt32` | `F32.toInt32_ofBits`, `F32.toInt32_ofBits_of_none` | in range (`Spec.toInt? = some t`): both are `t` (truncation toward zero), bit-exact. Otherwise x86 gives `0x80000000` and Lean gives `0` for a NaN, `Int32.minValue` (the same bits) for a negative input and `Int32.maxValue` for a positive one |
| `cvttss2si` (64-bit destination) | `Float32.toInt64` | `F32.cvtt64` | `F32.toInt64_ofBits`, `F32.toInt64_ofBits_of_none` | the same at 64 bits, with `0x8000000000000000` |

**Where they differ.**

- *NaN encodings.* As above: Lean has one NaN, x86 propagates the first NaN operand quieted, or
  produces `0xffc00000`. A routine whose result can be NaN canonicalizes it (§3.2).
- *`minss`/`maxss` against `Float32.minimum`/`maximum`.* Lean's `Float32.minimum` and `maximum`
  are IEEE 754-2019 `minimum`/`maximum`: NaN if either operand is NaN, and `-0 < +0`. x86 returns
  the second operand when either is NaN or when both are zeros (of either sign). The bridge states
  x86's rule in Lean's terms (`F32.ofBits_min`, `F32.ofBits_max`); it does not state the
  comparison with `minimum`/`maximum` as a theorem.
- *Truncation out of range.* See the `cvttss2si` rows: x86's integer indefinite value is
  Lean's saturated value for a negative input only.

**Not bridged.**

- `cvtss2sd`, `cvtsd2ss`: Lean's `Float32.toFloat` and `Float.toFloat32` are `opaque` in core
  (no model), so there is nothing to prove them equal to.
- Fused multiply-add: not in `float-v1` (x86-64-v1 has no FMA), although `Float32.fma` has a model.

The `Float32.toInt32`, `Int32.toFloat32` and similar conversions are defined in core by their
models but in a `public section` without `@[expose]`, so their bodies are not visible to an
importing module; `FloatBridge/Float32.lean` and `Float64.lean` read them with
`import all Init.Data.SInt.Float32` (resp. `Init.Data.SInt.Float`).

### 13.1 Over the reals

The package `floatreal/` (library `FloatReal`) states the operations of the table over `ℝ`, with
`MathlibFloat`'s `Float32.toReal`, `Float32.IsFinite` and `Real.toNearestFloat32` (round to nearest,
ties to even, overflowing to `±∞`), and their binary64 counterparts `Float.toReal`,
`Float.IsFinite` and `Real.toNearestFloat`. It requires both `asm_extern` (for the bridge and
hardwarefloat) and `asm_extern_mathlib` (for `MathlibFloat` and Mathlib); `asm_extern` does not
depend on Mathlib, and `MathlibFloat` depends on Mathlib only. Its declarations use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound` (`floatreal/scripts/Axioms.lean`, run in CI).

**The rounding.** `AsmExtern.FloatReal.toNat_encode_round`: for every core format `F` with at
least two trailing significand bits and every rational `q`, the encoding of hardwarefloat's
`round (x86 F) .nearestEven q` is `Real.toNearest F (q : ℝ)`. Both are characterized as the
nearest representable value, with ties to even and overflow at the same threshold
(`X86Float.round_nearestEven_spec` and `Real.toNearestAbs_eq_of_forall`, the latter in
`MathlibFloat`). The square root, which hardwarefloat computes by an integer square root at the
quantum of the result's binade, is `Real.toNearest F (√x)` (`toNat_sqrtPos`). The generic
statements for `Spec.add`, `Spec.sub`, `Spec.mul`, `Spec.div`, `Spec.sqrt`, `Spec.ofInt` and
`Spec.toInt?` are in `FloatReal/Ops.lean`; `FloatReal/Float32.lean` and `Float64.lean` instantiate
them for Lean's types (through the bridge of the table above) and for `X86Float.F32`/`F64`.

**Reading the statements.** The theorems are in the namespace `AsmExtern.FloatReal`, with
`x y : Float32` finite (`hx : x.IsFinite`, `hy : y.IsFinite`) and `r ↦ r.toNearestFloat32`
written `rnd`. Each Lean statement `x + y = rnd (x.toReal + y.toReal)` is an equality of
`Float32`s, so the result is `±∞` exactly when the exact value overflows, which
`Real.toNearestFloat32_isFinite_iff` puts at `|r| < 2 ^ 128 - 2 ^ 103`
(`Real.toNearestFloat32_isFinite_iff_emax`: `2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24)`). The hardware statements
(namespace `F32`) take bit patterns `a b : BitVec 32` with `Format.binary32.IsFinite a.toNat`
and give the result's bits, `F32.add a b = (rnd (toReal a + toReal b)).toBits.toBitVec`, where
`toReal a` is `Format.binary32.toReal a.toNat`. The binary64 statements are the same with
`Float`, `Real.toNearestFloat`, `F64`, the `sd` instructions, the threshold `2 ^ 1024 - 2 ^ 970`
and the sign bit `0x8000000000000000`. The `isFinite_*_iff` statements write the threshold with
the irreducible exponents of `MathlibFloat`, `2 ^ (Float32.emax + 1) - 2 ^ (Float32.emax - 24)`
and `2 ^ (Float.emax + 1) - 2 ^ (Float.emax - 53)`, so that unifying them with a goal does not
evaluate the powers (a comparison of reals with a literal `2 ^ 1024`, or even `2 ^ 100`, exceeds
`maxRecDepth` when it is reduced); `Float32.emax_eq` and `Float.emax_eq` give the values `127`
and `1023`.

| Instruction | Lean | Theorems (`Float32.*`, `F32.*`) | What is proved, for finite operands |
|---|---|---|---|
| `addss` | `x + y` | `add_eq_toNearestFloat32`, `toBits_add_of_eq_zero`, `toReal_add`, `isFinite_add_iff`, `F32.add_eq` | `x + y = rnd (x.toReal + y.toReal)` if the sum is not `0`; an exact zero sum is `-0` if both operands are `-0` and `+0` otherwise; `(x + y).toReal = (rnd (x.toReal + y.toReal)).toReal` always; finite iff the sum is below the threshold in absolute value |
| `subss` | `x - y` | `sub_eq_toNearestFloat32`, `toBits_sub_of_eq_zero`, `toReal_sub`, `isFinite_sub_iff`, `F32.sub_eq` | the same with the difference; an exact zero difference is `-0` iff `x` is `-0` and `y` is `+0` |
| `mulss` | `x * y` | `mul_eq_toNearestFloat32`, `toBits_mul_of_eq_zero`, `toReal_mul`, `isFinite_mul_iff`, `F32.mul_eq` | the same with the product; a zero product has the exclusive or of the sign bits |
| `divss` | `x / y` | `div_eq_toNearestFloat32`, `toBits_div_of_eq_zero`, `toReal_div`, `isFinite_div_iff`, `toBits_div_zero`, `isNaN_div_zero`, `F32.div_eq` | for `y.toReal ≠ 0`: the same with the quotient, and `0 / y` has the exclusive or of the sign bits; for `y.toReal = 0`: `x / y` is `±∞` (exclusive or of the signs) if `x.toReal ≠ 0`, and a NaN if `x.toReal = 0` |
| `sqrtss` | `x.sqrt` | `sqrt_eq_toNearestFloat32`, `sqrt_of_toReal_eq_zero`, `isNaN_sqrt_of_neg`, `toReal_sqrt`, `F32.sqrt_eq` | `x.sqrt = rnd (√x.toReal)` if `0 < x.toReal`; `x.sqrt = x` for `±0`; a NaN if `x.toReal < 0` |
| `cvtsi2ss` (32-bit source) | `Int32.toFloat32` | `Int32.toFloat32_eq`, `F32.ofInt32_eq` | `n.toFloat32 = rnd n.toInt` |
| `cvtsi2ss` (64-bit source) | `Int64.toFloat32` | `Int64.toFloat32_eq`, `F32.ofInt64_eq` | `n.toFloat32 = rnd n.toInt` |
| `cvttss2si` (32-bit destination) | `Float32.toInt32` | `toInt_toInt32`, `toInt32_of_le`, `toInt32_of_le_neg` | for `-2 ^ 31 - 1 < x.toReal < 2 ^ 31`: `x.toInt32.toInt` is `⌈x.toReal⌉` if `x.toReal < 0` and `⌊x.toReal⌋` otherwise (truncation toward zero); `Int32.maxValue` from `2 ^ 31` up, `Int32.minValue` from `-2 ^ 31 - 1` down |
| `cvttss2si` (64-bit destination) | `Float32.toInt64` | `toInt_toInt64`, `toInt64_of_le`, `toInt64_of_le_neg` | the same at 64 bits |

For the hardware conversion to an integer, `Spec.toInt?` in terms of the real value is
`toInt?_eq_some` and `toInt?_eq_none` (`FloatReal/Ops.lean`); with `F32.toInt32_ofBits` and
`F32.toInt32_ofBits_of_none` of the table above they give `cvttss2si`'s result.

What is not stated over the reals: the comparisons, `minss`/`maxss` and the NaN results, which the
table above already states in Lean's terms (`<`, `≤`, `==`, `isNaN`) without rounding;
`cvtss2sd`/`cvtsd2ss`, for which there is no Lean model.
