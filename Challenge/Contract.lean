/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Challenge.Value
public import Challenge.Round
public import Kraken.X64.Syntax
import Kraken.X64.Parser

/-! # The contracts of example 3

These are the frozen definitions that the checker owns. They are stated in exact rational
arithmetic: every finite binary32 has a rational value (`Float32.toRat?`).
-/

@[expose] public section

namespace Challenge

/-! ## The correctly rounded cube root -/

/-- The cube root, correctly rounded to nearest binary32 with ties to even.
* `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign;
* `NaN ↦ NaN`;
* every other `x`, including negative and subnormal ones, has a value `v ≠ 0`, and maps to the
  real `y` with `y³ = v` rounded to nearest, ties to even. That `y` is given by its cuts
  `q ↦ q³ < v` and `q ↦ v < q³`. -/
def ieeeCbrt (x : Float32) : Float32 :=
  match x.toRat? with
  | none => x
  | some v => if v = 0 then x else roundNearestEvenCut (fun q => q ^ 3 < v) (fun q => v < q ^ 3)

/-! ## The accuracy of the inverse square root -/

/-- The bound on the relative error: `0.00176`. -/
def ε : Rat := 176 / 100000

/-- On positive normal inputs, the output is positive and finite, with relative error at most `ε`.

For `x, y > 0`, `(1 - ε)² ≤ y² · x ≤ (1 + ε)²` is the rational form of
`|y · √x - 1| ≤ ε`, that is, of `y` approximating `1/√x` with relative error at most `ε`.
A later version restates it with real numbers. -/
def Accurate (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.isPositiveNormal →
    ∃ v y : Rat, x.toRat? = some v ∧ (f x).toRat? = some y ∧ 0 < y ∧
      (1 - ε) ^ 2 ≤ y ^ 2 * v ∧ y ^ 2 * v ≤ (1 + ε) ^ 2

/-! ## The resource rules of the inverse square root -/

/-! These are Boolean functions, so that `decide` decides `Frugal` of a literal program. -/

/-- A general-purpose operand that is a memory reference. -/
def isMemRM {w : Width} : RegOrMem w → Bool
  | .mem _ => true
  | .reg _ => false

def isMemOp {w : Width} : Operand w → Bool
  | .regOrMem m => isMemRM m
  | .imm _ => false

/-- An xmm, ymm or zmm operand that is a memory reference. -/
def isMemX {w : AvxWidth} : AvxRegOrMem w → Bool
  | .mem _ => true
  | .avx _ => false

/-- The operation accesses memory: it has a memory operand (`lea` and `nop` compute or name an
address but access nothing), or it reads or writes the stack or a string implicitly (`push`,
`pop`, `call`, `ret`, `movs`, `stos`). -/
def opAccessesMemory {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .and d s | .or d s | .xor d s
  | .btc d s | .cmp d s | .test d s => isMemRM d || isMemOp s
  | .movsx d s | .movzx d s => isMemRM d || isMemRM s
  | .setcc _ d | .not d | .inc d | .dec d | .neg d => isMemRM d
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .mulx _ _ s | .tzcnt _ s | .lzcnt _ s | .bsf _ s
  | .bsr _ s | .popcnt _ s | .rorx _ s _ | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ => isMemRM s
  | .mul s | .imul1 s | .div s | .idiv s => isMemRM s
  | .imul d a b => (d.map isMemRM).getD false || isMemRM a || isMemOp b
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _
  | .shld d _ _ | .shrd d _ _ | .xchg d _ => isMemRM d
  | .push _ | .pop _ | .call _ | .ret | .movs _ | .stos _ | .jmp (.mem _) | .prefetch _ _ => true
  | .jmp _ | .jcc _ _ | .jrcxz _ | .lea _ _ | .bswap _ | .cld | .std | .nop _ | .nopalign _ _ =>
    false

/-- The operation has a memory operand. -/
def avxAccessesMemory {w : AvxWidth} : AvxOperation w → Bool
  | .movups d s | .vmovups d s | .movaps d s | .vmovaps d s | .movapd d s | .vmovdqa d s
  | .subps d s | .addps d s | .movdqu d s | .movdqa d s | .paddd d s | .pshufb d s
  | .vmovdqu d s | .vmovdqu32 d s | .vmovdqa32 d s
  | .pshufd d s _ | .palignr d s _ | .pblendw d s _ | .vprord d s _ | .vpsrld d s _ =>
    isMemX d || isMemX s
  | .movss d s | .movsd d s | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s =>
    isMemX d || isMemX s
  | .vpaddd d a b | .vpshufb d a b | .vpermi2q d a b | .vpermi2d d a b | .vpternlogd d a b _
  | .vshufps d a b _ => isMemX d || isMemX a || isMemX b
  | .vinserti64x4 d a b _ => isMemX d || isMemX a || isMemX b
  | .movIn _ _ s | .vmovIn _ _ s | .cvtsi2ss _ _ s | .cvtsi2sd _ _ s => isMemRM s
  | .movOut _ d _ | .vmovOut _ d _ => isMemRM d
  | .addss _ s | .addsd _ s | .subss _ s | .subsd _ s | .mulss _ s | .mulsd _ s | .divss _ s
  | .divsd _ s | .sqrtss _ s | .sqrtsd _ s | .minss _ s | .minsd _ s | .maxss _ s | .maxsd _ s
  | .cvtss2sd _ s | .cvtsd2ss _ s | .ucomiss _ s | .ucomisd _ s | .comiss _ s | .comisd _ s
  | .cvttss2si _ _ s | .cvttsd2si _ _ s => isMemX s
  | .movq _ _ | .vmovq _ _ | .vzeroupper => false

/-- A square root, reciprocal square root, reciprocal or division instruction, of any width,
scalar or packed. Of these, Kraken models the integer `div` and `idiv` and the scalar `divss`,
`divsd`, `sqrtss` and `sqrtsd`. -/
def forbiddenArith : Instr → Bool
  | .regular _ _ (.div _) | .regular _ _ (.idiv _) => true
  | .avx _ _ (.divss _ _) | .avx _ _ (.divsd _ _) | .avx _ _ (.sqrtss _ _)
  | .avx _ _ (.sqrtsd _ _) => true
  | _ => false

/-- The instruction is allowed in a frugal program: it is not a square root, reciprocal square
root, reciprocal or division instruction, not a call, and accesses no memory, except that it may
be a `ret`. -/
def frugalInstr : Instr → Bool
  | .regular _ _ .ret => true
  | .regular _ _ (.call _) => false
  | i@(.regular _ _ o) => !forbiddenArith i && !opAccessesMemory o
  | i@(.avx _ _ o) => !forbiddenArith i && !avxAccessesMemory o

/-- The instructions of a program, in order. -/
def instructions (p : _root_.Program) : List Instr :=
  p.filterMap fun
    | .instr i => some i
    | _ => none

/-- No square root, reciprocal square root, reciprocal or division instructions (any width,
scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
instructions in total. Anything else Kraken models is allowed. -/
def Frugal (p : _root_.Program) : Prop :=
  (instructions p).length ≤ 16 ∧ ∀ i ∈ instructions p, frugalInstr i = true

instance (p : _root_.Program) : Decidable (Frugal p) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Challenge

/-! ## Sanity checks -/

namespace Challenge.Checks

example : ieeeCbrt 8 = 2 := by decide +kernel
example : ieeeCbrt (-27) = -3 := by decide +kernel
example : ieeeCbrt 1 = 1 := by decide +kernel
example : ieeeCbrt (-1) = -1 := by decide +kernel
example : (ieeeCbrt 0).toBits = 0x00000000 := by decide +kernel
example : (ieeeCbrt (-0)).toBits = 0x80000000 := by decide +kernel
example : ieeeCbrt (1 / 8) = 1 / 2 := by decide +kernel
example : (ieeeCbrt (Float32.ofBits 0x7f800000)).toBits = 0x7f800000 := by decide +kernel
example : (ieeeCbrt (Float32.ofBits 0xff800000)).toBits = 0xff800000 := by decide +kernel
example : (ieeeCbrt (Float32.ofBits 0x7fc00000)).isNaN := by decide +kernel
-- `2^-147` is subnormal, and its cube root is `2^-49`.
example : (ieeeCbrt (Float32.ofBits 0x00000004)).toBits = 0x27000000 := by decide +kernel
-- `2` has no rational cube root; the nearest binary32 to `∛2` is `0x3fa14518`.
example : (ieeeCbrt 2).toBits = 0x3fa14518 := by decide +kernel

example : Accurate (fun _ => 1) → False := by
  intro h
  have ⟨v, y, hv, hy, _, _, h2⟩ := h 4 (by decide)
  have : v = 4 := by
    have : (4 : Float32).toRat? = some 4 := by decide +kernel
    simp_all
  have : y = 1 := by
    have : (1 : Float32).toRat? = some 1 := by decide +kernel
    simp_all
  subst_vars
  revert h2
  decide +kernel

example : Frugal ⸨prog|
f:
  addss %xmm0, %xmm0
  ret
⸩ := by decide
-- A square root, a division, a constant loaded from memory, a call, a store.
example : ¬ Frugal ⸨prog|
f:
  sqrtss %xmm0, %xmm0
  ret
⸩ := by decide
example : ¬ Frugal ⸨prog|
f:
  divl %ecx
  ret
⸩ := by decide
example : ¬ Frugal (⸨prog|
f:
  movss .LC(%rip), %xmm0
  ret
.LC:
⸩ ++ [.byteArray ⟨#[0, 0, 128, 63]⟩]) := by decide
example : ¬ Frugal ⸨prog|
f:
  call f
  ret
⸩ := by decide
example : ¬ Frugal ⸨prog|
f:
  movl %eax, (%rdi)
  ret
⸩ := by decide
-- Seventeen instructions.
example : ¬ Frugal ((List.replicate 16 (⸨prog| addss %xmm0, %xmm0 ⸩)).flatten ++ ⸨prog| ret ⸩) := by
  decide

end Challenge.Checks
