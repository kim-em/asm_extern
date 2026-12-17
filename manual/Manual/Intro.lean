/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Introduction" =>
%%%
tag := "intro"
file := "introduction"
%%%

Lean's `@[extern "sym"]` attribute replaces a definition's compiled code with a call to a foreign
symbol.
This is how Lean calls C.
The kernel reasons about the Lean definition while the compiled program runs the foreign code, and
Lean does not check that the two agree.
If they differ, theorems about the definition say nothing about the program that runs.

`@[asm_extern]` lets us replace a definition's compiled code with x86-64 assembly, but with the guarantee of a proof!
We use the x86-64 semantics of
[Kraken](https://github.com/AeneasVerif/kraken).

# A first example

The smallest example is a function that doubles a {name}`UInt64`:

```lean -show
namespace Manual.Intro.First
open Kraken.X64 AsmExtern
```

```lean
def double.prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

theorem double.spec : Implements prog "double" double.prototype := by
  asm_exec

@[asm_extern double.spec] def double := double.prototype
```

The example has four declarations:

 1. the _prototype_, an ordinary Lean function that says what {name}`double` means;
 2. the _program_, two instructions of AT&T-syntax assembly, parsed by Kraken into a Lean value;
 3. the _spec_, a theorem that the procedure at label `double` implements the prototype under the
    System V calling convention;
 4. the _attribute_, which defines {name}`double` as the prototype and binds the assembly as its
    compiled code.

If the proof of {name}`double.spec` fails or uses {tactic}`sorry`, Lean rejects the attribute.
The kernel sees {lean}`double = double.prototype`.
The compiled program executes `leaq` and `ret`.

```lean -show
end Manual.Intro.First
```

The rest of this manual shows how to set this up in your own package ({ref "quickstart"}[Quick
start]), worked {ref "examples"}[examples], from a branch-free maximum to the 86 instructions that
clang writes for {ref "siphash"}[SipHash-1-3], an AI agent inventing and proving its own routines
({ref "agent"}[Programming languages are dead. Long live Lean + Assembly]), how to write the spec and its proof
({ref "specs"}[Writing specs and proofs]), how to prove a routine too large for one run of
{tactic}`asm_exec` ({ref "large"}[Proving large routines]), exactly what is checked and what you
are trusting ({ref "trust"}[What is checked, and what you trust]), what is not supported yet
({ref "roadmap"}[Limitations and roadmap]), and the details the other chapters leave out
({ref "odds-and-ends"}[Odds and ends]).

`asm_extern` is at version 1.0.
It supports x86-64 Linux only. Arguments and results can be integers, {name}`Bool`, {name}`Char`,
{name}`Float32` and {name}`Float`, and arguments can also be borrowed {name}`ByteArray`,
{name}`FloatArray`, {name}`String` and scalar {name}`Array` values; {ref "roadmap"}[Limitations and roadmap] has the full list.
