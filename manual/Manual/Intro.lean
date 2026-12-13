/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

open Verso.Genre Manual

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Introduction" =>
%%%
tag := "intro"
file := "introduction"
%%%

Lean's `@[extern "sym"]` attribute swaps a definition's compiled code for a foreign symbol.
It is how Lean calls C, and it is a promise nobody checks: the kernel reasons about the Lean
definition, the program runs the foreign code, and if the two disagree, your theorems are about a
program you are not running.

`asm_external` gives you a checked version of that promise.
You write a function in x86-64 assembly, you prove, against the x86-64 semantics of
[Kraken](https://github.com/AeneasVerif/kraken), that the assembly computes a Lean definition, and
`@[asm_extern]` makes compiled code call the assembly.
If the proof does not check, the declaration is refused.

# Why you might want it

 * You have a hot inner function and want the exact instructions you wrote, or the exact ones a C
   compiler printed, without giving up the right to prove things about it.
 * You want a foreign function whose correctness is a theorem rather than a hope.
 * You are curious what it takes to connect a machine-code proof to a real Lean binary, end to
   end.

Lean's kernel, `simp`, `decide` and every proof keep seeing the plain Lean definition.
Only code generation changes, and only once a theorem connects the two.

# A taste

Here is the smallest example, a function that doubles a `UInt64`:

```
def double_prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

theorem double_spec : Implements prog "double" double_prototype := by
  ...  -- about ten lines, walked through in the chapter on specs and proofs

@[asm_extern double_spec] def double := double_prototype
```

Four declarations:

 1. the _prototype_, an ordinary Lean function that says what `double` means;
 2. the _program_, two instructions of AT&T-syntax assembly, parsed by Kraken into a Lean value;
 3. the _spec_, a theorem that the procedure at label `double` implements the prototype under the
    System V calling convention;
 4. the _attribute_, which defines `double` as the prototype and binds the assembly as its
    compiled code.

The kernel sees `double = double_prototype`.
The compiled program executes `leaq` and `ret`.

The rest of this manual shows how to set this up in your own package ({ref "quickstart"}[Quick
start]), how to write the spec and its proof ({ref "specs"}[Writing specs and proofs]), exactly
what is checked and what you are trusting ({ref "trust"}[What is checked, and what you trust]),
worked {ref "examples"}[examples], from one instruction to the 86 that clang writes for
{ref "siphash"}[SipHash-1-3], and what is not supported yet ({ref "roadmap"}[Limitations and
roadmap]).

`asm_external` is pre-release software.
It supports x86-64 Linux only, with integer and `Bool` arguments and results.
