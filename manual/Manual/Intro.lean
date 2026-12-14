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

Lean's `@[extern "sym"]` attribute replaces a definition's compiled code with a call to a foreign
symbol.
This is how Lean calls C.
The kernel reasons about the Lean definition while the compiled program runs the foreign code, and
Lean does not check that the two agree.
If they differ, theorems about the definition say nothing about the program that runs.

`asm_external` adds that check.
You write a function in x86-64 assembly and prove, against the x86-64 semantics of
[Kraken](https://github.com/AeneasVerif/kraken), that the assembly computes a Lean definition.
`@[asm_extern]` then makes compiled code call the assembly.
If the proof does not check, the attribute refuses the declaration.

# Why you might want it

 * You have a hot inner function and want the exact instructions you wrote, or the exact ones a C
   compiler printed, and want to prove things about it.
 * You want a foreign function with a proof that it computes its Lean definition.
 * You want to see how a proof about machine code connects to a compiled Lean binary.

Lean's kernel, `simp`, `decide` and all proofs still see the Lean definition.
Only code generation changes, and only after a theorem connects the assembly to the definition.

# A first example

The smallest example is a function that doubles a `UInt64`:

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

The example has four declarations:

 1. the _prototype_, an ordinary Lean function that says what `double` means;
 2. the _program_, two instructions of AT&T-syntax assembly, parsed by Kraken into a Lean value;
 3. the _spec_, a theorem that the procedure at label `double` implements the prototype under the
    System V calling convention;
 4. the _attribute_, which defines `double` as the prototype and binds the assembly as its
    compiled code.

The kernel sees `double = double_prototype`.
The compiled program executes `leaq` and `ret`.

The command `asm_extern def` writes the four declarations in one
({ref "asm-extern-def"}[The command form]):

```
asm_extern def double (x : UInt64) : UInt64 := x + x
  implemented_by ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩ at "double"
  proof by asm_vcgen
```

The rest of this manual shows how to set this up in your own package ({ref "quickstart"}[Quick
start]), how to write the spec and its proof ({ref "specs"}[Writing specs and proofs]), exactly
what is checked and what you are trusting ({ref "trust"}[What is checked, and what you trust]),
worked {ref "examples"}[examples], from one instruction to the 86 that clang writes for
{ref "siphash"}[SipHash-1-3], and what is not supported yet ({ref "roadmap"}[Limitations and
roadmap]).

`asm_external` is pre-release software.
It supports x86-64 Linux only, with integer and `Bool` arguments and results.
