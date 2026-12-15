# SipHash-1-3: 86 instructions of compiler output, verified

[SipHash](https://www.aumasson.jp/siphash/siphash.pdf) is a keyed hash used by the hash tables of
Rust, Python and other languages. This example takes the assembly clang writes for SipHash-1-3, proves
in Lean that it computes the algorithm, and makes it the compiled implementation of a Lean
function.

| File | What it is |
|---|---|
| [`SipHash.lean`](SipHash.lean) | the prototype, the assembly, the proof, the binding, test vectors |
| [`siphash13.c`](siphash13.c) | the C source clang compiled |
| [`siphash13.s`](siphash13.s) | clang's output, unedited (86 instructions) |
| [`regenerate.sh`](regenerate.sh) | the exact clang command; CI reruns it and checks the file is unchanged |
| [`SipHashDemo.lean`](SipHashDemo.lean) | an executable that runs the assembly next to the Lean code |

## The specification

The prototype is SipHash as the paper describes it, in plain Lean, for an 8-byte message:

```lean
def sipHash (c d : Nat) (k0 k1 m : UInt64) : UInt64 :=
  let s : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
                    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let compress (s : State) (b : UInt64) : State :=
    let s := sipRounds c { s with v3 := s.v3 ^^^ b }
    { s with v0 := s.v0 ^^^ b }
  let s := compress s m
  let s := compress s ((8 : UInt64) <<< 56)
  let s := sipRounds d { s with v2 := s.v2 ^^^ 0xff }
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

def siphash13.prototype (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m
```

`sipHash 2 4` reproduces the published SipHash-2-4 test vector, and `siphash13.prototype` the
values of Rust's `std::hash::DefaultHasher` (`#guard`s in `SipHash.lean`, evaluated when the file
is built).

## The assembly and the proof

```lean
def prog : Program := include_asm "siphash13.s"

theorem siphash13.spec : Implements prog "siphash13" siphash13.prototype := by
  asm_exec
  simp (disch := decide) only [siphash13.prototype, sipHash, sipRounds, sipRound,
    toBitVec_rotl, UInt64.reduceToNat, UInt64.toBitVec_xor, UInt64.toBitVec_add,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, shrd_rotl16]
  grind -lia -linarith

@[asm_extern siphash13.spec] def siphash13 := siphash13.prototype
```

`siphash13.s` is what clang 15.0.7 writes for `siphash13.c` with

```
clang -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S siphash13.c
```

The three `-fno-*` flags only remove directives: `.cfi_*` (unwind tables), `.addrsig` (which
`include_asm` rejects, as it rejects every directive it does not know) and `.ident` (the compiler's
build string). The instructions are the same as with plain `-O2`. The file is not edited. Tabs,
comments, `.globl`, `.type`, `.size` and the trailing `.Lfunc_end0` label are read as clang wrote
them.

Clang does not translate the C line by line. It interleaves the four state words of consecutive
rounds, turns one rotate-after-xor into a `shrdq` that reads the word from before the xor, and
drops an update in the last round whose two copies cancel in the output. The proof does not
depend on these details. It has four steps:

1. `asm_exec` runs the program in Kraken's x86-64 semantics, proves the calling convention
   (return address, stack, direction flag, callee-saved registers, the caller's memory), and leaves
   one goal: the final `rax`, a `BitVec` term in the arguments, equals
   `(siphash13.prototype k0 k1 m).toBitVec`;
2. `simp` unfolds the prototype into `BitVec` operations, with two small lemmas: `rotl` is
   `BitVec.rotateLeft`, and the `shrdq` is the rotate it replaces;
3. `grind -lia -linarith` (its commutative-ring and AC solvers) proves the two 64-bit expressions
   equal.

The proof of `siphash13.spec` is 6 lines, plus 24 lines for the two lemmas. It elaborates in
about 6 s with default heartbeats, the same as the proof written out by hand before `asm_exec`
(5.8 s of CPU time for each, median of seven runs).

## What is checked

`lake build` checks the proof in the kernel, checks that the program is admitted by the profile, and
object-checks the routine: it assembles the certified instructions with GNU `as` and compares the
object file, byte for byte, with the literal the theorem is about. `lake run
asm_extern_imagecheck siphash_demo` then checks that the linked executable calls exactly those
bytes, and `lake run asm_extern_replay --image siphash_demo` re-checks the certificate in the kernel
against the pinned modules, bound to that image. The manual's chapter
["What is checked, and what you trust"](https://kim-em.github.io/asm_extern/trust/) says what
each level guarantees.

## Running it

On x86-64 Linux, with [elan](https://github.com/leanprover/elan), GNU binutils and LLVM 15's
`llvm-objdump` and `llvm-readobj` on `PATH` (on Ubuntu 24.04: `apt install llvm-15` and
`export PATH=/usr/lib/llvm-15/bin:$PATH`):

```
lake build SipHash siphash_demo                 # proof, subset check, object check
lake exe siphash_demo                           # test vectors, 10^6 comparisons, timing
lake run asm_extern_imagecheck siphash_demo     # image check of the linked executable
lake run asm_extern_replay --image siphash_demo # kernel replay, bound to the checked image
```

`siphash_demo` checks the test vectors against both implementations, compares them on a million
random inputs, and times ten million calls of each (pass a number to change that):

```
ok   siphash13 0x0000000000000000 0x0000000000000000 0x0000000000000000: assembly 0xbd60acb658c79e45, Lean 0xbd60acb658c79e45, expected 0xbd60acb658c79e45
...
ok   assembly and Lean agree on 1000000 random inputs (0 mismatches)
time per call (10000000 calls): assembly 11.5 ns, Lean 32.6 ns
all checks passed
```

The image-checked copy, the one the guarantee is about, is
`.lake/build/asm_extern/image/exe/asm_extern/siphash_demo/elf/siphash_demo`.
