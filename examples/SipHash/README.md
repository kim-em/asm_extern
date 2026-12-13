# SipHash-1-3: 86 instructions of compiler output, verified

[SipHash](https://www.aumasson.jp/siphash/siphash.pdf) is the keyed hash behind the hash tables of
Rust, Python and many others. This example takes the assembly clang writes for SipHash-1-3, proves
in Lean that it computes the algorithm, and makes it the compiled implementation of a Lean
function.

| File | What it is |
|---|---|
| [`SipHash.lean`](SipHash.lean) | the prototype, the assembly, the proof, the binding, test vectors |
| [`siphash13.c`](siphash13.c) | the C source clang compiled |
| [`siphash13.s`](siphash13.s) | clang's output, unedited (86 instructions) |
| [`regenerate.sh`](regenerate.sh) | the exact clang command; CI reruns it and checks the file is unchanged |
| [`SipHashDemo.lean`](SipHashDemo.lean) | an executable that runs the assembly next to the Lean code |
| [`SipHash/ShiftCounts.lean`](SipHash/ShiftCounts.lean) | a temporary workaround for Kraken's `kstep` (below) |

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

def siphash13_prototype (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m
```

`sipHash 2 4` reproduces the published SipHash-2-4 test vector, and `siphash13_prototype` the
values of Rust's `std::hash::DefaultHasher` (`#guard`s in `SipHash.lean`, evaluated when the file
is built).

## The assembly and the proof

```lean
def prog : Program := include_asm "siphash13.s"

theorem siphash13_spec : Implements prog "siphash13" siphash13_prototype := by
  ...   -- run the 86 instructions symbolically, then `grind`

@[asm_extern siphash13_spec] def siphash13 := siphash13_prototype
```

`siphash13.s` is what clang 15.0.7 writes for `siphash13.c` with

```
clang -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S siphash13.c
```

The three `-fno-*` flags only remove directives: `.cfi_*` (unwind tables), `.addrsig` (which
`include_asm` rejects, as it rejects every directive it does not know) and `.ident` (the compiler's
build string). The instructions are the same as with plain `-O2`. The file is not edited: tabs,
comments, `.globl`, `.type`, `.size` and the trailing `.Lfunc_end0` label are all read as clang
wrote them.

Clang does not translate the C line by line. It interleaves the four state words of consecutive
rounds, turns one rotate-after-xor into a `shrdq` that reads the word from before the xor, and
drops an update in the last round whose two copies cancel in the output. The proof does not need
to know any of this:

1. `ksteps` runs the program in Kraken's x86-64 semantics, producing the final register file as a
   term in the arguments;
2. three one-line goals discharge the calling convention (return address, stack, direction flag,
   callee-saved registers);
3. `simp` unfolds the prototype into `BitVec` operations, with two small lemmas: `rotl` is
   `BitVec.rotateLeft`, and the `shrdq` is the rotate it replaces;
4. `grind -lia -linarith` (its commutative-ring and AC solvers) proves the two 64-bit expressions
   equal.

The proof of `siphash13_spec` is 21 lines, plus 24 lines for the two lemmas. It elaborates in
about 7 s (4 s of symbolic execution, 3 s of `grind`) with default heartbeats; the whole module,
with the `#guard`s, the subset check and the attribute, builds in about 9 s.

`ksteps` is `sym => kstep` repeated: Kraken's `kstep` currently stops at every rotate by an
immediate count, because the count stays a local `let` that its simp set does not substitute.
`SipHash/ShiftCounts.lean` inlines the count and steps on. It goes away when the fix lands in
Kraken.

## What is checked

`lake build` checks the proof in the kernel, checks that the program is in the integer profile, and
object-checks the routine: it assembles the certified instructions with GNU `as` and compares the
object file, byte for byte, with the literal the theorem is about. `lake run
asm_extern_imagecheck siphash_demo` then checks that the linked executable calls exactly those
bytes, and `lake run asm_extern_replay --image siphash_demo` re-checks the certificate in the kernel
against the pinned modules, bound to that image. See [`docs/soundness.md`](../../docs/soundness.md)
for what each level guarantees.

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
`.lake/build/asm_extern/image/exe/asm_external/siphash_demo/elf/siphash_demo`.
