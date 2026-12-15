/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Utf8Hash.Blocks
import Utf8Hash.Loop
import Utf8Hash.Spec

/-!
# A UTF-8 decoder and hash, proved from its blocks

`utf8hash.prog` (245 directives) hashes the code points of a borrowed `ByteArray` with 64-bit FNV-1a,
and returns `0` if the bytes are not UTF-8. It checks sixteen bytes at a time for ASCII and hashes
them without decoding; otherwise it decodes one character of one to four bytes, rejecting
overlong forms, surrogates, code points past `0x10FFFF` and truncated sequences.

The proof is compositional (`manual`, "Proving large routines"):

* `Utf8Hash.Blocks`: the program, one model function per block (`Utf8.two`, `Utf8.three`, …,
  composed in `Utf8.decode` and `Utf8.loop`), and a `Block` spec for each block, proved by
  `asm_exec`;
* `Utf8Hash.Loop`: the blocks composed with `asm_exec using` into one character (`dec_blk`) and
  one iteration (`iter_blk`), and the loop by its invariant (`Block.loop`);
* `Utf8Hash.Spec`: the routine, `asm_exec using loop_blk`, the binding and test vectors.
-/
