/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
public import AsmExternal
public import AsmExternalTests.Subset
import all AsmExternalTests.Subset

/-! # `include_asm`'s directive table (`docs/soundness.md` §11)

Each file runs `movq %rdi, %rax; ret` from its entry `f`. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal AsmExternalTests.Subset

public section

namespace AsmExternalTests.Include

/-- Fixture 3c: clang-style directives before the entry label (`.text`, `.file`, `.globl`,
`.p2align`, `.type`), `.cfi_*` inside, and `.size`, `.ident` and the stack note after it, are all
dropped. The program is the two instructions and the trailing label. -/
def clangProg : Program := include_asm "ClangStyle.s"

example : clangProg = ⸨prog|
f:
  movq %rdi, %rax
  ret
.Lfunc_end0:⸩ := rfl

theorem clang_spec : Implements clangProg "f" id_prototype := by id_proof

/-- Linked and run by `Main`. The object check in the facet sees no padding: the routine is the
section, from offset 0. -/
@[asm_extern clang_spec] def clangFile := id_prototype

-- Fixture 3b: alignment after the entry label.
/--
error: include_asm: `.p2align 4` at Align.s:5: alignment directives are only allowed before the entry label
-/
#guard_msgs in
example : Program := include_asm "Align.s"

/-- error: include_asm: `.byte 0x90` at Data.s:6: the directive `.byte` is not supported -/
#guard_msgs in
example : Program := include_asm "Data.s"

/-- error: include_asm: `.set x, 1` at Set.s:3: the directive `.set` is not supported -/
#guard_msgs in
example : Program := include_asm "Set.s"

/-- error: include_asm: `.globl f` at LateGlobl.s:5: `.globl` is only allowed before the entry label -/
#guard_msgs in
example : Program := include_asm "LateGlobl.s"

/-- error: include_asm: `.globl g` at OtherSymbol.s:3: `g` is not the entry label `f` -/
#guard_msgs in
example : Program := include_asm "OtherSymbol.s"

-- The input is recorded for the definition being elaborated, with the SHA-256 of its bytes.
run_meta do
  let entries := (AsmExternal.includeExt.getState (← Lean.getEnv)).filter
    (·.decl == ``clangProg)
  unless entries.size == 1 && entries[0]!.input.path == "ClangStyle.s" &&
      entries[0]!.input.module == `AsmExternalTests.Include &&
      entries[0]!.input.sha256.length == 64 do
    Lean.throwError "include_asm did not record ClangStyle.s"

end AsmExternalTests.Include
