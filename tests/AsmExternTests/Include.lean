/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
public import AsmExtern
public import AsmExternTests.Subset
import all AsmExternTests.Subset

/-! # `include_asm`'s directive table

Each file runs `movq %rdi, %rax; ret` from its entry `f`. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExternTests.Subset

public section

namespace AsmExternTests.Include

/-- Fixture 3c: clang-style directives before the entry label (`.text`, `.file`, `.globl`,
`.p2align`, `.type`), `.cfi_*` inside, and `.size`, `.ident` and the stack note after it, are all
dropped. The program is the two instructions and the trailing label. -/
def clangFile.prog : Program := include_asm "ClangStyle.s"

example : clangFile.prog = ⸨prog|
f:
  movq %rdi, %rax
  ret
.Lfunc_end0:⸩ := rfl

theorem clangFile.spec : Implements clangFile.prog "f" id.prototype := by id_proof

/-- Linked and run by `Main`. The object check in the facet sees no padding: the routine is the
section, from offset 0. -/
@[asm_extern clangFile.spec] def clangFile := id.prototype

-- Fixture 3b: alignment after the entry label.
/--
error: include_asm: `.p2align 4` at Align.s:5: alignment directives are only allowed before the entry label or in a data section
-/
#guard_msgs in
example : Program := include_asm "Align.s"

-- Data after the last instruction, in the text section: the program's constants.
example : include_asm "Data.s" = ⸨prog|
f:
  movq %rdi, %rax
  ret
⸩ ++ ([.byteArray ⟨#[0x90]⟩] : Program) := rfl

/-- Every data directive and literal form, in a `.rodata` section after the routine. The
alignment directives fill up to a multiple of their alignment from the start of the constants
(`.align 8` at offset 0 adds nothing; `.balign 4, 0xcc` at 42 adds two `0xcc`; `.p2align 4` at
44 adds four zeros), and the `.type` and `.size` of the table are dropped. -/
example : include_asm "DataForms.s" = ⸨prog|
f:
  movq %rdi, %rax
  ret
⸩ ++ ([.label ".Lt", .byteArray ⟨#[1, 255, 127, 8, 3, 255, 128, 254, 255, 0x34, 0x12, 0, 0, 0, 128,
    255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 128]⟩,
  .label ".Ls", .byteArray ⟨#[97, 9, 98, 34, 92, 1, 65, 35, 59, 120, 0, 0, 0, 0, 0,
    0xcc, 0xcc, 0, 0, 0, 0]⟩,
  .label ".Lu", .byteArray ⟨#[255, 255, 255, 255, 255, 255, 255, 255]⟩] : Program) := rfl

/--
error: include_asm: `.byte 1` at DataBeforeEntry.s:3: constants before the entry label must be in a `.section .rodata` section
-/
#guard_msgs in
example : Program := include_asm "DataBeforeEntry.s"

/-- error: include_asm: `ret` at DataThenCode.s:6: an instruction may not follow the constants -/
#guard_msgs in
example : Program := include_asm "DataThenCode.s"

/--
error: include_asm: `.quad f` at DataSymbol.s:8: `f` is not an integer literal (only literal values are supported)
-/
#guard_msgs in
example : Program := include_asm "DataSymbol.s"

/-- error: include_asm: `.byte 256` at DataRange.s:8: `256` does not fit in 1 byte -/
#guard_msgs in
example : Program := include_asm "DataRange.s"

/--
error: include_asm: `.section .data,"aw",@progbits` at DataWritable.s:6: the only sections supported are read-only data (`.rodata` or `.rodata.*`) and `.note.GNU-stack`
-/
#guard_msgs in
example : Program := include_asm "DataWritable.s"

/--
error: include_asm: `.align 3` at DataAlign.s:6: the alignment must be a power of two of at most 4096 bytes
-/
#guard_msgs in
example : Program := include_asm "DataAlign.s"

/-- error: include_asm: `.size t, 8` at ObjectSize.s:7: `t` is not a label of the constants -/
#guard_msgs in
example : Program := include_asm "ObjectSize.s"

/-- error: include_asm: `.set x, 1` at Set.s:3: the directive `.set` is not supported -/
#guard_msgs in
example : Program := include_asm "Set.s"

/-- error: include_asm: `.globl f` at LateGlobl.s:5: `.globl` is only allowed before the entry label -/
#guard_msgs in
example : Program := include_asm "LateGlobl.s"

/-- error: include_asm: `.globl g` at OtherSymbol.s:3: `g` is not the entry label `f` -/
#guard_msgs in
example : Program := include_asm "OtherSymbol.s"

/-- error: include_asm: `.globl f; .byte 0x90` at Separator.s:3: statement separators (`;`) are not supported -/
#guard_msgs in
example : Program := include_asm "Separator.s"

/-- error: include_asm: `.globl f, g` at GloblTwo.s:3: `.globl` must name exactly one symbol, the entry label -/
#guard_msgs in
example : Program := include_asm "GloblTwo.s"

/--
error: include_asm: `.cfi_def_cfa_offset 8` at TrailerCfi.s:7: only `.cfi_endproc`, `.ident`, `.section .note.GNU-stack`, `.addrsig` and read-only data may follow the `.size` directive
-/
#guard_msgs in
example : Program := include_asm "TrailerCfi.s"

/-- error: include_asm: `.text 1` at Subsection.s:3: text subsections are not supported -/
#guard_msgs in
example : Program := include_asm "Subsection.s"

/-- error: include_asm: `f: .p2align 4` at LabelDirective.s:3: a directive on the same line as a label is not supported -/
#guard_msgs in
example : Program := include_asm "LabelDirective.s"

/-! ## Provenance

The record of the file travels with the term (`includedAsm`), so it is found wherever the term
ends up. -/

-- The input of `clangFile`: the record in `clangFile.prog`'s value, found from the spec.
run_meta do
  let env ← Lean.getEnv
  let some info := env.find? ``clangFile.spec | Lean.throwError "no spec"
  let inputs ← Lean.ofExcept (inputsIn env #[info.type])
  unless inputs.size == 1 && inputs[0]!.path == "ClangStyle.s" &&
      inputs[0]!.module == `AsmExternTests.Include && inputs[0]!.sha256.length == 64 do
    Lean.throwError "the input of clangFile.spec is not ClangStyle.s"

/-- `include_asm` directly in the statement of the spec, with no definition of the program. -/
theorem inlineFile.spec : Implements (include_asm "ClangStyle.s") "f" id.prototype := by id_proof

@[asm_extern inlineFile.spec] def inlineFile := id.prototype

/-- The entry, computed from a program read by `include_asm`. -/
def entryName : String := if (include_asm "ClangStyle.s").isEmpty then "" else "f"

-- The manifest of `inlineFile` (the file is in the statement) lists it, and so does the walk
-- from an entry computed from a file.
run_meta do
  let env ← Lean.getEnv
  let some (.defnInfo d) := env.find? ``inlineFile._asm_manifest | Lean.throwError "no manifest"
  let .lit (.strVal text) := d.value | Lean.throwError "not a literal"
  let m ← Lean.ofExcept (Manifest.Manifest.parse text)
  unless m.inputs.map (·.path) == #["ClangStyle.s"] do
    Lean.throwError "the manifest of inlineFile does not list ClangStyle.s"
  let inputs ← Lean.ofExcept (inputsIn env #[Lean.mkConst ``entryName])
  unless inputs.map (·.path) == #["ClangStyle.s"] do
    Lean.throwError "the entry's input is not found"

-- With no declaration being elaborated, the record is still in the term.
run_meta do
  let e ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Term.elabTerm
    (← `(include_asm "ClangStyle.s")) none)
  let inputs ← Lean.ofExcept (inputsIn (← Lean.getEnv) #[e])
  unless inputs.map (·.path) == #["ClangStyle.s"] do
    Lean.throwError "the record is lost without a declaration"

end AsmExternTests.Include
