/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Data.Json

/-!
# The ELF checks of the object check (`docs/soundness.md` §9.2, conditions 1–4)

`checkElf` reads the output of
`llvm-readobj --elf-output-style=JSON --file-headers --sections --section-data --symbols` (LLVM 15)
for the object of routine `S`, and checks:

1. ELF64, little-endian, `EM_X86_64`, `ET_REL`;
2. the sections are exactly the null section at index 0, `.text.S` (`SHT_PROGBITS`, flags exactly
   `SHF_ALLOC | SHF_EXECINSTR`, alignment 16), `.note.GNU-stack` (empty, no flags), `.symtab`,
   `.strtab`, `.shstrtab`, and empty `.text`, `.data` and `.bss`, each once. In particular there is
   no relocation section, no `.eh_frame` and no `.note.gnu.property`;
3. besides the null symbol, the only symbol is `S`: `STB_GLOBAL`, `STT_FUNC`, `STV_HIDDEN`, in
   `.text.S`, value 0, size equal to the section's;
4. there are no relocations: an ELF object keeps relocations only in `SHT_REL`/`SHT_RELA` sections,
   and condition 2 admits none. (LLVM 15's JSON output for `--relocations` is not valid JSON when
   there are relocations, so it is not used. The disassembly is also run with `-r`, which lists
   relocations inline, and the listing parser rejects such lines.)

It returns the contents of `.text.S`.
-/

open Lean

public section

namespace AsmExternal.ObjCheck

private def field (j : Json) (k : String) : Except String Json :=
  (j.getObjVal? k).mapError fun _ => s!"llvm-readobj output has no field `{k}`"

private def path (j : Json) : List String → Except String Json
  | [] => pure j
  | k :: ks => do path (← field j k) ks

private def nat (j : Json) (ks : List String) : Except String Nat := do
  let v ← path j ks
  (v.getNat?).mapError fun _ => s!"llvm-readobj field `{".".intercalate ks}` is not a number"

private def str (j : Json) (ks : List String) : Except String String := do
  let v ← path j ks
  (v.getStr?).mapError fun _ => s!"llvm-readobj field `{".".intercalate ks}` is not a string"

private def arr (j : Json) (ks : List String) : Except String (Array Json) := do
  let v ← path j ks
  (v.getArr?).mapError fun _ => s!"llvm-readobj field `{".".intercalate ks}` is not an array"

/-- A section, as listed by `llvm-readobj`. -/
structure ElfSection where
  index : Nat
  name : String
  type : Nat
  flags : Nat
  size : Nat
  align : Nat
  data : Array UInt8

private def readSection (j : Json) : Except String ElfSection := do
  let s ← field j "Section"
  let type ← nat s ["Type", "RawValue"]
  -- `SHT_NOBITS` sections (`.bss`) have no data.
  let data ← if type == 8 then pure #[] else
    (← arr s ["SectionData", "Bytes"]).mapM fun b =>
      match b.getNat? with
      | .ok n => if n < 256 then pure n.toUInt8 else throw "llvm-readobj: byte out of range"
      | .error _ => throw "llvm-readobj: section bytes are not numbers"
  return { index := ← nat s ["Index"], name := ← str s ["Name", "Value"], type,
           flags := ← nat s ["Flags", "RawFlags"], size := ← nat s ["Size"],
           align := ← nat s ["AddressAlignment"], data }

private def need (b : Bool) (msg : String) : Except String Unit :=
  if b then pure () else throw msg

/-- The `st_other` byte: a number for the null symbol, an object with `RawFlags` otherwise. -/
private def symOther (s : Json) : Except String Nat := do
  let o ← field s "Other"
  match o.getNat? with
  | .ok n => pure n
  | .error _ => nat o ["RawFlags"]

/-- Check conditions 1–4 for routine `sym`, and return the bytes of `.text.sym`. -/
def checkElf (sym : String) (readobj : Json) : Except String ByteArray := do
  let files ← (readobj.getArr?).mapError fun _ => "llvm-readobj output is not an array"
  let #[file] := files | throw "llvm-readobj output does not describe exactly one file"
  let obj ← (file.getObj?).mapError fun _ => "llvm-readobj output is not an object"
  let [(_, f)] := obj.toList | throw "llvm-readobj output does not describe exactly one file"
  -- 1. File.
  need ((← str f ["FileSummary", "Format"]) == "elf64-x86-64") "the object is not ELF64 x86-64"
  need ((← nat f ["ElfHeader", "Ident", "Class", "RawValue"]) == 2) "the object is not ELF64"
  need ((← nat f ["ElfHeader", "Ident", "DataEncoding", "RawValue"]) == 1)
    "the object is not little-endian"
  need ((← nat f ["ElfHeader", "Machine", "RawValue"]) == 62) "the object is not EM_X86_64"
  need ((← str f ["ElfHeader", "Type"]) == "Relocatable (0x1)") "the object is not ET_REL"
  -- 2. Sections.
  let secs ← (← arr f ["Sections"]).mapM readSection
  for h : i in [:secs.size] do
    need (secs[i].index == i) "llvm-readobj lists the sections out of order"
  let some null := secs[0]? | throw "the object has no sections"
  need (null.type == 0 && null.name == "") "section 0 is not the null section"
  let text := s!".text.{sym}"
  let expected := ["", ".text", ".data", ".bss", text, ".note.GNU-stack", ".symtab", ".strtab",
    ".shstrtab"]
  for s in secs do
    unless expected.contains s.name do
      throw s!"the object has an unexpected section `{s.name}`"
  for n in expected do
    need ((secs.filter (·.name == n)).size == 1) s!"the object must have exactly one section `{n}`"
  let get (n : String) : Except String ElfSection := match secs.find? (·.name == n) with
    | some s => pure s
    | none => throw s!"the object has no section `{n}`"
  let t ← get text
  need (t.type == 1) s!"`{text}` is not SHT_PROGBITS"
  need (t.flags == 6) s!"the flags of `{text}` are not exactly SHF_ALLOC | SHF_EXECINSTR"
  need (t.align == 16) s!"the alignment of `{text}` is {t.align}, not 16"
  need (t.data.size == t.size) s!"llvm-readobj returned {t.data.size} bytes of `{text}`, not {t.size}"
  let note ← get ".note.GNU-stack"
  need (note.size == 0 && note.flags == 0) "`.note.GNU-stack` must be empty, with no flags"
  for n in [".text", ".data", ".bss"] do
    need ((← get n).size == 0) s!"section `{n}` must be empty"
  -- 3. Symbols.
  let syms ← arr f ["Symbols"]
  let #[s0, s1] := syms |
    throw s!"the object must have exactly one symbol, `{sym}`, but has {syms.size - 1}"
  let s0 ← field s0 "Symbol"
  need ((← str s0 ["Name", "Value"]) == "" && (← nat s0 ["Value"]) == 0 &&
    (← nat s0 ["Size"]) == 0 && (← nat s0 ["Binding", "RawValue"]) == 0 &&
    (← nat s0 ["Type", "RawValue"]) == 0 && (← symOther s0) == 0 &&
    (← nat s0 ["Section", "RawValue"]) == 0) "symbol 0 is not the null symbol"
  let s1 ← field s1 "Symbol"
  need ((← str s1 ["Name", "Value"]) == sym) s!"the object's symbol is not `{sym}`"
  need ((← nat s1 ["Binding", "RawValue"]) == 1) s!"`{sym}` is not STB_GLOBAL"
  need ((← nat s1 ["Type", "RawValue"]) == 2) s!"`{sym}` is not STT_FUNC"
  need ((← symOther s1) == 2) s!"`{sym}` is not STV_HIDDEN"
  need ((← nat s1 ["Section", "RawValue"]) == t.index) s!"`{sym}` is not in `{text}`"
  need ((← nat s1 ["Value"]) == 0) s!"`{sym}` is not at the start of `{text}`"
  need ((← nat s1 ["Size"]) == t.size)
    s!"the size of `{sym}` is not the size of `{text}` ({t.size})"
  -- 4. Relocations: no relocation section (checked with the section list above).
  for s in secs do
    need (s.type != 4 && s.type != 9) s!"the object has a relocation section `{s.name}`"
  return ⟨t.data⟩

end AsmExternal.ObjCheck
