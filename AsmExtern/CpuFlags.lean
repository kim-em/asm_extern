/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Init.Data.String.Basic

/-!
# The flag object

A gated in-place routine reads one byte, its gate's flag (`Profile.gateFlag`), and takes the
fallback when the byte is 0 (`CertifiedInPlace.gate_closed`). The three flags, one per nonempty
capability set, are defined by one fixed relocatable object, `object`, which every image that
links `AsmExtern` links once (the library's `moreLinkObjs`, the target `asm_extern_cpuflags`):

- `.bss.asm_extern__cpu` (`SHT_NOBITS`, writable, not executable) holds the three bytes
  `asm_extern__cpu_bmi2`, `asm_extern__cpu_adx` and `asm_extern__cpu_bmi2_adx`, each a global
  hidden `STT_OBJECT` of size 1, so they are 0 until the initializer runs;
- `.init_array` holds one pointer, to the local function `asm_extern__cpu_init`, so the loader
  calls it before `main` (or when a shared library is loaded);
- the initializer saves `rbx`, runs `cpuid` with `eax = 0` and leaves every flag 0 if the maximum
  basic leaf is below 7; otherwise it runs `cpuid` with `eax = 7`, `ecx = 0` and stores
  `EBX` bit 8 (BMI2) into `asm_extern__cpu_bmi2`, bit 19 (ADX) into `asm_extern__cpu_adx`, and
  their conjunction into `asm_extern__cpu_bmi2_adx` (three `movb` stores, each with an
  `R_X86_64_PC32` relocation against its flag, addend −4), restores `rbx` and returns;
- `.note.GNU-stack` and the SHSTK property note, as in every routine's object.

A leaf above the maximum would return the data of the highest basic leaf, which is why the
initializer checks leaf 0 first. If the initializer does not run, or runs after a routine is
called, the flags are 0 and every call takes the fallback.

`object` is a fixed byte string, GNU `as` 2.41's output for `source` with the flags of
`Emit.asFlags`. The build writes the copy of its bytes in the lakefile (`cpuFlagsHex`: the target
cannot run code of this library, which it is linked into), and the image check requires the linked flag object to be `object` and the image's
copy of the initializer to be `initBytes`. `tests/inplace/gate.sh` checks that the built object is
`object` (`asm_extern_objcheck --write-flags`), and that its disassembly, relocations and symbols
are those of `source` (`--write-flags-source`) assembled on the host with `Emit.asFlags`.
-/

public section

namespace AsmExtern.CpuFlags

/-- The flag of BMI2 alone, of ADX alone, and of both (`Profile.gateFlag`). -/
def bmi2 : String := "asm_extern__cpu_bmi2"
def adx : String := "asm_extern__cpu_adx"
def bmi2Adx : String := "asm_extern__cpu_bmi2_adx"

/-- The three flags. -/
def flags : Array String := #[bmi2, adx, bmi2Adx]

/-- The initializer, a local function of the flag object. -/
def init : String := "asm_extern__cpu_init"

/-- The assembly source of `object`. -/
def source : String :=
  "\t.section\t.text.asm_extern__cpu_init,\"ax\",@progbits\n" ++
  "\t.p2align\t4\n" ++
  "\t.type\tasm_extern__cpu_init,@function\n" ++
  "asm_extern__cpu_init:\n" ++
  "\tpushq\t%rbx\n" ++
  "\txorl\t%eax, %eax\n" ++
  "\tcpuid\n" ++
  "\tcmpl\t$7, %eax\n" ++
  "\tjb\t.Ldone\n" ++
  "\tmovl\t$7, %eax\n" ++
  "\txorl\t%ecx, %ecx\n" ++
  "\tcpuid\n" ++
  "\tmovl\t%ebx, %eax\n" ++
  "\tshrl\t$8, %eax\n" ++
  "\tandl\t$1, %eax\n" ++
  "\tmovl\t%ebx, %edx\n" ++
  "\tshrl\t$19, %edx\n" ++
  "\tandl\t$1, %edx\n" ++
  "\tmovb\t%al, asm_extern__cpu_bmi2(%rip)\n" ++
  "\tmovb\t%dl, asm_extern__cpu_adx(%rip)\n" ++
  "\tandl\t%edx, %eax\n" ++
  "\tmovb\t%al, asm_extern__cpu_bmi2_adx(%rip)\n" ++
  ".Ldone:\n" ++
  "\tpopq\t%rbx\n" ++
  "\tret\n" ++
  ".Lend:\n" ++
  "\t.size\tasm_extern__cpu_init, .Lend-asm_extern__cpu_init\n" ++
  "\t.section\t.init_array,\"aw\",@init_array\n" ++
  "\t.p2align\t3\n" ++
  "\t.quad\tasm_extern__cpu_init\n" ++
  "\t.section\t.bss.asm_extern__cpu,\"aw\",@nobits\n" ++
  "\t.globl\tasm_extern__cpu_bmi2\n" ++
  "\t.hidden\tasm_extern__cpu_bmi2\n" ++
  "\t.type\tasm_extern__cpu_bmi2,@object\n" ++
  "\t.size\tasm_extern__cpu_bmi2, 1\n" ++
  "asm_extern__cpu_bmi2:\n" ++
  "\t.zero\t1\n" ++
  "\t.globl\tasm_extern__cpu_adx\n" ++
  "\t.hidden\tasm_extern__cpu_adx\n" ++
  "\t.type\tasm_extern__cpu_adx,@object\n" ++
  "\t.size\tasm_extern__cpu_adx, 1\n" ++
  "asm_extern__cpu_adx:\n" ++
  "\t.zero\t1\n" ++
  "\t.globl\tasm_extern__cpu_bmi2_adx\n" ++
  "\t.hidden\tasm_extern__cpu_bmi2_adx\n" ++
  "\t.type\tasm_extern__cpu_bmi2_adx,@object\n" ++
  "\t.size\tasm_extern__cpu_bmi2_adx, 1\n" ++
  "asm_extern__cpu_bmi2_adx:\n" ++
  "\t.zero\t1\n" ++
  "\t.section\t.note.GNU-stack,\"\",@progbits\n" ++
  "\t.section\t.note.gnu.property,\"a\",@note\n" ++
  "\t.p2align\t3\n" ++
  "\t.long\t4\n" ++
  "\t.long\t16\n" ++
  "\t.long\t5\n" ++
  "\t.asciz\t\"GNU\"\n" ++
  "\t.long\t0xc0000002\n" ++
  "\t.long\t4\n" ++
  "\t.long\t2\n" ++
  "\t.p2align\t3\n"

/-- The flag object, in hexadecimal. -/
def objectHex : String :=
  "7f454c4602010100000000000000000001003e0001000000000000000000000000000000000000008802000000000000" ++
  "0000000040000000000040000e000d005331c00fa283f807722db80700000031c90fa289d8c1e80883e00189dac1ea13" ++
  "83e20188050000000088150000000021d08805000000005bc30000000000000000000000000000000400000010000000" ++
  "05000000474e5500020000c0040000000200000000000000000000000000000000000000000000000000000000000000" ++
  "000000000300040000000000000000000000000000000000010000000200040000000000000000003900000000000000" ++
  "1600000011020800000000000000000001000000000000002b0000001102080001000000000000000100000000000000" ++
  "3f00000011020800020000000000000001000000000000000061736d5f65787465726e5f5f6370755f696e6974006173" ++
  "6d5f65787465726e5f5f6370755f626d69320061736d5f65787465726e5f5f6370755f6164780061736d5f6578746572" ++
  "6e5f5f6370755f626d69325f6164780025000000000000000200000003000000fcffffffffffffff2b00000000000000" ++
  "0200000004000000fcffffffffffffff33000000000000000200000005000000fcffffffffffffff0000000000000000" ++
  "01000000010000000000000000000000002e73796d746162002e737472746162002e7368737472746162002e74657874" ++
  "002e64617461002e627373002e72656c612e746578742e61736d5f65787465726e5f5f6370755f696e6974002e72656c" ++
  "612e696e69745f6172726179002e6273732e61736d5f65787465726e5f5f637075002e6e6f74652e474e552d73746163" ++
  "6b002e6e6f74652e676e752e70726f706572747900000000000000000000000000000000000000000000000000000000" ++
  "000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000001000000" ++
  "060000000000000000000000000000004000000000000000000000000000000000000000000000000100000000000000" ++
  "000000000000000021000000010000000300000000000000000000000000000040000000000000000000000000000000" ++
  "000000000000000001000000000000000000000000000000270000000800000003000000000000000000000000000000" ++
  "400000000000000000000000000000000000000000000000010000000000000000000000000000003100000001000000" ++
  "060000000000000000000000000000004000000000000000390000000000000000000000000000001000000000000000" ++
  "00000000000000002c000000040000004000000000000000000000000000000090010000000000004800000000000000" ++
  "0b0000000400000008000000000000001800000000000000510000000e00000003000000000000000000000000000000" ++
  "800000000000000008000000000000000000000000000000080000000000000008000000000000004c00000004000000" ++
  "40000000000000000000000000000000d80100000000000018000000000000000b000000060000000800000000000000" ++
  "18000000000000005d000000080000000300000000000000000000000000000088000000000000000300000000000000" ++
  "000000000000000001000000000000000000000000000000720000000100000000000000000000000000000000000000" ++
  "880000000000000000000000000000000000000000000000010000000000000000000000000000008200000007000000" ++
  "020000000000000000000000000000008800000000000000200000000000000000000000000000000800000000000000" ++
  "0000000000000000010000000200000000000000000000000000000000000000a8000000000000009000000000000000" ++
  "0c0000000300000008000000000000001800000000000000090000000300000000000000000000000000000000000000" ++
  "380100000000000058000000000000000000000000000000010000000000000000000000000000001100000003000000" ++
  "00000000000000000000000000000000f001000000000000950000000000000000000000000000000100000000000000" ++
  "0000000000000000"

/-- The value of a hexadecimal digit. -/
def hexDigit (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
  else (c.toNat - 'a'.toNat + 10).toUInt8

/-- The bytes of a string of hexadecimal digits, two per byte. -/
def ofHex (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (16 * hexDigit cs[2 * i]! + hexDigit cs[2 * i + 1]!)
  return out

/-- The flag object: GNU `as` 2.41's output for `source`, with `Emit.asFlags`. -/
def object : ByteArray := ofHex objectHex

/-- The offset and size of `.text.asm_extern__cpu_init` in `object`. -/
def initOffset : Nat := 0x40
def initSize : Nat := 57

/-- The initializer's bytes, with its three displacements zero. -/
def initBytes : ByteArray := object.extract initOffset (initOffset + initSize)

/-- The initializer's stores: the offset of each 4-byte displacement in `initBytes` and the flag
it addresses. The store's instruction ends right after the displacement (`movb %al, f(%rip)` is
`88 05 disp32`), so the linked displacement `v` addresses `init + offset + 4 + v`. -/
def initStores : Array (Nat × String) := #[(0x25, bmi2), (0x2b, adx), (0x33, bmi2Adx)]

end AsmExtern.CpuFlags
