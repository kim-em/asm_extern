# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Constructed-ELF fixtures for the image check (docs/soundness.md §9.3, §13): each command
copies a linked image with one change that the check must reject.

  elfpatch.py flip     IN OUT SYM      flip one byte of SYM's code
  elfpatch.py reloc-to IN OUT SYM      move an R_X86_64_RELATIVE entry to SYM - 4
  elfpatch.py reloc-ty IN OUT TYPE     change the type of an R_X86_64_RELATIVE entry to TYPE
  elfpatch.py zero-load IN OUT SYM      turn PT_GNU_STACK into a zero-filled PT_LOAD over SYM
  elfpatch.py writable IN OUT SYM      make the PT_LOAD segment holding SYM writable
  elfpatch.py sym-size IN OUT SYM      add 1 to SYM's st_size in `.symtab`
  elfpatch.py sym-addr IN OUT SYM      add 1 to SYM's st_value in `.symtab`
  elfpatch.py sym-type IN OUT SYM      make SYM STT_OBJECT in `.symtab`
  elfpatch.py sym-bind IN OUT SYM      make SYM STB_GLOBAL with default visibility in `.symtab`
  elfpatch.py dyn-tag  IN OUT TAG      change the DT_DEBUG entry of `.dynamic` to TAG
"""
import struct
import sys


def u16(b, o): return struct.unpack_from("<H", b, o)[0]
def u32(b, o): return struct.unpack_from("<I", b, o)[0]
def u64(b, o): return struct.unpack_from("<Q", b, o)[0]


def sections(b):
    shoff, shentsize, shnum, shstrndx = u64(b, 0x28), u16(b, 0x3A), u16(b, 0x3C), u16(b, 0x3E)
    out = []
    for i in range(shnum):
        o = shoff + i * shentsize
        out.append(dict(name=u32(b, o), type=u32(b, o + 4), addr=u64(b, o + 16),
                        offset=u64(b, o + 24), size=u64(b, o + 32), link=u32(b, o + 40),
                        entsize=u64(b, o + 56)))
    strtab = out[shstrndx]
    for s in out:
        n = strtab["offset"] + s["name"]
        s["name"] = b[n:b.index(b"\0", n)].decode()
    return out


def phdrs(b):
    phoff, phentsize, phnum = u64(b, 0x20), u16(b, 0x36), u16(b, 0x38)
    return [(phoff + i * phentsize,
             dict(type=u32(b, phoff + i * phentsize), flags=u32(b, phoff + i * phentsize + 4),
                  offset=u64(b, phoff + i * phentsize + 8), vaddr=u64(b, phoff + i * phentsize + 16),
                  filesz=u64(b, phoff + i * phentsize + 32)))
            for i in range(phnum)]


def symbol_entry(b, name):
    """The file offset of SYM's entry in `.symtab`."""
    secs = sections(b)
    symtab = next(s for s in secs if s["type"] == 2)
    strtab = secs[symtab["link"]]
    for i in range(symtab["size"] // 24):
        o = symtab["offset"] + 24 * i
        n = strtab["offset"] + u32(b, o)
        if b[n:b.index(b"\0", n)].decode() == name:
            return o
    sys.exit(f"elfpatch: no symbol {name}")


def symbol(b, name):
    return u64(b, symbol_entry(b, name) + 8)


def file_offset(b, addr):
    for _, p in phdrs(b):
        if p["type"] == 1 and p["vaddr"] <= addr < p["vaddr"] + p["filesz"]:
            return p["offset"] + addr - p["vaddr"]
    sys.exit(f"elfpatch: {addr:#x} is not file-backed")


def relative_entry(b):
    """The file offset of the first R_X86_64_RELATIVE entry of `.rela.dyn`."""
    rela = next(s for s in sections(b) if s["name"] == ".rela.dyn")
    for i in range(rela["size"] // 24):
        o = rela["offset"] + 24 * i
        if u64(b, o + 8) & 0xFFFFFFFF == 8:
            return o
    sys.exit("elfpatch: no R_X86_64_RELATIVE entry")


def main():
    cmd, src, dst, arg = sys.argv[1:5]
    b = bytearray(open(src, "rb").read())
    if cmd == "flip":
        b[file_offset(b, symbol(b, arg))] ^= 0x01
    elif cmd == "reloc-to":
        struct.pack_into("<Q", b, relative_entry(b), symbol(b, arg) - 4)
    elif cmd == "reloc-ty":
        o = relative_entry(b)
        struct.pack_into("<Q", b, o + 8, (u64(b, o + 8) & ~0xFFFFFFFF) | int(arg))
    elif cmd == "zero-load":
        s = symbol(b, arg)
        o, _ = next((o, p) for o, p in phdrs(b) if p["type"] == 0x6474E551)
        off = file_offset(b, s)
        # PT_LOAD, R+W, with no file-backed part: a zero-filled page over SYM.
        struct.pack_into("<IIQQQQQQ", b, o, 1, 6, off & ~0xFFF, s & ~0xFFF, s & ~0xFFF,
                         0, 0x1000, 0x1000)
    elif cmd == "writable":
        s = symbol(b, arg)
        o, _ = next((o, p) for o, p in phdrs(b)
                    if p["type"] == 1 and p["vaddr"] <= s < p["vaddr"] + p["filesz"])
        struct.pack_into("<I", b, o + 4, u32(b, o + 4) | 2)
    elif cmd == "sym-size":
        o = symbol_entry(b, arg)
        struct.pack_into("<Q", b, o + 16, u64(b, o + 16) + 1)
    elif cmd == "sym-addr":
        o = symbol_entry(b, arg)
        struct.pack_into("<Q", b, o + 8, u64(b, o + 8) + 1)
    elif cmd == "sym-type":
        o = symbol_entry(b, arg)
        b[o + 4] = (b[o + 4] & 0xF0) | 1
    elif cmd == "sym-bind":
        o = symbol_entry(b, arg)
        b[o + 4] = (1 << 4) | (b[o + 4] & 0x0F)
        b[o + 5] = 0
    elif cmd == "dyn-tag":
        dyn = next(s for s in sections(b) if s["type"] == 6)
        o = next(dyn["offset"] + 16 * i for i in range(dyn["size"] // 16)
                 if u64(b, dyn["offset"] + 16 * i) == 21)
        struct.pack_into("<Q", b, o, int(arg))
    else:
        sys.exit(f"elfpatch: unknown command {cmd}")
    open(dst, "wb").write(b)


main()
