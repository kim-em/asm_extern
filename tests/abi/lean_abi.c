/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
*/

/*
The facts of `lean.h` and of the C ABI that asm_external relies on, as static assertions,
compiled by `tests/abi/run.sh` with the toolchain's C compiler (`leanc`, as Lake compiles Lean's
C) against the toolchain's `lean.h`.

Today these are the scalar types of the integer profile (`docs/soundness.md` §10, B7 and B9 of
§3.3) and the boxing conventions that the reader and the image check take for granted: the reader
requires every routine's final signature to consist of unboxed scalars, and the image check
compares each caller's prototype with the one derived from it, so a call through a closure or a
partial application goes through the `_boxed` wrapper that Lean's C backend writes, which unboxes
each argument and boxes the result with the primitives below. Since milestone 8 it also holds
the layout of the borrowed objects that `float-v1` routines read (`docs/objects.md` §2): the
offsets of the fields in the footprint of each admitted object type. The header's bit-fields
(`m_rc`, `m_cs_sz`, `m_other`, `m_tag`) are outside every footprint and nothing relies on them,
beyond the header's size.

Each assertion has a number. `run.sh` also compiles this file once per number `N` with
`-DABI_NEGATE=N`, which negates assertion `N` only, and requires that compilation to fail with
that assertion's message: so every assertion is compiled, and is not vacuous.
*/

#include <lean/lean.h>
#include <float.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

#ifndef ABI_NEGATE
#define ABI_NEGATE 0
#endif

#define ABI_ASSERT(n, cond, msg) \
  _Static_assert((ABI_NEGATE == (n)) ? !(cond) : (cond), "abi " #n ": " msg)

/* `_Generic` selects 1 exactly when `e` has type `T` (after lvalue conversion). */
#define ABI_HAS_TYPE(e, T) _Generic((e), T: 1, default: 0)

/* --- The platform: LP64 x86-64 (§3.4, the configuration probe). --- */

ABI_ASSERT(1, CHAR_BIT == 8, "a byte is 8 bits");
ABI_ASSERT(2, sizeof(void *) == 8, "pointers are 64 bits (LP64)");

/* --- The scalar types of the integer profile (§10): width, and unsigned. --- */

ABI_ASSERT(3, sizeof(uint8_t) == 1 && (uint8_t)-1 == 0xFFu, "uint8_t is unsigned 8-bit (UInt8, Bool)");
ABI_ASSERT(4, sizeof(uint16_t) == 2 && (uint16_t)-1 == 0xFFFFu, "uint16_t is unsigned 16-bit (UInt16)");
ABI_ASSERT(5, sizeof(uint32_t) == 4 && (uint32_t)-1 == 0xFFFFFFFFu,
           "uint32_t is unsigned 32-bit (UInt32)");
ABI_ASSERT(6, sizeof(uint64_t) == 8 && (uint64_t)-1 == 0xFFFFFFFFFFFFFFFFull,
           "uint64_t is unsigned 64-bit (UInt64)");
/* `USize` is `size_t` (§2.4, B7): 64 bits, so `System.Platform.numBits = 64`. */
ABI_ASSERT(7, sizeof(size_t) * CHAR_BIT == 64 && (size_t)-1 == 0xFFFFFFFFFFFFFFFFull,
           "size_t is unsigned 64-bit (USize)");
/* §10: on LP64, `uint64_t` and `size_t` are the same type; the checks still compare spellings. */
ABI_ASSERT(8, ABI_HAS_TYPE((size_t)0, uint64_t), "size_t and uint64_t are the same type");

/* --- `Bool` is passed and returned as `uint8_t` (`instSysVScalarBool`, B9). --- */

/* lean.h's own `Bool`-valued primitives return `uint8_t`, as Lean's C backend lowers `Bool`. */
ABI_ASSERT(9, ABI_HAS_TYPE(&lean_nat_dec_eq, uint8_t (*)(b_lean_obj_arg, b_lean_obj_arg)),
           "Bool-valued primitives return uint8_t (lean_nat_dec_eq)");
ABI_ASSERT(10, ABI_HAS_TYPE(&lean_is_scalar, uint8_t (*)(lean_object *)),
           "lean_is_scalar returns uint8_t");

/* --- Boxing, as the `_boxed` wrappers use it. --- */

/* `UInt8`, `UInt16` and `Bool` are boxed as small scalars, `lean_box(size_t)` and
   `lean_unbox`, which keep 63 bits: enough for 16. */
ABI_ASSERT(11, ABI_HAS_TYPE(&lean_box, lean_object *(*)(size_t)), "lean_box takes a size_t");
ABI_ASSERT(12, ABI_HAS_TYPE(&lean_unbox, size_t (*)(lean_object *)), "lean_unbox returns a size_t");
ABI_ASSERT(13, sizeof(size_t) * CHAR_BIT - 1 >= 16, "a small scalar holds 16 bits");
/* `UInt32`: `lean_box_uint32` and `lean_unbox_uint32`, which on a 64-bit platform are
   `lean_box` and `lean_unbox` (lean.h tests `sizeof(void*) == 4`). */
ABI_ASSERT(14, ABI_HAS_TYPE(&lean_box_uint32, lean_obj_res (*)(uint32_t)),
           "lean_box_uint32 takes a uint32_t");
ABI_ASSERT(15, ABI_HAS_TYPE(&lean_unbox_uint32, uint32_t (*)(b_lean_obj_arg)),
           "lean_unbox_uint32 returns a uint32_t");
ABI_ASSERT(16, sizeof(size_t) * CHAR_BIT - 1 >= 32, "a small scalar holds 32 bits (UInt32)");
/* `UInt64` and `USize` are boxed in a constructor object with one scalar field. */
ABI_ASSERT(17, ABI_HAS_TYPE(&lean_box_uint64, lean_obj_res (*)(uint64_t)),
           "lean_box_uint64 takes a uint64_t");
ABI_ASSERT(18, ABI_HAS_TYPE(&lean_unbox_uint64, uint64_t (*)(b_lean_obj_arg)),
           "lean_unbox_uint64 returns a uint64_t");
ABI_ASSERT(19, ABI_HAS_TYPE(&lean_box_usize, lean_obj_res (*)(size_t)),
           "lean_box_usize takes a size_t");
ABI_ASSERT(20, ABI_HAS_TYPE(&lean_unbox_usize, size_t (*)(b_lean_obj_arg)),
           "lean_unbox_usize returns a size_t");

/* --- The layout of borrowed objects (milestone 8, `docs/objects.md` §2). --- */

/* The header is eight bytes, so the fields of every object start at offset 8. */
ABI_ASSERT(21, sizeof(lean_object) == 8, "the object header is 8 bytes");
ABI_ASSERT(22, _Alignof(lean_object) <= 8, "the object header needs at most 8-byte alignment");
/* `ByteArray` is a `lean_sarray_object` with one-byte elements (`leanByteArray`): `m_size` at
   offset 8, eight bytes, unsigned; the elements from offset 24. */
ABI_ASSERT(23, offsetof(lean_sarray_object, m_size) == 8, "lean_sarray_object.m_size is at offset 8");
ABI_ASSERT(24, ABI_HAS_TYPE(((lean_sarray_object *)0)->m_size, size_t),
           "lean_sarray_object.m_size is a size_t");
ABI_ASSERT(25, offsetof(lean_sarray_object, m_capacity) == 16,
           "lean_sarray_object.m_capacity is at offset 16");
ABI_ASSERT(26, offsetof(lean_sarray_object, m_data) == 24,
           "lean_sarray_object.m_data is at offset 24");
ABI_ASSERT(27, ABI_HAS_TYPE(((lean_sarray_object *)0)->m_data[0], uint8_t),
           "lean_sarray_object.m_data has byte elements");
/* lean.h reads a `ByteArray`'s size and bytes through these fields. */
ABI_ASSERT(28, ABI_HAS_TYPE(&lean_sarray_size, size_t (*)(b_lean_obj_arg)),
           "lean_sarray_size returns a size_t");
ABI_ASSERT(29, ABI_HAS_TYPE(&lean_sarray_cptr, uint8_t *(*)(lean_object *)),
           "lean_sarray_cptr returns a pointer to bytes");
/* `FloatArray` is a `lean_sarray_object` with eight-byte `double` elements (`leanFloatArray`):
   element `i` at offset `24 + 8 * i`, an IEEE binary64 encoding stored little-endian, the words
   of the model's `wordBytes`. */
ABI_ASSERT(30, sizeof(double) == 8 && _Alignof(double) <= 8, "double is 8 bytes, 8-aligned at most");
ABI_ASSERT(31, DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024 && DBL_MIN_EXP == -1021,
           "double is IEEE binary64");
ABI_ASSERT(32, __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "values are stored little-endian");
ABI_ASSERT(33, ABI_HAS_TYPE(&lean_float_array_cptr, double *(*)(b_lean_obj_arg)),
           "lean_float_array_cptr returns a pointer to doubles");

/* `String` is a `lean_string_object` (`leanString`): `m_size` (the bytes and the terminating NUL)
   at offset 8, `m_length` (the number of characters) at offset 24, both `size_t`, and the UTF-8
   bytes from offset 32. */
ABI_ASSERT(34, offsetof(lean_string_object, m_size) == 8, "lean_string_object.m_size is at offset 8");
ABI_ASSERT(35, offsetof(lean_string_object, m_capacity) == 16,
           "lean_string_object.m_capacity is at offset 16");
ABI_ASSERT(36, offsetof(lean_string_object, m_length) == 24,
           "lean_string_object.m_length is at offset 24");
ABI_ASSERT(37, offsetof(lean_string_object, m_data) == 32,
           "lean_string_object.m_data is at offset 32");
ABI_ASSERT(38, ABI_HAS_TYPE(((lean_string_object *)0)->m_size, size_t) &&
                   ABI_HAS_TYPE(((lean_string_object *)0)->m_length, size_t),
           "lean_string_object.m_size and m_length are size_t");
ABI_ASSERT(39, sizeof(((lean_string_object *)0)->m_data[0]) == 1,
           "lean_string_object.m_data has byte elements");
/* lean.h reads a `String`'s byte size, length and bytes through these fields. */
ABI_ASSERT(40, ABI_HAS_TYPE(&lean_string_size, size_t (*)(b_lean_obj_arg)) &&
                   ABI_HAS_TYPE(&lean_string_len, size_t (*)(b_lean_obj_arg)),
           "lean_string_size and lean_string_len return a size_t");
ABI_ASSERT(41, ABI_HAS_TYPE(&lean_string_cstr, char const *(*)(b_lean_obj_arg)),
           "lean_string_cstr returns a pointer to the bytes");

/* An `Array` is a `lean_array_object` (`leanArray`): `m_size` at offset 8, a `size_t`, and the
   element words, `lean_object*`, from offset 24. A boxed `UInt64` or `Float` (`boxedWord`) is a
   constructor object with no object fields, whose scalar field is at offset 8 (`m_objs`,
   followed by no objects); a `UInt32` box on a 64-bit platform is `lean_box`, a scalar. */
ABI_ASSERT(42, offsetof(lean_array_object, m_size) == 8, "lean_array_object.m_size is at offset 8");
ABI_ASSERT(43, ABI_HAS_TYPE(((lean_array_object *)0)->m_size, size_t),
           "lean_array_object.m_size is a size_t");
ABI_ASSERT(44, offsetof(lean_array_object, m_capacity) == 16,
           "lean_array_object.m_capacity is at offset 16");
ABI_ASSERT(45, offsetof(lean_array_object, m_data) == 24,
           "lean_array_object.m_data is at offset 24");
ABI_ASSERT(46, ABI_HAS_TYPE(((lean_array_object *)0)->m_data[0], lean_object *),
           "lean_array_object.m_data has lean_object* elements");
ABI_ASSERT(47, offsetof(lean_ctor_object, m_objs) == 8 && sizeof(lean_ctor_object) == 8,
           "a constructor's fields start at offset 8");
ABI_ASSERT(48, ABI_HAS_TYPE(&lean_box_uint64, lean_obj_res (*)(uint64_t)) &&
                   ABI_HAS_TYPE(&lean_box_float, lean_obj_res (*)(double)),
           "lean_box_uint64 and lean_box_float box into an object");
ABI_ASSERT(49, ABI_HAS_TYPE(&lean_box_uint32, lean_obj_res (*)(uint32_t)) && sizeof(void *) == 8,
           "lean_box_uint32 takes its 64-bit branch (lean_box)");

/* The number of assertions, for `run.sh`. */
#define ABI_ASSERTIONS 49
_Static_assert(ABI_NEGATE >= 0 && ABI_NEGATE <= ABI_ASSERTIONS, "abi: ABI_NEGATE names no assertion");
