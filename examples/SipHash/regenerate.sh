#!/bin/sh
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Regenerates siphash13.s from siphash13.c. The committed file was produced by clang 15.0.7.
# `-fno-asynchronous-unwind-tables` drops the `.cfi_*` directives, `-fno-addrsig` the `.addrsig`
# directive (which `include_asm` rejects), and `-fno-ident` the `.ident` line naming the compiler
# build. Nothing else is changed: the file is read as is.
set -eu
cd "$(dirname "$0")"
${CLANG:-clang} -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S siphash13.c -o siphash13.s
