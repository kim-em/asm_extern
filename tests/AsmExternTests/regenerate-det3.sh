#!/bin/sh
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Regenerates Det3.s from Det3.c. The committed file was produced by clang 15.0.7, with the flags
# of examples/SipHash/regenerate.sh. Nothing else is changed: the file is read as is.
set -eu
cd "$(dirname "$0")"
${CLANG:-clang} -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S Det3.c -o Det3.s
