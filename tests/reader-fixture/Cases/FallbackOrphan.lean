/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: a fallback wrapper of a declaration that is not a routine

`x._asm_fallback`, exported as the fallback symbol of `x`, where `x` has no certificate: the
reserved prefix is admitted only for the generated wrapper of a certified routine. -/

namespace Cases.FallbackOrphan

def x (r : ByteArray) : ByteArray := r

@[export asm_extern__fallback_Cases_FallbackOrphan_x]
def x._asm_fallback (r : ByteArray) : ByteArray := r

end Cases.FallbackOrphan
