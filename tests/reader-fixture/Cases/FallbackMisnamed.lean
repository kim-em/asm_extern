/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: a fallback wrapper exported as another routine's fallback symbol

`x._asm_fallback`, exported as the fallback symbol of `y`. -/

namespace Cases.FallbackMisnamed

@[export asm_extern__fallback_Cases_FallbackMisnamed_y]
def x._asm_fallback (r : ByteArray) : ByteArray := r

end Cases.FallbackMisnamed
