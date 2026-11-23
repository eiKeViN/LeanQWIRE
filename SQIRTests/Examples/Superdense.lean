/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Superdense
public import SQIR.Syntax.Frontend

/-! # SQIR superdense-coding regressions -/
@[expose] public section
namespace SQIRTests.Superdense
open SQIR SQIR.Examples.Superdense

/-- Both encoding bits act on Alice's wire in X-then-Z order. -/
theorem source_order : (circuit true true).erase =
    [.h 0, .cx 0 1, .x 0, .z 0, .cx 0 1, .h 0] := by decide

example (a b : Bool) :
    Complex.normSq ((circuit a b).toNative.matrix.val.mulVec input ![a,b]) = 1 := by
  rw [Circuit.matrix_toNative]
  exact success_probability a b

example : (circuit true false).channel (Program.pureDensity input) =
    Program.pureDensity (output true false) := channel_correct true false

end SQIRTests.Superdense
