/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Reduction.Postprocess

/-! # Classical factor extraction, obstructions, and modular execution -/
namespace SQIRTests.ShorPostprocess
open SQIR.Shor

example : factor 2 15 4 = some 3 := by decide
example : factorMod 2 15 4 = some 3 := by decide

/-- A wrong order candidate can still yield a valid factor; soundness is independent of recovery. -/
example : factorMod 2 15 6 = some 3 := by decide

/-- A multiple of the true order can fail; a nonzero accepted exponent is not automatically enough. -/
example : factorMod 2 15 8 = none := by decide

/-- The minus-one obstruction rejects both improper gcd outputs. -/
example : factorMod 14 15 2 = none := by decide
example : factor 2 15 0 = none := by decide
example : factor 2 0 4 = none := by decide
example : factor 2 1 4 = none := by decide

/-- Bounded modular arithmetic handles a large candidate without constructing its enormous power. -/
example : factorMod 2 15 4000004 = some 3 := by decide

example (a N r d : Nat) (h : factor a N r = some d) :
    1 < d ∧ d < N ∧ d ∣ N := factor_sound h

example : firstFactor 2 15 [0,8,6] = some 3 := by decide
example : ProperFactor 15 3 := factor_sound (by decide : factor 2 15 6 = some 3)

end SQIRTests.ShorPostprocess
