/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.Frobenius

/-! Public noncommutative Frobenius consumers and presentation boundaries. -/

namespace TensorLean.Tests.FrobeniusExamples

open TensorLean TensorLean.Examples

example : Frobenius.presentation.length = 7 := rfl

/-- The source algebra's derived cup is not the primitive syntax constructor. -/
example : Frobenius.cup ≠ (.cup 1 : AProp Frobenius.Generator 0 2) := by
  intro h
  cases h

example : Frobenius.cap ≠ (.cap 1 : AProp Frobenius.Generator 2 0) := by
  intro h
  cases h

/-- Both derived snake equations are available without assuming commutativity. -/
example {A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed) :
    Theory.Equivalent d Frobenius.signature
      (Frobenius.parallel (.compose (Frobenius.parallel Frobenius.cup (.identity 1)) (Frobenius.parallel (.identity 1) Frobenius.cap))
        (.compose (Frobenius.parallel (.identity 1) Frobenius.cup) (Frobenius.parallel Frobenius.cap (.identity 1))))
      (Frobenius.parallel (.identity 1) (.identity 1)) :=
  (Frobenius.yankL d hd).stack (Frobenius.yankR d hd)

/-- The doubled laws reuse the same seven source equations. -/
example {A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed) :
    Theory.Equivalent d Frobenius.signature
      (.compose (Frobenius.parallel Frobenius.unit2 (.identity 2)) Frobenius.multiplication2) (.identity 2) :=
  Frobenius.unitL2 d hd

end TensorLean.Tests.FrobeniusExamples
