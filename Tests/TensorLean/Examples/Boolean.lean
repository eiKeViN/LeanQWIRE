/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.Boolean

/-! Independent uses of the source Boolean presentation, without choosing matrix entries. -/

namespace TensorLean.Tests.BooleanExamples

open TensorLean TensorLean.Examples

example : Boolean.presentation.length = 10 := rfl

/-- Both active source reductions compose in an arbitrary selected-domain theory. -/
example {A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed) :
    Theory.Equivalent d Boolean.signature
      (.stack (.compose (.stack Boolean.truth Boolean.truth) Boolean.conjunction)
        (.compose (.stack Boolean.falsity Boolean.falsity) Boolean.disjunction))
      (.stack Boolean.truth Boolean.falsity) :=
  (Boolean.test d hd).stack (Boolean.test_rw d hd)

/-- Negation rules are present and can be used without a well-formedness assumption. -/
example {A : Type*} [DecidableEq A] (d : Domain A) :
    Theory.Equivalent d Boolean.signature
      (.compose (.compose Boolean.truth Boolean.negation) Boolean.negation) Boolean.truth :=
  ((Boolean.T_NEG d).compose (Theory.Equivalent.refl Boolean.negation)).trans (Boolean.F_NEG d)

example {A : Type*} [DecidableEq A] (d : Domain A) :
    Theory.Equivalent d Boolean.signature
      (.compose (.compose Boolean.falsity Boolean.negation) Boolean.negation) Boolean.falsity :=
  ((Boolean.F_NEG d).compose (Theory.Equivalent.refl Boolean.negation)).trans (Boolean.T_NEG d)

/-- Raw repeated support still admits exactly the presentation equations. -/
example : Theory.Equivalent (⟨[0, 0]⟩ : Domain ℕ) Boolean.signature
    (.compose Boolean.truth Boolean.discard) (.identity 0) := Boolean.T_disc _

/-- The examples do not require an exhaustive enumeration of their carrier. -/
example : Theory.Equivalent (⟨[0, 2]⟩ : Domain ℕ) Boolean.signature
    (.compose (.stack Boolean.truth Boolean.truth) Boolean.conjunction) Boolean.truth :=
  Boolean.test _ (by simp [Domain.WellFormed])

end TensorLean.Tests.BooleanExamples
