/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Tactic
import Tests.TensorLean.TheoryConsumer

/-!
# Independent structural-tactic consumers

The structural solver is one-sided: an equation can hold in the generated scalar theory
even though its graphs are not isomorphic. Failed search leaves the true goal available
for the independently proved scalar-theory argument.
-/

namespace TensorLean.Tests.TacticConsumer

open TensorLean

private def noRules : Theory.Signature ℕ where
  labels := ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  rules := fun _ _ => False

/-- A structural solver rejects a true scalar equation without asserting inequivalence. -/
example : Theory.Equivalent (⟨[7]⟩ : Domain ℕ) noRules
    (.compose (.cup 1) (.cap 1)) (.identity 0) := by
  have hd : (⟨[7]⟩ : Domain ℕ).WellFormed := by simp [Domain.WellFormed]
  fail_if_success tensor_smc
  exact TheoryConsumer.singleton_loop_equivalent 7 noRules

private def branches {G : Type*} (a l r : G) : AProp G 2 2 :=
  .stack (.compose (.generator a 1 1) (.generator l 1 1))
    (.compose (.generator a 1 1) (.generator r 1 1))

private def changedRight {G : Type*} (a b l r : G) : AProp G 2 2 :=
  .stack (.compose (.generator a 1 1) (.generator l 1 1))
    (.compose (.generator b 1 1) (.generator r 1 1))

variable {G A R : Type*} [DecidableEq A] [CommSemiring R]
  (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
  (a b l r : G)
  (rule : AProp.SemanticEq d I (.generator a 1 1) (.generator b 1 1))

/-- Distinct branch markers make the second occurrence observably different from the first. -/
example : AProp.SemanticEq d I (branches a l r) (changedRight a b l r) := by
  tensor_rw rule at lhs occurrence 1
  tensor_smc

/-- Reversing a rule on the right side restores precisely the selected original branch. -/
example : AProp.SemanticEq d I (branches a l r) (changedRight a b l r) := by
  tensor_rw ← rule at rhs occurrence 0
  tensor_smc

/-- The left side has only occurrence zero, so occurrence one must fall back to the right. -/
example : AProp.SemanticEq d I (changedRight a b l r) (branches a l r) := by
  tensor_rw rule occurrence 1
  tensor_smc

/-- Failed occurrence search leaves the original goal available to ordinary congruence. -/
example : AProp.SemanticEq d I (branches a l r) (changedRight a b l r) := by
  fail_if_success tensor_rw rule at lhs occurrence 2
  exact Tensor.stack_congr (Tensor.EqOn.refl d _)
    (Tensor.compose_congr rule (Tensor.EqOn.refl d _))

end TensorLean.Tests.TacticConsumer
