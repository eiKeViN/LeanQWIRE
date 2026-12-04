/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Theory
import TensorLean.Tactic.Congruence

/-! Syntax congruence works with symbolic sizes and without a duplicate-free domain. -/

namespace TensorLean.Tests.Congruence

variable {G A R : Type*} [DecidableEq A] [Semiring R] {n m k : ℕ}
  (d : Domain A) (I : G → List A → List A → R)
  (t u : AProp G n m) (s : AProp G m k) (h : AProp.SemanticEq d I t u)

example : AProp.SemanticEq d I (.compose t s) (.compose u s) := by
  tensor_subst h at lhs
  tensor_smc

example : AProp.SemanticEq d I (.stack t t) (.stack t u) := by
  tensor_subst h at lhs occurrence 1
  tensor_smc

example : AProp.SemanticEq d I (.compose t s) (.compose u s) := by
  tensor_subst ← h at rhs
  tensor_smc

example : AProp.SemanticEq d I (.compose u s) (.compose t s) := by
  tensor_subst h
  tensor_smc

example : AProp.SemanticEq d I (.compose t s) (.compose u s) := by
  fail_if_success tensor_subst h at lhs occurrence 1
  fail_if_success tensor_subst True.intro
  tensor_subst h
  tensor_smc

example {A G : Type*} [DecidableEq A] (d : Domain A) (sig : Theory.Signature G)
    {n m k : ℕ} (t u : AProp G n m) (s : AProp G m k)
    (h : Theory.Equivalent d sig t u) :
    Theory.Equivalent d sig (.compose t s) (.compose u s) := by
  tensor_subst h
  guard_target =~ Theory.Equivalent d sig (.compose u s) (.compose u s)
  tensor_smc

end TensorLean.Tests.Congruence
