/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean
import TensorLean.Tactic

/-! Public rule automation with independently distinguishable occurrence results. -/

namespace TensorLean.Tests.Automation

open TensorLean

section Semantic

variable {G A R : Type*} [DecidableEq A] [CommSemiring R]
  (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
  (x y : G)

private def box (x : G) : AProp G 1 1 := .generator x 1 1

/-- The two branches have different ordered output positions. -/
example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (.stack (box x) (box x)) (.stack (box x) (box y)) := by
  fail_if_success (tensor_rw rule at lhs occurrence 0; tensor_smc)
  tensor_rw rule at lhs occurrence 1
  tensor_smc

example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (.stack (box x) (box y)) (.stack (box x) (box x)) := by
  tensor_rw rule at rhs occurrence 1
  tensor_smc

example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (.stack (box y) (box y)) (.stack (box y) (box x)) := by
  tensor_rw ← rule at lhs occurrence 1
  tensor_smc

example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (.stack (box y) (box x)) (.stack (box y) (box y)) := by
  tensor_rw ← rule at rhs occurrence 1
  tensor_smc

/-- The omitted-side form tries the other side when the pattern is absent on the left. -/
example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (box y) (box x) := by
  tensor_rw rule
  tensor_smc

/-- Missing occurrences and unproved rules fail without consuming the goal. -/
example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (box x) (box y) := by
  fail_if_success tensor_rw rule at lhs occurrence 10
  fail_if_success tensor_rw True.intro
  fail_if_success tensor_rw rule at nowhere
  tensor_rw rule at lhs
  tensor_smc

/-- The selected pair crosses stack/composition boundaries and the explicit swap. -/
example (involution : AProp.SemanticEq d I (.compose (box x) (box x)) (.identity 1)) :
    AProp.SemanticEq d I
      (.compose (.compose (.stack (box x) (.identity 1)) (.swap 1 1))
        (.stack (.identity 1) (box x))) (.swap 1 1) := by
  tensor_rw involution at lhs
  tensor_smc

/-- Serial rewriting can be repeated with the same proof and fresh occurrences. -/
example (rule : AProp.SemanticEq d I (box x) (box y)) :
    AProp.SemanticEq d I (.compose (box x) (box x)) (.compose (box y) (box y)) := by
  tensor_rw rule at lhs
  tensor_rw rule at lhs
  tensor_smc

end Semantic

section Theory

variable {G A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)
  (sig : Theory.Signature G) (x y : G)

/-- Abstract rule proofs remain in the generated theory across rewriting. -/
example (declared : sig.rules (.generator x 1 1) (.generator y 1 1)) :
    Theory.Equivalent d sig
      (.stack (.generator x 1 1) (.generator x 1 1))
      (.stack (.generator x 1 1) (.generator y 1 1)) := by
  have rule := Theory.rules_hold d sig declared
  tensor_rw rule at lhs occurrence 1
  guard_target =~ Theory.Equivalent d sig _ _
  tensor_smc

end Theory

end TensorLean.Tests.Automation
