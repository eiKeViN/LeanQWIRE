/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.CliffordT

/-! Public consumers of the one-rule Clifford+T theory and its actual complex model. -/

namespace TensorLean.Tests.Examples.CliffordT

open TensorLean TensorLean.Examples.CliffordT

example (g : Gate) : finToGate (gateToFin g) = g := finToGate_gateToFin g
example (i : Fin 4) : gateToFin (finToGate i) = i := gateToFin_finToGate i

example : gateInterpretation .phase [true] [true] = Complex.I := rfl
example : gateInterpretation .phase [false] [true] = 0 := rfl
example : gateInterpretation .cnot [true, false] [true, true] = 1 := rfl
example : gateInterpretation .cnot [true, false] [false, true] = 0 := rfl
example : gateInterpretation .t [true] [true] =
    (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * Complex.I := rfl

/-- Fixed-arity source generators are zero outside their original arities. -/
example : gateInterpretation .hadamard [] [false, false] = 0 := rfl
example : gateInterpretation .t [false, false] [true] = 0 := rfl
example : gateInterpretation .cnot [false] [false] = 0 := rfl

example : AProp.SemanticEq boolDomain gateInterpretation (.compose ah ah) (.identity 1) := H_H

example : Theory.Equivalent boolDomain signature (.compose h h) (.identity 1) :=
  H_H_syntax boolDomain

example : AProp.SemanticEq boolDomain model.interpretation
    (.compose (.compose (.stack h (.identity 1)) (.swap 1 1))
      (.stack (.identity 1) h)) (.swap 1 1) :=
  model.sound (test_rewrite_syntax boolDomain boolDomain_wellFormed)

example : AProp.SemanticEq boolDomain gateInterpretation
    (.compose (.compose (.stack ah (.identity 1)) (.swap 1 1))
      (.stack (.identity 1) ah)) (.swap 1 1) := test_rewrite_semantics

/-- Extra concrete gates do not silently become new presentation equations. -/
example (n m : ℕ) : signature.rules (n := n) (m := m) =
    Theory.rulesOfList [involutionRule] (n := n) (m := m) := rfl

end TensorLean.Tests.Examples.CliffordT
