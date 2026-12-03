/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ForMathlib.Order.Setoid.FiniteGeneratedDecidable

/-! Finite execution checks for generated equivalence classes and constrained assignments. -/

namespace Tests.ForMathlib.FiniteGenerated

open Setoid.FiniteGenerated
open scoped BigOperators

/-- A transitive chain joins all three vertices. -/
example : Fintype.card (Carrier ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3))) = 1 := by
  decide

/-- The unused third vertex survives as a separate class. -/
example : Fintype.card (Carrier ([(0, 1)] : List (Fin 3 × Fin 3))) = 2 := by
  decide

/-- Reflexive and repeated constraints never remove an independent vertex. -/
example : Fintype.card (Carrier ([(1, 1), (1, 1)] : List (Fin 3 × Fin 3))) = 3 := by
  decide

/-- Pair order and direction do not break transitive identification. -/
example : map ([(1, 2), (1, 0)] : List (Fin 3 × Fin 3)) 0 =
    map ([(1, 2), (1, 0)] : List (Fin 3 × Fin 3)) 2 := by
  decide

/-- No extra identification is introduced. -/
example : map ([(0, 1)] : List (Fin 3 × Fin 3)) 0 ≠
    map ([(0, 1)] : List (Fin 3 × Fin 3)) 2 := by
  decide

/-- The isolated class contributes its own binary choice to assignment enumeration. -/
example : Fintype.card (Carrier ([(0, 1)] : List (Fin 3 × Fin 3)) → Bool) = 4 := by
  decide

/-- After all three vertices are identified there are only two binary assignments. -/
example : Fintype.card (Carrier ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) → Bool) = 2 := by
  decide

/-- An empty graph has one empty assignment even over an empty value type. -/
example : Fintype.card (Carrier ([] : List (Fin 0 × Fin 0)) → Fin 0) = 1 := by
  decide

/-- Cached decisions retain an untouched class while merging repeated/reversed constraints. -/
example : Fintype.card
    (Carrier ([(0, 1), (2, 1), (0, 0), (1, 0)] : List (Fin 4 × Fin 4))) = 2 := by
  decide

/-- The cached table recognizes transitivity without merging an unrelated vertex. -/
example : (0, 2) ∈ relationTable ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4)) ∧
    (0, 3) ∉ relationTable ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4)) := by
  decide

/-- Consumers can transport arbitrary scalar sums through the universal assignment bridge. -/
example (f : (Fin 3 → Bool) → ℕ) :
    (∑ q : Carrier ([(0, 1)] : List (Fin 3 × Fin 3)) → Bool,
      f (q ∘ map [(0, 1)])) =
      ∑ ρ : Fin 3 → Bool, if ρ 0 = ρ 1 then f ρ else 0 := by
  simpa using sum_quotient ([(0, 1)] : List (Fin 3 × Fin 3)) f

end Tests.ForMathlib.FiniteGenerated
