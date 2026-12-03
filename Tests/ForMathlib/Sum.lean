/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ForMathlib.Data.Sum.Basic
import ForMathlib.Order.Setoid.FiniteGeneratedDecidable

/-!
# Sum equality over genuinely identified quotient representatives

The quotient identifies different finite representatives. Kernel computation must decide
equality after adding either sum tag, without needing that equality to be definitional.
No graph implementation is imported.
-/

namespace Tests.ForMathlib.Sum

open Setoid.FiniteGenerated

private def pairs : List (Fin 3 × Fin 3) := [(0, 1)]
private abbrev Q := Carrier pairs

section Left

local instance : DecidableEq (Q ⊕ Fin 1) := Sum.decidableEq

example : (Sum.inl (map pairs 0) : Q ⊕ Fin 1) = Sum.inl (map pairs 1) := by decide
example : (Sum.inl (map pairs 0) : Q ⊕ Fin 1) ≠ Sum.inl (map pairs 2) := by decide
example : (Sum.inl (map pairs 0) : Q ⊕ Fin 1) ≠ Sum.inr 0 := by decide

/-- Deduplication also needs the reducible decision when representatives differ. -/
example : ([Sum.inl (map pairs 0), Sum.inl (map pairs 1), Sum.inr 0] :
    List (Q ⊕ Fin 1)).eraseDups.length = 2 := by decide

section Nested

local instance : DecidableEq ((Q ⊕ Fin 1) ⊕ Q) := Sum.decidableEq

example : (Sum.inl (Sum.inl (map pairs 0)) : (Q ⊕ Fin 1) ⊕ Q) =
    Sum.inl (Sum.inl (map pairs 1)) := by decide
example : (Sum.inr (map pairs 0) : (Q ⊕ Fin 1) ⊕ Q) = Sum.inr (map pairs 1) := by decide

end Nested
end Left

section Right

local instance : DecidableEq (Fin 1 ⊕ Q) := Sum.decidableEq

example : (Sum.inr (map pairs 0) : Fin 1 ⊕ Q) = Sum.inr (map pairs 1) := by decide
example : (Sum.inr (map pairs 0) : Fin 1 ⊕ Q) ≠ Sum.inr (map pairs 2) := by decide
example : (Sum.inl 0 : Fin 1 ⊕ Q) ≠ Sum.inr (map pairs 0) := by decide

end Right

end Tests.ForMathlib.Sum
