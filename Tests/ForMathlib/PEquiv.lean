/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ForMathlib.Basic.PEquiv

/-!
# Incremental partial-bijection consumers

These tests use only the native mathematical extension, independently of graph syntax.
Repeated compatible assignments are accepted while source conflicts and target collisions
are rejected. Totalization distinguishes an embedding from a surjective equivalence.
-/

namespace Tests.ForMathlib.PEquiv

private def partialMap : Fin 2 ≃. Fin 3 := PEquiv.single 0 2

example : (partialMap.insertPair 0 2).map (fun p => p 0) = some (some 2) := by decide
example : (partialMap.insertPair 0 1).isSome = false := by decide
example : (partialMap.insertPair 1 2).isSome = false := by decide
example : (partialMap.insertPair 1 0).map (fun p => (p 0, p 1)) =
    some (some 2, some 0) := by decide

/-- Repeating a constraint does not consume a fresh target. -/
example : ((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 2), (0, 2), (1, 0)]).map
    (fun p => (p 0, p 1)) = some (some 2, some 0) := by decide

example : ((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 2), (1, 2)]).isSome = false :=
  by decide

/-- An isolated extra target is permitted by an embedding, but excludes equivalence. -/
example : (((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 2), (1, 0)]).bind
    PEquiv.toEmbedding?).map (fun f => (f 0, f 1)) = some (2, 0) := by decide

example : (((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 2), (1, 0)]).bind
    PEquiv.toEquiv?).isSome = false := by decide

example : partialMap.toEmbedding?.isSome = false := by decide

/-- A complete permutation uses the stored inverse, rather than selecting one. -/
example : (((⊥ : Fin 2 ≃. Fin 2).insertPairs [(0, 1), (1, 0)]).bind
    PEquiv.toEquiv?).map (fun f => (f 0, f.symm 0)) = some (1, 1) := by decide

/-- The empty partial map is already a total map from the empty source. -/
example : (⊥ : Fin 0 ≃. Fin 3).toEmbedding?.isSome = true := by decide
example : (⊥ : Fin 0 ≃. Fin 0).toEquiv?.isSome = true := by decide
example : (⊥ : Fin 0 ≃. Fin 1).toEquiv?.isSome = false := by decide

/-- The monotonicity theorem applies independently of how successful constraints were found. -/
example (p q : Nat ≃. Bool) (pairs : List (Nat × Bool))
    (h : p.insertPairs pairs = some q) : p ≤ q := PEquiv.le_of_insertPairs_eq_some h

example (p q : Nat ≃. Bool) (pairs : List (Nat × Bool))
    (h : p.insertPairs pairs = some q) (a : Nat) (b : Bool) (hab : (a, b) ∈ pairs) :
    q a = some b := PEquiv.insertPairs_eq_some_apply h hab

end Tests.ForMathlib.PEquiv
