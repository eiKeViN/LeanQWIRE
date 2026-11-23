/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.ConnectivityGraph.SearchCorrectness
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Standard hardware topologies and verified path availability -/

@[expose] public section
namespace VOQC.ConnectivityGraph

/-- A ring retains every line edge, adding the endpoint wraparound connection. -/
theorem line_le_ring (n : Nat) : (line n).toSimpleGraph ≤ (ring n).toSimpleGraph := by
  intro a b h
  change (line n).adjacent a b = true at h
  change (ring n).adjacent a b = true
  simp only [adjacent, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h.2 with
  | inl he => exact Or.inl (by simp [ring, he])
  | inr he => exact Or.inr (by simp [ring, he])

theorem ring_getPath_complete {n} (a b : Fin n) : ((ring n).getPath a b).isSome = true := by
  apply getPath_of_reachable
  have hp : (line n).toSimpleGraph.Preconnected := by
    rw [line_toSimpleGraph]
    exact SimpleGraph.preconnected_pathGraph n
  exact (SimpleGraph.Preconnected.mono (line_le_ring n) hp) a b

/-- The row-major grid is Mathlib's box product of the two finite path graphs. -/
def gridIso (rows cols : Nat) :
    (grid rows cols).toSimpleGraph ≃g
      (SimpleGraph.pathGraph rows □ SimpleGraph.pathGraph cols) := by
  refine ⟨finProdFinEquiv.symm, ?_⟩
  intro a b
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  simp only [Fin.ext_iff]
  change (((a.val / cols + 1 = b.val / cols ∨ b.val / cols + 1 = a.val / cols) ∧ a.val % cols = b.val % cols) ∨
    ((a.val % cols + 1 = b.val % cols ∨ b.val % cols + 1 = a.val % cols) ∧ a.val / cols = b.val / cols)) ↔
      (grid rows cols).adjacent a b = true
  by_cases hab : a = b
  · subst b
    simp [adjacent]
  · simp [grid, adjacent, hab]
    omega

theorem grid_getPath_complete {rows cols} (a b : Fin (rows*cols)) :
    ((grid rows cols).getPath a b).isSome = true := by
  apply getPath_of_reachable
  have hp := (SimpleGraph.preconnected_pathGraph rows).boxProd (SimpleGraph.preconnected_pathGraph cols)
  exact ((gridIso rows cols).preconnected_iff.mpr hp) a b

theorem allToAll_getPath_complete {n} (a b : Fin n) :
    ((allToAll n).getPath a b).isSome = true := by
  by_cases hab : a = b
  · subst b
    apply getPath_complete _ a a [a]
    simp [ValidPath]
  · apply getPath_complete _ a b [a,b]
    simp [ValidPath, List.isChain_cons, hab]

end VOQC.ConnectivityGraph
