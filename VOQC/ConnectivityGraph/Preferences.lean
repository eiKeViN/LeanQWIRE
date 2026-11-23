/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.ConnectivityGraph.SearchCorrectness
public import Mathlib.Data.List.Sort

/-! # Complete distance-ranked hardware preference lists -/

@[expose] public section
namespace VOQC.ConnectivityGraph

def distanceCost {n} (g : VOQC.ConnectivityGraph n) (a b : Fin n) : Nat :=
  match g.getPath a b with
  | some p => p.length
  | none => n+1

/-- Every other physical position, ranked by checked shortest-path length. -/
def nearby {n} (g : VOQC.ConnectivityGraph n) (a : Fin n) : List (Fin n) :=
  (g.ordering (some a)).mergeSort (fun x y => decide (g.distanceCost a x ≤ g.distanceCost a y))

@[simp] theorem mem_nearby {n} (g : VOQC.ConnectivityGraph n) (a v : Fin n) :
    v ∈ g.nearby a ↔ v ≠ a := by simp [nearby]

theorem nearby_nodup {n} (g : VOQC.ConnectivityGraph n) (a : Fin n) :
    (g.nearby a).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (g.ordering_nodup (some a))

theorem nearby_sorted {n} (g : VOQC.ConnectivityGraph n) (a : Fin n) :
    (g.nearby a).Pairwise (fun x y => g.distanceCost a x ≤ g.distanceCost a y) := by
  have h := List.pairwise_mergeSort (le := fun x y : Fin n =>
    decide (g.distanceCost a x ≤ g.distanceCost a y))
    (fun x y z hxy hyz => by
      simpa using Nat.le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz))
    (fun x y => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _) (g.ordering (some a))
  simpa only [nearby, decide_eq_true_eq] using h

def center (n : Nat) (hn : 0 < n) : Fin n := ⟨n/2, Nat.div_lt_self hn (by decide)⟩

/-- Initially prefer a central position; subsequently prefer unused positions nearest the anchor. -/
def preferences {n} (g : VOQC.ConnectivityGraph n) (avoid : Option (Fin n)) : List (Fin n) :=
  match avoid with
  | some a => g.nearby a
  | none => if hn : 0 < n then center n hn :: g.nearby (center n hn) else []

/-- Preference order may change; the source coverage/exclusion contract is exact. -/
theorem preferences_valid {n} (g : VOQC.ConnectivityGraph n) (avoid : Option (Fin n)) (v : Fin n) :
    v ∈ g.preferences avoid ↔ some v ≠ avoid := by
  cases avoid with
  | some a => simp [preferences]
  | none =>
    by_cases hn : 0 < n
    · simp [preferences, hn]
      exact Classical.em _
    · have hz : n = 0 := by omega
      subst n
      exact Fin.elim0 v

end VOQC.ConnectivityGraph
