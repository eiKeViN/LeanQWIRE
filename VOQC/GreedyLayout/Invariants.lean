/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import VOQC.GreedyLayout.Basic

/-! # Intermediate greedy-placement invariants -/

@[expose] public section
namespace VOQC.GreedyLayout

/-- Each processed interaction assigns both endpoints, including already allocated endpoints. -/
theorem interaction_assigned {n} (prefs : Preferences n) (s : State n) (p : Fin n × Fin n) :
    (interaction prefs s p).assigned = insert p.2 (insert p.1 s.assigned) := by
  unfold interaction
  dsimp only
  split_ifs <;> simp_all [allocate_assigned, Finset.insert_comm]

/-- Existing assignments survive every interaction, rather than being repaired only at completion. -/
theorem interaction_preserves {n} (prefs : Preferences n) (s : State n)
    (p : Fin n × Fin n) (q : Fin n) (hq : q ∈ s.assigned) :
    (interaction prefs s p).layout q = s.layout q := by
  unfold interaction
  dsimp only
  split_ifs
  · rfl
  · exact allocate_preserves _ _ _ _ hq
  · exact allocate_preserves _ _ _ _ hq
  · rw [allocate_preserves _ _ _ _ (by simp [hq])]
    exact allocate_preserves _ _ _ _ hq

theorem build_preserves {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n)
    (s : State n) (q : Fin n) (hq : q ∈ s.assigned) :
    (build pairs prefs s).layout q = s.layout q := by
  induction pairs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change (build ps prefs (interaction prefs s p)).layout q = s.layout q
    rw [ih (interaction prefs s p) (by simp [interaction_assigned, hq])]
    exact interaction_preserves prefs s p q hq

/-- The assigned set records exactly the logical resources seen in the CNOT interaction stream. -/
theorem build_assigned {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n) (s : State n) :
    (build pairs prefs s).assigned =
      s.assigned ∪ (pairs.flatMap (fun p => [p.1,p.2])).toFinset := by
  induction pairs generalizing s with
  | nil => simp [build]
  | cons p ps ih =>
    change (build ps prefs (interaction prefs s p)).assigned = _
    rw [ih, interaction_assigned]
    ext q
    simp only [Finset.mem_union, Finset.mem_insert, List.flatMap_cons,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.notMem_empty]
    tauto

end VOQC.GreedyLayout
