/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Layouts.Basic
public import VOQC.ConnectivityGraph.Basic
public import Mathlib.Data.Finset.Image

/-! # Greedy initial placement with a bijective completion invariant

Interactions are processed in source order. New logical qubits use the first unoccupied physical
preference, anchored near an already placed interaction partner. Unassigned positions are backed
by a complete permutation, so an incomplete preference list falls back safely to the logical
qubit's current free position. Existing assignments are never displaced.
-/

@[expose] public section
namespace VOQC.GreedyLayout

abbrev Preferences (n : Nat) := Option (Fin n) → List (Fin n)

structure State (n : Nat) where
  layout : VOQC.Layout n
  assigned : Finset (Fin n)

def empty (n : Nat) : State n := ⟨1, ∅⟩
def occupied {n} (s : State n) : Finset (Fin n) := s.assigned.image s.layout

/-- The partial-map view agrees with the source's None for unallocated logical resources. -/
def findPhysical {n} (s : State n) (l : Fin n) : Option (Fin n) :=
  if l ∈ s.assigned then some (s.layout l) else none

def findLogical {n} (s : State n) (p : Fin n) : Option (Fin n) :=
  if s.layout.symm p ∈ s.assigned then some (s.layout.symm p) else none

/-- Every intermediate partial layout maintains inverse lookup in both directions. -/
theorem partial_inverse {n} (s : State n) (l p : Fin n) :
    findPhysical s l = some p ↔ findLogical s p = some l := by
  by_cases hl : l ∈ s.assigned
  · simp only [findPhysical, hl, ite_true, Option.some.injEq]
    constructor
    · intro hp
      subst p
      simp [findLogical, hl]
    · intro hp
      unfold findLogical at hp
      split_ifs at hp
      simp_all
      simpa using (congrArg s.layout hp).symm
  · simp only [findPhysical, hl, ite_false, reduceCtorEq, false_iff]
    unfold findLogical
    split_ifs
    · intro hp
      simp only [Option.some.injEq] at hp
      simp_all
    · simp

def choose {n} (s : State n) (l : Fin n) (prefs : List (Fin n)) : Fin n :=
  (prefs.find? (fun p => decide (p ∉ occupied s))).getD (s.layout l)

/-- A fresh logical qubit's current backing location is always a sound fallback. -/
theorem choose_fresh {n} (s : State n) (l : Fin n) (prefs : List (Fin n))
    (hl : l ∉ s.assigned) : choose s l prefs ∉ occupied s := by
  unfold choose
  cases hf : prefs.find? (fun p => decide (p ∉ occupied s)) with
  | none =>
    simp only [Option.getD_none]
    intro hp
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hp
    exact hl ((s.layout.injective he) ▸ hq)
  | some p =>
    simp only [Option.getD_some]
    exact of_decide_eq_true (List.find?_some (p := fun q : Fin n => decide (q ∉ occupied s)) hf)

/-- A successful preference lookup identifies a genuine first available member of the list. -/
theorem choose_spec {n} (s : State n) (l p : Fin n) (prefs : List (Fin n))
    (hf : prefs.find? (fun p => decide (p ∉ occupied s)) = some p) :
    choose s l prefs = p ∧ p ∈ prefs ∧ p ∉ occupied s := by
  refine ⟨by simp only [choose, hf, Option.getD_some], List.mem_of_find?_eq_some hf, ?_⟩
  exact of_decide_eq_true (List.find?_some (p := fun q : Fin n => decide (q ∉ occupied s)) hf)

/-- Complete preferences select from the list and never use the fallback position. -/
theorem choose_mem_of_complete {n} (s : State n) (l : Fin n) (prefs : List (Fin n))
    (hl : l ∉ s.assigned) (hcomplete : ∀ p, p ∉ occupied s → p ∈ prefs) :
    choose s l prefs ∈ prefs := by
  have hfree : s.layout l ∉ occupied s := by
    intro hp
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hp
    exact hl ((s.layout.injective he) ▸ hq)
  cases hf : prefs.find? (fun p => decide (p ∉ occupied s)) with
  | some p => simpa only [choose, hf, Option.getD_some] using List.mem_of_find?_eq_some hf
  | none =>
    have hnone := List.find?_eq_none.mp hf (s.layout l) (hcomplete _ hfree)
    simp [hfree] at hnone

/-- An existing assignment is retained; otherwise place by a physical swap with a fresh slot. -/
def allocate {n} (s : State n) (l : Fin n) (prefs : List (Fin n)) : State n :=
  if l ∈ s.assigned then s else
    ⟨VOQC.Layout.swapPhysical s.layout (s.layout l) (choose s l prefs), insert l s.assigned⟩

@[simp] theorem allocate_assigned {n} (s : State n) (l : Fin n) (prefs : List (Fin n)) :
    (allocate s l prefs).assigned = insert l s.assigned := by
  unfold allocate
  split_ifs with hl
  · simp [hl]
  · rfl

/-- Processing a new logical resource never changes any previously placed resource. -/
theorem allocate_preserves {n} (s : State n) (l q : Fin n) (prefs : List (Fin n))
    (hq : q ∈ s.assigned) : (allocate s l prefs).layout q = s.layout q := by
  unfold allocate
  split_ifs with hl
  · rfl
  · have hneq : s.layout q ≠ s.layout l := by
      intro h
      exact hl ((s.layout.injective h) ▸ hq)
    have hchosen : s.layout q ≠ choose s l prefs := by
      intro he
      have hf := choose_fresh s l prefs hl
      apply hf
      exact Finset.mem_image.mpr ⟨q, hq, he⟩
    exact Equiv.swap_apply_of_ne_of_ne hneq hchosen

/-- A new logical qubit is actually placed at the preference selected by the algorithm. -/
theorem allocate_places {n} (s : State n) (l : Fin n) (prefs : List (Fin n))
    (hl : l ∉ s.assigned) : (allocate s l prefs).layout l = choose s l prefs := by
  simp [allocate, hl, VOQC.Layout.swapPhysical]

/-- Process one CNOT interaction, preferring positions near the partner already assigned. -/
def interaction {n} (prefs : Preferences n) (s : State n) (pair : Fin n × Fin n) : State n :=
  let a := pair.1
  let b := pair.2
  if a ∈ s.assigned then
    if b ∈ s.assigned then s else allocate s b (prefs (some (s.layout a)))
  else if b ∈ s.assigned then allocate s a (prefs (some (s.layout b)))
  else
    let s' := allocate s a (prefs none)
    allocate s' b (prefs (some (s'.layout a)))

/-- The first interaction passes allocate every logical endpoint, while retaining other assignments. -/
def build {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n) (s : State n) : State n :=
  pairs.foldl (interaction prefs) s

/-- Complete every missing logical resource in descending source order. -/
def complete {n} (prefs : Preferences n) (s : State n) : State n :=
  (List.finRange n).reverse.foldl (fun s l => allocate s l (prefs none)) s

/-- The actual greedy planner returns a total bijective logical-to-physical layout. -/
def greedy {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n) : VOQC.Layout n :=
  (complete prefs (build pairs prefs (empty n))).layout

private theorem assigned_fold {n} (ls : List (Fin n)) (prefs : Preferences n) (s : State n) :
    (ls.foldl (fun s l => allocate s l (prefs none)) s).assigned = s.assigned ∪ ls.toFinset := by
  induction ls generalizing s with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons, ih, allocate_assigned, List.toFinset_cons]
    ext q
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- Completion genuinely fills all formerly absent partial-map entries. -/
theorem complete_assigned {n} (prefs : Preferences n) (s : State n) :
    (complete prefs s).assigned = Finset.univ := by
  rw [complete, assigned_fold]
  ext q
  simp

/-- Every logical resource is mapped, even when user preferences omit every physical vertex. -/
theorem greedy_total {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n) (q : Fin n) :
    findPhysical (complete prefs (build pairs prefs (empty n))) q = some (greedy pairs prefs q) := by
  simp [findPhysical, complete_assigned, greedy]

/-- Bijection is an invariant of the actual computed layout, not a repaired postcondition. -/
theorem greedy_inverse {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n) (q : Fin n) :
    (greedy pairs prefs).symm (greedy pairs prefs q) = q := (greedy pairs prefs).symm_apply_apply q

private theorem complete_fold_preserves {n} (ls : List (Fin n)) (prefs : Preferences n)
    (s : State n) (q : Fin n) (hq : q ∈ s.assigned) :
    (ls.foldl (fun s l => allocate s l (prefs none)) s).layout q = s.layout q := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons, ih (allocate s l (prefs none)) (by simp [hq])]
    exact allocate_preserves s l q (prefs none) hq

theorem complete_preserves {n} (prefs : Preferences n) (s : State n) (q : Fin n)
    (hq : q ∈ s.assigned) : (complete prefs s).layout q = s.layout q :=
  complete_fold_preserves _ prefs s q hq

/-- The chosen nontrivial layout intertwines actual logical and physical circuit operators. -/
theorem greedy_matrix_intertwining {n} (pairs : List (Fin n × Fin n)) (prefs : Preferences n)
    (c : SQIR.Circuit n) :
    (c.relabel (greedy pairs prefs)).matrix * VOQC.Layout.matrix (greedy pairs prefs) =
      VOQC.Layout.matrix (greedy pairs prefs) * c.matrix := by
  rw [SQIR.Circuit.matrix_relabel]
  exact VOQC.Layout.matrix_intertwining _ _

end VOQC.GreedyLayout
