/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Tableau
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort

/-! # Source-style phase-aware generator normalization

Each wire selects its first unused X/Y row, or its first unused Z row when no X/Y candidate
exists. The pivot multiplies on the left into every other matching row, including earlier
pivots. One pivot is selected per wire. The full row conjunction is preserved exactly;
neither commutativity nor a nonzero satisfying vector is assumed.

Tableau row identities remain fixed during the sweep. The final source-style display places
pivots in selection order, followed by the reverse of an ascending word sort. Scalar phases
are retained, including signed identities; no dependent row is deleted.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer

/-- The two distinct pivot classes in the upstream normalization algorithm. -/
inductive PivotKind where
  | xy | z
  deriving DecidableEq, Repr

namespace PivotKind

/-- X/Y elimination and literal-Z elimination deliberately have different target tests. -/
def accepts {n : Nat} : PivotKind → PhasedPauli n → Fin n → Bool
  | .xy, row, q => row.isXY q
  | .z, row, q => row.isZ q

end PivotKind

/-- Select the first unused X/Y row in row-index order, falling back to the first unused Z.
This is a per-wire choice, not a two-column binary Gaussian-elimination step. -/
def choosePivot {n m : Nat} (t : Tableau n m) (used : List (Fin m)) (q : Fin n) :
    Option (Fin m × PivotKind) :=
  match (List.finRange m).find? (fun r => decide (r ∉ used) && (t r).isXY q) with
  | some r => some (r, .xy)
  | none => ((List.finRange m).find? (fun r => decide (r ∉ used) && (t r).isZ q)).map
      (fun r => (r, .z))

/-- A selected row is fresh with respect to the already retained pivot indices. -/
theorem choosePivot_fresh {n m : Nat} {t : Tableau n m} {used : List (Fin m)}
    {q : Fin n} {r : Fin m} {kind : PivotKind}
    (h : choosePivot t used q = some (r, kind)) : r ∉ used := by
  unfold choosePivot at h
  split at h
  next r' hfind =>
    cases h
    have hp := List.find?_some hfind
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  next hnone =>
    cases hz : (List.finRange m).find? (fun r => decide (r ∉ used) && (t r).isZ q) with
    | none => simp only [hz, Option.map_none, reduceCtorEq] at h
    | some r' =>
      simp only [hz, Option.map_some, Option.some.injEq] at h
      cases h
      have hp := List.find?_some hz
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1

/-- A selected row belongs to its recorded pivot class. -/
theorem choosePivot_matches {n m : Nat} {t : Tableau n m} {used : List (Fin m)}
    {q : Fin n} {r : Fin m} {kind : PivotKind}
    (h : choosePivot t used q = some (r, kind)) : kind.accepts (t r) q = true := by
  unfold choosePivot at h
  split at h
  next r' hfind =>
    cases h
    have hp := List.find?_some hfind
    exact (Bool.and_eq_true_iff.mp hp).2
  next hnone =>
    cases hz : (List.finRange m).find? (fun r => decide (r ∉ used) && (t r).isZ q) with
    | none => simp only [hz, Option.map_none, reduceCtorEq] at h
    | some r' =>
      simp only [hz, Option.map_some, Option.some.injEq] at h
      cases h
      have hp := List.find?_some hz
      exact (Bool.and_eq_true_iff.mp hp).2

/-- Clear one matching target by left multiplying its retained, distinct pivot. -/
def clearRow {n m : Nat} (q : Fin n) (pivot : Fin m) (kind : PivotKind)
    (t : Tableau n m) (target : Fin m) : Tableau n m :=
  if target = pivot then t else
    if kind.accepts (t target) q then t.replaceMul pivot target else t

/-- Every individual guarded clearing step preserves the common +1 eigenspace. -/
theorem clearRow_equiv {n m : Nat} (q : Fin n) (pivot : Fin m) (kind : PivotKind)
    (t : Tableau n m) (target : Fin m) : Tableau.Equivalent t (clearRow q pivot kind t target) := by
  unfold clearRow
  split
  · exact Tableau.Equivalent.refl t
  next htp =>
    split
    · exact Tableau.replaceMul_equiv t pivot target (Ne.symm htp)
    · exact Tableau.Equivalent.refl t

/-- A clearing pass never changes its own selected pivot row. -/
@[simp] theorem clearRow_pivot {n m : Nat} (q : Fin n) (pivot : Fin m) (kind : PivotKind)
    (t : Tableau n m) (target : Fin m) : clearRow q pivot kind t target pivot = t pivot := by
  unfold clearRow
  split
  · rfl
  next htp =>
    split
    · exact Tableau.replaceMul_pivot t pivot target (Ne.symm htp)
    · rfl

/-- Scan a specified target list in order, retaining the tableau's fixed row identities. -/
def clearRows {n m : Nat} (q : Fin n) (pivot : Fin m) (kind : PivotKind) :
    List (Fin m) → Tableau n m → Tableau n m
  | [], t => t
  | target :: targets, t => clearRows q pivot kind targets (clearRow q pivot kind t target)

theorem clearRows_equiv {n m : Nat} (q : Fin n) (pivot : Fin m) (kind : PivotKind)
    (targets : List (Fin m)) (t : Tableau n m) :
    Tableau.Equivalent t (clearRows q pivot kind targets t) := by
  induction targets generalizing t with
  | nil => exact Tableau.Equivalent.refl t
  | cons target targets ih =>
    exact (clearRow_equiv q pivot kind t target).trans (ih _)

@[simp] theorem clearRows_pivot {n m : Nat} (q : Fin n) (pivot : Fin m) (kind : PivotKind)
    (targets : List (Fin m)) (t : Tableau n m) : clearRows q pivot kind targets t pivot = t pivot := by
  induction targets generalizing t with
  | nil => rfl
  | cons target targets ih =>
    simp only [clearRows, ih, clearRow_pivot]

/-- Visit every target row, including earlier pivot rows, skipping only the current pivot. -/
def clearColumn {n m : Nat} (t : Tableau n m) (q : Fin n) (pivot : Fin m)
    (kind : PivotKind) : Tableau n m := clearRows q pivot kind (List.finRange m) t

theorem clearColumn_equiv {n m : Nat} (t : Tableau n m) (q : Fin n) (pivot : Fin m)
    (kind : PivotKind) : Tableau.Equivalent t (clearColumn t q pivot kind) :=
  clearRows_equiv q pivot kind (List.finRange m) t

@[simp] theorem clearColumn_pivot {n m : Nat} (t : Tableau n m) (q : Fin n) (pivot : Fin m)
    (kind : PivotKind) : clearColumn t q pivot kind pivot = t pivot :=
  clearRows_pivot q pivot kind (List.finRange m) t

/-- The maintained tableau and its typed pivot wire/row pairs in selection order.
Rows retain their original identities; final display order is derived from these fields. -/
structure Result (n m : Nat) where
  tableau : Tableau n m
  pivots : List (Fin n × Fin m)

/-- One wire contributes at most one previously unused pivot row. -/
def step {n m : Nat} (q : Fin n) (r : Result n m) : Result n m :=
  match choosePivot r.tableau (r.pivots.map Prod.snd) q with
  | none => r
  | some (pivot, kind) =>
      let rows := Tableau.materialize (clearColumn r.tableau q pivot kind)
      ⟨(fun row => rows[row.val]), r.pivots ++ [(q, pivot)]⟩

theorem step_equiv {n m : Nat} (q : Fin n) (r : Result n m) :
    Tableau.Equivalent r.tableau (step q r).tableau := by
  unfold step
  split
  · exact Tableau.Equivalent.refl r.tableau
  next pivot kind h =>
    simpa only [Tableau.materialize_eq] using clearColumn_equiv r.tableau q pivot kind

theorem step_pivots_rows_nodup {n m : Nat} (q : Fin n) (r : Result n m)
    (hr : (r.pivots.map Prod.snd).Nodup) : ((step q r).pivots.map Prod.snd).Nodup := by
  unfold step
  split
  · exact hr
  next pivot kind h =>
    have hnot := choosePivot_fresh h
    simp only [List.map_append, List.map_singleton]
    apply List.nodup_append.mpr
    refine ⟨hr, by simp, ?_⟩
    intro a ha b hb hab
    have hb' : b = pivot := by simpa only [List.mem_singleton] using hb
    exact hnot ((hab.trans hb') ▸ ha)

theorem step_wires_sublist {n m : Nat} (q : Fin n) (r : Result n m) :
    ((step q r).pivots.map Prod.fst).Sublist (r.pivots.map Prod.fst ++ [q]) := by
  unfold step
  split
  · exact List.sublist_append_left _ _
  next pivot kind h =>
    simp only [List.map_append, List.map_singleton]
    exact List.Sublist.refl _

/-- Process wires in the given order; public normalization uses each valid wire once. -/
def sweep {n m : Nat} : List (Fin n) → Result n m → Result n m
  | [], r => r
  | q :: qs, r => sweep qs (step q r)

theorem sweep_equiv {n m : Nat} (wires : List (Fin n)) (r : Result n m) :
    Tableau.Equivalent r.tableau (sweep wires r).tableau := by
  induction wires generalizing r with
  | nil => exact Tableau.Equivalent.refl r.tableau
  | cons q qs ih => exact (step_equiv q r).trans (ih _)

theorem sweep_pivots_rows_nodup {n m : Nat} (wires : List (Fin n)) (r : Result n m)
    (hr : (r.pivots.map Prod.snd).Nodup) : ((sweep wires r).pivots.map Prod.snd).Nodup := by
  induction wires generalizing r with
  | nil => exact hr
  | cons q qs ih => exact ih _ (step_pivots_rows_nodup q r hr)

/-- Selected pivot wires follow the actual sweep order; no wire can be introduced elsewhere. -/
theorem sweep_wires_sublist {n m : Nat} (wires : List (Fin n)) (r : Result n m) :
    ((sweep wires r).pivots.map Prod.fst).Sublist (r.pivots.map Prod.fst ++ wires) := by
  induction wires generalizing r with
  | nil => simp only [sweep, List.append_nil]; exact List.Sublist.refl _
  | cons q qs ih =>
    exact (ih (step q r)).trans (by
      simpa only [List.append_assoc, List.singleton_append] using
        (step_wires_sublist q r).append_right qs)

/-- Source-style one-pivot-per-wire normalization in ascending wire order. -/
def normalize {n m : Nat} (t : Tableau n m) : Result n m :=
  let rows := Tableau.materialize t
  sweep (List.finRange n) ⟨(fun row => rows[row.val]), []⟩

/-- The algorithm preserves exactly the complete common +1 eigenspace at every width. -/
theorem normalize_equiv {n m : Nat} (t : Tableau n m) :
    Tableau.Equivalent t (normalize t).tableau := by
  simpa only [normalize, Tableau.materialize_eq] using
    sweep_equiv (List.finRange n)
      (Result.mk (fun row : Fin m => (Tableau.materialize t)[row.val]) [])

theorem normalize_pivots_rows_nodup {n m : Nat} (t : Tableau n m) :
    ((normalize t).pivots.map Prod.snd).Nodup := by
  unfold normalize
  exact sweep_pivots_rows_nodup (List.finRange n) _ (by simp)

theorem normalize_wires_sublist {n m : Nat} (t : Tableau n m) :
    ((normalize t).pivots.map Prod.fst).Sublist (List.finRange n) := by
  simpa only [normalize, List.map_nil, List.nil_append] using
    sweep_wires_sublist (List.finRange n)
      (Result.mk (fun row : Fin m => (Tableau.materialize t)[row.val]) [])

theorem normalize_pivots_wires_nodup {n m : Nat} (t : Tableau n m) :
    ((normalize t).pivots.map Prod.fst).Nodup :=
  (normalize_wires_sublist t).nodup (List.nodup_finRange n)

/-- At most one pivot is selected per physical wire. -/
theorem normalize_pivots_length_le_wires {n m : Nat} (t : Tableau n m) :
    (normalize t).pivots.length ≤ n := by
  simpa using (normalize_wires_sublist t).length_le

/-- Distinct retained row identities bound the number of selected pivots. -/
theorem normalize_pivots_length_le_rows {n m : Nat} (t : Tableau n m) :
    (normalize t).pivots.length ≤ m := by
  have h := (normalize_pivots_rows_nodup t).length_le_of_subset
    (l₂ := List.finRange m) (by intro r _; exact List.mem_finRange r)
  simpa using h

/-- The source alphabet order is X < Y < Z < I, independently of scalar phase. -/
def sourceRank : Pauli → Nat
  | .x => 0
  | .y => 1
  | .z => 2
  | .i => 3

/-- Fixed-width base-four code for the source's word lexicographic order. -/
def wordKey {n : Nat} (w : PauliString n) : Nat :=
  (List.ofFn (fun q => sourceRank (w q))).foldl (fun acc digit => 4 * acc + digit) 0

namespace Result

variable {n m : Nat}

/-- The unselected original row identities in ascending row order. -/
def nonPivotIndices (r : Result n m) : List (Fin m) :=
  (List.finRange m).filter (fun row => decide (row ∉ r.pivots.map Prod.snd))

/-- The source sorts words ascending and then reverses the list, ignoring scalar phase. -/
def sortedNonPivotIndices (r : Result n m) : List (Fin m) :=
  ((r.nonPivotIndices).mergeSort
    (fun a b => decide (wordKey (r.tableau a).word ≤ wordKey (r.tableau b).word))).reverse

/-- Final source display order, with pivot rows first in their selection order. -/
def outputIndices (r : Result n m) : List (Fin m) :=
  r.pivots.map Prod.snd ++ r.sortedNonPivotIndices

/-- Displayed rows are derived from the sole maintained tableau and pivot metadata. -/
def outputRows (r : Result n m) : List (PhasedPauli n) := r.outputIndices.map r.tableau

/-- No residual row sorting is needed when every row has been selected as a pivot. -/
theorem outputIndices_of_nonPivot_nil (r : Result n m) (h : r.nonPivotIndices = []) :
    r.outputIndices = r.pivots.map Prod.snd := by
  simp [outputIndices, sortedNonPivotIndices, h]

/-- A single residual row follows the selected pivot rows independently of its word key. -/
theorem outputIndices_of_nonPivot_singleton (r : Result n m) (j : Fin m)
    (h : r.nonPivotIndices = [j]) : r.outputIndices = r.pivots.map Prod.snd ++ [j] := by
  simp [outputIndices, sortedNonPivotIndices, h]

/-- With no residual rows, display consists exactly of the selected pivot values. -/
theorem outputRows_of_nonPivot_nil (r : Result n m) (h : r.nonPivotIndices = []) :
    r.outputRows = r.pivots.map (fun p => r.tableau p.2) := by
  simp only [outputRows, outputIndices_of_nonPivot_nil r h, List.map_map, Function.comp_def]

/-- With one residual row, display appends its actual value after the selected pivots. -/
theorem outputRows_of_nonPivot_singleton (r : Result n m) (j : Fin m)
    (h : r.nonPivotIndices = [j]) :
    r.outputRows = r.pivots.map (fun p => r.tableau p.2) ++ [r.tableau j] := by
  simp only [outputRows, outputIndices_of_nonPivot_singleton r j h, List.map_append,
    List.map_map, Function.comp_def, List.map_singleton]

theorem sortedNonPivotIndices_perm (r : Result n m) :
    r.sortedNonPivotIndices.Perm r.nonPivotIndices :=
  (List.reverse_perm _).trans (List.mergeSort_perm _ _)

/-- Final ordering uses every fixed row exactly once when pivot row identities are distinct. -/
theorem outputIndices_perm (r : Result n m) (hr : (r.pivots.map Prod.snd).Nodup) :
    r.outputIndices.Perm (List.finRange m) := by
  have htail : r.nonPivotIndices.Nodup := (List.nodup_finRange m).filter _
  have hall : (r.pivots.map Prod.snd ++ r.nonPivotIndices).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hr, htail, ?_⟩
    intro a ha b hb hab
    have hnot : b ∉ r.pivots.map Prod.snd := by
      simpa only [nonPivotIndices, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] using hb
    exact hnot (hab ▸ ha)
  have hp : (r.pivots.map Prod.snd ++ r.nonPivotIndices).Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup hall (List.nodup_finRange m)).mpr
    intro row
    simp only [List.mem_append, nonPivotIndices, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact iff_true_intro (em _)
  exact ((List.Perm.refl _).append r.sortedNonPivotIndices_perm).trans hp

theorem outputRows_perm (r : Result n m) (hr : (r.pivots.map Prod.snd).Nodup) :
    r.outputRows.Perm r.tableau.toList := by
  have hp := (r.outputIndices_perm hr).map r.tableau
  simpa only [outputRows, Tableau.toList, List.ofFn_eq_map] using hp

theorem outputRows_holds (r : Result n m) (hr : (r.pivots.map Prod.snd).Nodup)
    (ψ : SQIR.Register n → ℂ) :
    Tableau.Holds r.tableau ψ ↔ SatisfiesAll (r.outputRows.map PhasedPauli.matrix) ψ := by
  rw [Tableau.holds_iff_satisfiesAll]
  have hp := (r.outputRows_perm hr).map PhasedPauli.matrix
  simp only [SatisfiesAll, hp.mem_iff]

end Result

theorem normalize_outputIndices_perm {n m : Nat} (t : Tableau n m) :
    (normalize t).outputIndices.Perm (List.finRange m) :=
  (normalize t).outputIndices_perm (normalize_pivots_rows_nodup t)

/-- No normalization or display step deletes a dependent or signed-scalar row. -/
theorem normalize_outputRows_length {n m : Nat} (t : Tableau n m) :
    (normalize t).outputRows.length = m := by
  have h := ((normalize t).outputRows_perm (normalize_pivots_rows_nodup t)).length_eq
  simpa only [Tableau.length_toList] using h

/-- Source-style output order preserves exactly the original tableau's row conjunction. -/
theorem normalize_outputRows_holds {n m : Nat} (t : Tableau n m)
    (ψ : SQIR.Register n → ℂ) :
    Tableau.Holds t ψ ↔ SatisfiesAll ((normalize t).outputRows.map PhasedPauli.matrix) ψ :=
  (normalize_equiv t ψ).trans
    ((normalize t).outputRows_holds (normalize_pivots_rows_nodup t) ψ)

end HeisenbergLogic.Stabilizer
