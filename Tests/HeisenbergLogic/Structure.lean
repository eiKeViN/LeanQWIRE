/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Structure
public meta import HeisenbergLogic.Pauli.Basic
public meta import HeisenbergLogic.Stabilizer.Row
public meta import HeisenbergLogic.Stabilizer.Normalization
public meta import HeisenbergLogic.Stabilizer.Structure

/-! # First-column structural and cyclic-normalization regressions

The reusable statements certify arbitrary inputs; finite computations check start order,
wire annotations, retained scalar phases and the boundary of the first-column guarantee.
-/

@[expose] public section

namespace HeisenbergLogicTests.Structure

open HeisenbergLogic HeisenbergLogic.Stabilizer

/-- Every input now passes the existing first-wire certificate. -/
theorem checker_always_succeeds (t : Tableau n m) :
    checkFirstWire t (normalize t) = true := checkFirstWire_normalize t

/-- No independent shape-check premise remains for the checked-normalizer client. -/
theorem checked_always_returns (t : Tableau n m) :
    normalizeChecked t = some (normalize t) := normalizeChecked_eq_some t

/-- The vacuum case is included in the universal structural guarantee. -/
theorem vacuum_certificate (t : Tableau 0 m) : FirstWireForm t (normalize t) :=
  normalize_firstWireForm t

/-- An empty row family also has a checked shape, at every positive width. -/
theorem empty_family_certificate :
    checkFirstWire (fun j : Fin 0 => Fin.elim0 j : Tableau 3 0)
      (normalize (fun j : Fin 0 => Fin.elim0 j : Tableau 3 0)) = true := by
  exact checkFirstWire_normalize _

def crossing : Tableau 2 2 := ![⟨0, ![.x, .x]⟩, ⟨0, ![.x, .i]⟩]

/-- A cyclic start visits that coordinate first and wraps around exactly once. -/
theorem cyclic_order : cyclicWires (1 : Fin 3) = [1, 2, 0] := by decide +kernel

/-- Typed cyclic starts never repeat a wire or introduce an invalid coordinate. -/
theorem cyclic_permutation (q : Fin n) : (cyclicWires q).Perm (List.finRange n) :=
  cyclicWires_perm q

/-- Start zero is exactly the original public algorithm, rather than a second normalizer. -/
theorem zero_start_agrees (t : Tableau 3 m) : normalizeFrom 0 t = normalize t :=
  normalizeFrom_zero (by decide) t

/-- Changing the starting wire changes the pivot selection order as in the source. -/
theorem cyclic_pivot_order :
    (normalizeFrom (1 : Fin 2) crossing).pivots = [(1, 0), (0, 1)] := by decide +kernel

/-- The later pivot can update the old pivot while the selected first column remains valid. -/
theorem cyclic_crossing_rows :
    (normalizeFrom (1 : Fin 2) crossing).outputRows.map PhasedPauli.code =
      [(0, [.i, .x]), (0, [.x, .i])] := by
  have hn : (normalizeFrom (1 : Fin 2) crossing).nonPivotIndices = [] := by decide +kernel
  simp only [Result.outputRows, Result.outputIndices, Result.sortedNonPivotIndices, hn,
    List.mergeSort_nil, List.reverse_nil, List.append_nil]
  decide +kernel

/-- Output annotations follow the computed pivot wires, including the wrapped wire. -/
theorem cyclic_output_tags :
    (normalizeFrom (1 : Fin 2) crossing).outputWithWires.map
      (fun a => (a.1, a.2.code)) =
      [(some 1, (0, [.i, .x])), (some 0, (0, [.x, .i]))] := by
  have hn : (normalizeFrom (1 : Fin 2) crossing).nonPivotIndices = [] := by decide +kernel
  simp only [Result.outputWithWires, Result.sortedNonPivotIndices, hn,
    List.mergeSort_nil, List.reverse_nil, List.map_nil, List.append_nil]
  decide +kernel

/-- The output-facing source form follows directly from the normalization theorem. -/
theorem cyclic_output_certificate :
    FirstOutputForm crossing 1 (normalizeFrom 1 crossing) :=
  normalizeFrom_firstOutputForm _ _

def diagonal : Tableau 2 3 := ![⟨0, ![.z, .i]⟩, ⟨0, ![.i, .z]⟩, ⟨0, ![.i, .i]⟩]

/-- A literal-Z first pivot is retained, and nonpivot identity rows have no wire tag. -/
theorem z_pivot_and_untagged_tail :
    (normalizeFrom (1 : Fin 2) diagonal).outputWithWires.map
      (fun a => (a.1, a.2.code)) =
      [(some 1, (0, [.i, .z])), (some 0, (0, [.z, .i])),
       (none, (0, [.i, .i]))] := by
  have hn : (normalizeFrom (1 : Fin 2) diagonal).nonPivotIndices = [2] := by decide +kernel
  simp only [Result.outputWithWires, Result.sortedNonPivotIndices, hn,
    List.mergeSort_singleton, List.reverse_singleton]
  decide +kernel

def scalarRows : Tableau 3 2 := ![⟨2, fun _ => .i⟩, ⟨3, fun _ => .i⟩]

/-- The no-pivot branch keeps all scalar phases, with the source's reversed tie order. -/
theorem scalar_phases_and_no_tags :
    (normalizeFrom (1 : Fin 3) scalarRows).outputWithWires.map
      (fun a => (a.1, a.2.code)) =
      [(none, (3, [.i, .i, .i])), (none, (2, [.i, .i, .i]))] := by
  have hn : (normalizeFrom (1 : Fin 3) scalarRows).nonPivotIndices = [0, 1] := by decide +kernel
  simp only [Result.outputWithWires, Result.sortedNonPivotIndices, hn, List.mergeSort_pair]
  decide +kernel

/-- The exact semantic conjunction is independent of the cyclic start. -/
theorem cyclic_semantics (t : Tableau n m) (q : Fin n) (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll ((normalizeFrom q t).outputRows.map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((normalize t).outputRows.map PhasedPauli.matrix) ψ :=
  (normalizeFrom_outputRows_holds q t ψ).symm.trans (normalize_outputRows_holds t ψ)

/-- Erasing tags is the existing public row output for every input. -/
theorem erase_tags (t : Tableau n m) (q : Fin n) :
    (normalizeFrom q t).outputWithWires.map Prod.snd = (normalizeFrom q t).outputRows :=
  Result.outputWithWires_rows _

def bell : Tableau 2 2 := ![⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩]

/-- The guarantee concerns the first processed column. The source's Z form cannot be
imposed unchanged on a later column because an earlier pivot may still have X there. -/
theorem later_column_requires_triangular_form :
    ¬ PivotColumnForm (normalize bell).tableau (1 : Fin 2) 1 .z := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval decide
  ((normalizeFrom (1 : Fin 2) crossing).outputWithWires.map (fun a => (a.1, a.2.code)) =
    [(some 1, (0, [.i, .x])), (some 0, (0, [.x, .i]))])

end HeisenbergLogicTests.Structure
