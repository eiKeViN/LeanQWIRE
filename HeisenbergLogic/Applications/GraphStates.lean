/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Basic
public import HeisenbergLogic.Applications.GraphData

/-! # Controlled-Z and graph-state stabilizer clients

Edges use valid distinct SQIR coordinates. The complete two-wire Pauli table includes its
negative signs. Concrete graph proofs cover the source three-vertex path and a complete
three-vertex graph placed in a ten-wire register with all spectators retained.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications

open SQIR Stabilizer

/-- All sixteen source controlled-Z generator computations, including signs. -/
theorem controlledZ_computed : ∀ a b : Pauli,
    Automation.forwardRows (controlledZ (0 : Fin 2) 1 (by decide))
      [⟨0, ![a, b]⟩] = some [controlledZImage a b] := by
  intro a b
  cases a <;> cases b <;> apply forwardRows_eq_of_forall₂
  all_goals apply List.Forall₂.cons _ List.Forall₂.nil
  all_goals rw [forward_eq_reference]; decide +kernel

/-- Every computed controlled-Z image supplies an actual universal operator assertion rule. -/
theorem controlledZ_triple (a b : Pauli) :
    TripleAll (controlledZ (0 : Fin 2) 1 (by decide))
      [PhasedPauli.matrix ⟨0, ![a, b]⟩] [(controlledZImage a b).matrix] :=
  Automation.forwardRows_sound (controlledZ_computed a b)

def path3Edges : List (Edge 3) := [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩]

def triangleInTenEdges : List (Edge 10) :=
  [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]

/-- The source three-vertex path computes XZI, ZXZ and IZX. -/
theorem graph_path3_computed :
    Automation.forwardRows (graphCircuit path3Edges) (graphInitialRows 3) =
      some (graphRows path3Edges) := by
  apply forwardRows_eq_of_forall₂
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
  all_goals rw [forward_eq_reference]; decide +kernel

/-- The complete three-vertex graph preserves all seven spectator X assertions. -/
theorem graph_triangle_ten_computed :
    Automation.forwardRows (graphCircuit triangleInTenEdges) (graphInitialRows 10) =
      some (graphRows triangleInTenEdges) := by
  apply forwardRows_eq_of_forall₂
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
  all_goals rw [forward_eq_reference]; decide +kernel

theorem graph_path3_triple :
    TripleAll (graphCircuit path3Edges) ((graphInitialRows 3).map PhasedPauli.matrix)
      ((graphRows path3Edges).map PhasedPauli.matrix) :=
  Automation.forwardRows_sound graph_path3_computed

theorem graph_triangle_ten_triple :
    TripleAll (graphCircuit triangleInTenEdges) ((graphInitialRows 10).map PhasedPauli.matrix)
      ((graphRows triangleInTenEdges).map PhasedPauli.matrix) :=
  Automation.forwardRows_sound graph_triangle_ten_computed

end HeisenbergLogic.Applications
