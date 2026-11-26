/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Basic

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

/-- Source controlled-Z as the actual H/CNOT/H circuit. -/
def controlledZ {n : Nat} (a b : Fin n) (hab : a ≠ b) : Circuit n :=
  [.h b, .cx a b hab, .h b]

/-- A loop-free edge has intrinsically valid endpoints. -/
abbrev Edge (n : Nat) := {e : Fin n × Fin n // e.1 ≠ e.2}

/-- Apply controlled-Z along the listed edges in source execution order. -/
def graphCircuit {n : Nat} (edges : List (Edge n)) : Circuit n :=
  edges.flatMap fun e => controlledZ e.val.1 e.val.2 e.property

/-- Edge multiplicity is retained modulo two, so repeated controlled-Z edges cancel. -/
def neighborParity {n : Nat} (edges : List (Edge n)) (a b : Fin n) : Bool :=
  edges.foldl (fun parity e => parity ^^ decide
    ((e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.2 = a ∧ e.val.1 = b))) false

/-- X at a vertex and Z at its odd-multiplicity neighbors, with identity elsewhere. -/
def graphGenerator {n : Nat} (edges : List (Edge n)) (v : Fin n) : PhasedPauli n :=
  ⟨0, fun q => if q = v then .x else if neighborParity edges v q then .z else .i⟩

def graphInitialRows (n : Nat) : List (PhasedPauli n) :=
  List.ofFn fun q => PhasedPauli.atom q .x

def graphRows {n : Nat} (edges : List (Edge n)) : List (PhasedPauli n) :=
  List.ofFn (graphGenerator edges)

/-- The complete source CZ image table; phase two records the two negative cases. -/
def controlledZImage (a b : Pauli) : PhasedPauli 2 :=
  let triple : Fin 4 × Pauli × Pauli := match a, b with
    | .i, .i => (0, .i, .i) | .i, .x => (0, .z, .x)
    | .i, .y => (0, .z, .y) | .i, .z => (0, .i, .z)
    | .x, .i => (0, .x, .z) | .x, .x => (0, .y, .y)
    | .x, .y => (2, .y, .x) | .x, .z => (0, .x, .i)
    | .y, .i => (0, .y, .z) | .y, .x => (2, .x, .y)
    | .y, .y => (0, .x, .x) | .y, .z => (0, .y, .i)
    | .z, .i => (0, .z, .i) | .z, .x => (0, .i, .x)
    | .z, .y => (0, .i, .y) | .z, .z => (0, .z, .z)
  ⟨triple.1, ![triple.2.1, triple.2.2]⟩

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
