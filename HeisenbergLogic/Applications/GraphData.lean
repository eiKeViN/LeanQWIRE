/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Row

/-!
# Source graph circuits and their exact phased generators

Data definitions are independent of concrete checked examples. Generic propagation proofs
can reuse the actual edge-list circuit and parity-sensitive rows without importing the
source-scale certificate modules.
-/

@[expose] public section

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

end HeisenbergLogic.Applications
