/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingGateSet.Basic
public import VOQC.ConnectivityGraph.Basic

/-! # Independently executable directed and undirected mapping constraints -/

@[expose] public section
namespace VOQC
variable {U : Type}

def undirectedGate {n : Nat} (graph : ConnectivityGraph n) : MapGate U n → Bool
  | .single _ _ => true
  | .cx a b _ | .swap a b _ => graph.adjacent a b

def directedGate {n : Nat} (graph : ConnectivityGraph n) : MapGate U n → Bool
  | .single _ _ => true
  | .cx a b _ => graph.edge a b
  | .swap _ _ _ => false

/-- Directed validation rejects every undecomposed SWAP. -/
def checkConstraints {n : Nat} (graph : ConnectivityGraph n) (c : MapCircuit U n) : Bool :=
  c.all (directedGate graph)

def checkUndirected {n : Nat} (graph : ConnectivityGraph n) (c : MapCircuit U n) : Bool :=
  c.all (undirectedGate graph)

def RespectsDirected {n : Nat} (graph : ConnectivityGraph n) (c : MapCircuit U n) : Prop :=
  ∀ g ∈ c, directedGate graph g = true

def RespectsUndirected {n : Nat} (graph : ConnectivityGraph n) (c : MapCircuit U n) : Prop :=
  ∀ g ∈ c, undirectedGate graph g = true

@[simp] theorem checkConstraints_iff {n : Nat} (graph : ConnectivityGraph n) (c : MapCircuit U n) :
    checkConstraints graph c = true ↔ RespectsDirected graph c := by
  simp [checkConstraints,RespectsDirected,List.all_eq_true]

@[simp] theorem checkUndirected_iff {n : Nat} (graph : ConnectivityGraph n) (c : MapCircuit U n) :
    checkUndirected graph c = true ↔ RespectsUndirected graph c := by
  simp [checkUndirected,RespectsUndirected,List.all_eq_true]

@[simp] theorem respectsDirected_append {n : Nat} (graph : ConnectivityGraph n)
    (a b : MapCircuit U n) :
    RespectsDirected graph (a++b) ↔ RespectsDirected graph a ∧ RespectsDirected graph b := by
  simp [RespectsDirected,or_imp,forall_and]

@[simp] theorem respectsUndirected_append {n : Nat} (graph : ConnectivityGraph n)
    (a b : MapCircuit U n) :
    RespectsUndirected graph (a++b) ↔ RespectsUndirected graph a ∧ RespectsUndirected graph b := by
  simp [RespectsUndirected,or_imp,forall_and]

end VOQC
