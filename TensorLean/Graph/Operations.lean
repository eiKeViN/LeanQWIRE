/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Basic
public import ForMathlib.Order.Setoid.FiniteGeneratedDecidable

/-!
# Boundary hypergraph operations

Parallel composition uses disjoint vertex and edge carriers. Sequential composition and
contraction identify vertices through a finite quotient, retaining classes that become closed.
No injectivity or disjointness condition is imposed on boundary maps.
-/

@[expose] public section

namespace TensorLean.Hypergraph


variable {G H V W E F : Type*} {n m k p q : ℕ}

/-- Parallel composition preserves the independent identities of parallel edges. -/
def stack (g : Hypergraph G V E n m) (h : Hypergraph G W F p q) :
    Hypergraph G (V ⊕ W) (E ⊕ F) (n + p) (m + q) where
  edge := Sum.elim (fun e => (g.edge e).mapVertices Sum.inl)
    (fun e => (h.edge e).mapVertices Sum.inr)
  inputs := Tensor.append (Sum.inl ∘ g.inputs) (Sum.inr ∘ h.inputs)
  outputs := Tensor.append (Sum.inl ∘ g.outputs) (Sum.inr ∘ h.outputs)

/-- Identify vertices along the supplied pairs, including their transitive consequences. -/
def identify (pairs : List (V × V)) (g : Hypergraph G V E n m) :
    Hypergraph G (Setoid.FiniteGenerated.Carrier pairs) E n m := g.mapVertices (Setoid.FiniteGenerated.map pairs)

/-- Pairs closed by contracting the final `k` input/output ports. -/
def contractPairs (g : Hypergraph G V E (n + k) (m + k)) : List (V × V) :=
  List.ofFn (fun i => (g.inputs (Fin.natAdd n i), g.outputs (Fin.natAdd m i)))

/-- Close the final boundary blocks. Every closed vertex class remains in the carrier. -/
def contract (g : Hypergraph G V E (n + k) (m + k)) :
    Hypergraph G (Setoid.FiniteGenerated.Carrier (contractPairs g)) E n m :=
  identify (contractPairs g) {
    edge := g.edge
    inputs := fun i => g.inputs (Fin.castAdd k i)
    outputs := fun i => g.outputs (Fin.castAdd k i) }

/-- Disjoint graphs with the prospective common boundary moved to their final blocks.
Closing those blocks is sequential composition. -/
def composeOpen (g : Hypergraph G V E n m) (h : Hypergraph G W F m k) :
    Hypergraph G (V ⊕ W) (E ⊕ F) (n + m) (k + m) where
  edge := (stack g h).edge
  inputs := Tensor.append (Sum.inl ∘ g.inputs) (Sum.inl ∘ g.outputs)
  outputs := Tensor.append (Sum.inr ∘ h.outputs) (Sum.inr ∘ h.inputs)

/-- Pairs identified by sequential composition, in common-boundary order. -/
def composePairs (g : Hypergraph G V E n m) (h : Hypergraph G W F m k) :
    List ((V ⊕ W) × (V ⊕ W)) := contractPairs (composeOpen g h)

/-- Sequential composition first separates identifiers, then glues the common boundary. -/
def compose (g : Hypergraph G V E n m) (h : Hypergraph G W F m k) :
    Hypergraph G (Setoid.FiniteGenerated.Carrier (composePairs g h)) (E ⊕ F) n k :=
  contract (composeOpen g h)

@[simp] theorem composePairs_eq (g : Hypergraph G V E n m)
    (h : Hypergraph G W F m k) :
    composePairs g h =
      List.ofFn (fun i => (Sum.inl (g.outputs i), Sum.inr (h.inputs i))) := by
  simp [composePairs, contractPairs, composeOpen, Tensor.append, Function.comp_def]

/-- Empty graph, with no vertices and no generators. -/
def empty : Hypergraph G Empty Empty 0 0 := ⟨Empty.elim, Fin.elim0, Fin.elim0⟩

/-- A wire register: its input and output positions name the same vertices. -/
def identity (n : ℕ) : Hypergraph G (Fin n) Empty n n := ⟨Empty.elim, id, id⟩

/-- A generator with distinct boundary vertices, retaining its ordered ports. -/
def generator (label : G) (n m : ℕ) : Hypergraph G (Fin n ⊕ Fin m) PUnit n m where
  edge _ := ⟨label, List.ofFn Sum.inl, List.ofFn Sum.inr⟩
  inputs := Sum.inl
  outputs := Sum.inr

/-- A port permutation as a graph of shared vertices. -/
def permutation (e : Fin n ≃ Fin m) : Hypergraph G (Fin n) Empty n m :=
  ⟨Empty.elim, id, e.symm⟩

/-- Swap the two ordered boundary blocks. -/
def swap (n m : ℕ) : Hypergraph G (Fin (n + m)) Empty (n + m) (m + n) where
  edge := Empty.elim
  inputs := id
  outputs := Tensor.append (Fin.natAdd n) (Fin.castAdd m)

/-- Cup: each vertex is repeated in the two output blocks. -/
def cup (n : ℕ) : Hypergraph G (Fin n) Empty 0 (n + n) :=
  ⟨Empty.elim, Fin.elim0, Tensor.append id id⟩

/-- Cap: each vertex is repeated in the two input blocks. -/
def cap (n : ℕ) : Hypergraph G (Fin n) Empty (n + n) 0 :=
  ⟨Empty.elim, Tensor.append id id, Fin.elim0⟩

@[simp] theorem mapLabels_stack (f : G → H) (g : Hypergraph G V E n m)
    (h : Hypergraph G W F p q) :
    (stack g h).mapLabels f = stack (g.mapLabels f) (h.mapLabels f) := by
  ext e <;> cases e <;> rfl

@[simp] theorem mapLabels_identify (f : G → H) (pairs : List (V × V))
    (g : Hypergraph G V E n m) :
    (identify pairs g).mapLabels f = identify pairs (g.mapLabels f) := rfl

@[simp] theorem mapLabels_compose (f : G → H) (g : Hypergraph G V E n m)
    (h : Hypergraph G W F m k) :
    (compose g h).mapLabels f = compose (g.mapLabels f) (h.mapLabels f) := by
  ext e <;> cases e <;> rfl

@[simp] theorem mapLabels_contract (f : G → H)
    (g : Hypergraph G V E (n + k) (m + k)) :
    (contract g).mapLabels f = contract (g.mapLabels f) := rfl

end TensorLean.Hypergraph
