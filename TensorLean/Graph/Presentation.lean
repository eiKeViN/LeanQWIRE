/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Comparison
public import TensorLean.Graph.CompositionSemantics
public import TensorLean.Graph.Primitives
public import ForMathlib.Data.Sum.Basic

/-!
# Finite graph presentations with explicit traversal data

The vertex and edge carriers vary under disjoint union and actual quotient gluing. This
bundle keeps their finite structures together with the incidence graph and executable
search orders. It does not identify presentations merely because their tensors agree.
-/

@[expose] public section

namespace TensorLean

/-- A computational finite presentation of an ordered boundary hypergraph. The constructors
below use finite indices, sums and quotients; arbitrary finite carriers can be supplied by
`ofGraph`, and labels may live in any universe. -/
structure FiniteGraph (G : Type*) (n m : ℕ) where
  Vertex : Type
  Edge : Type
  vertexFintype : Fintype Vertex
  vertexDecidableEq : DecidableEq Vertex
  edgeFintype : Fintype Edge
  edgeDecidableEq : DecidableEq Edge
  graph : Hypergraph G Vertex Edge n m
  order : Hypergraph.SearchOrder Vertex Edge

attribute [instance] FiniteGraph.vertexFintype FiniteGraph.vertexDecidableEq
  FiniteGraph.edgeFintype FiniteGraph.edgeDecidableEq

namespace FiniteGraph

variable {G H A R : Type*} {n m k p q : ℕ}

/-- Supply a finite graph with its chosen traversal lists. -/
def ofGraph {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Hypergraph G V E n m) (order : Hypergraph.SearchOrder V E) : FiniteGraph G n m :=
  ⟨V, E, inferInstance, inferInstance, inferInstance, inferInstance, g, order⟩

/-- Interpret the incidence data of this finite presentation. -/
def toTensor [DecidableEq A] [CommSemiring R] (d : Domain A)
    (I : G → List A → List A → R) (g : FiniteGraph G n m) : Tensor A R n m :=
  g.graph.toTensor d I

/-- A register of identity wires. -/
def identity (n : ℕ) : FiniteGraph G n n :=
  ofGraph (Hypergraph.identity n) ⟨List.finRange n, []⟩

/-- Exchange two ordered wire blocks. -/
def swap (n m : ℕ) : FiniteGraph G (n + m) (m + n) :=
  ofGraph (Hypergraph.swap n m) ⟨List.finRange (n + m), []⟩

/-- A cup retains one vertex for each repeated pair of output ports. -/
def cup (n : ℕ) : FiniteGraph G 0 (n + n) :=
  ofGraph (Hypergraph.cup n) ⟨List.finRange n, []⟩

/-- A cap retains one vertex for each repeated pair of input ports. -/
def cap (n : ℕ) : FiniteGraph G (n + n) 0 :=
  ofGraph (Hypergraph.cap n) ⟨List.finRange n, []⟩

/-- A primitive generator with the chosen input and output arities. -/
def generator (label : G) (n m : ℕ) : FiniteGraph G n m :=
  let _vertexDecidableEq : DecidableEq (Fin n ⊕ Fin m) := Sum.decidableEq
  ofGraph (Hypergraph.generator label n m)
    ⟨(List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr, [PUnit.unit]⟩

/-- An explicitly supplied bijection of ordered wire positions. -/
def permutation {n m : ℕ} (e : Fin n ≃ Fin m) : FiniteGraph G n m :=
  ofGraph (Hypergraph.permutation e) ⟨List.finRange n, []⟩

/-- Parallel presentation: both carrier namespaces and both traversal lists are disjoint. -/
def stack (g : FiniteGraph G n m) (h : FiniteGraph G p q) :
    FiniteGraph G (n + p) (m + q) :=
  let _vertexDecidableEq : DecidableEq (g.Vertex ⊕ h.Vertex) := Sum.decidableEq
  let _edgeDecidableEq : DecidableEq (g.Edge ⊕ h.Edge) := Sum.decidableEq
  ofGraph (Hypergraph.stack g.graph h.graph)
    ⟨g.order.vertices.map Sum.inl ++ h.order.vertices.map Sum.inr,
      g.order.edges.map Sum.inl ++ h.order.edges.map Sum.inr⟩

/-- Sequential presentation with genuine vertex identification. Search enumerates quotient
classes through the supplied representative images, removing duplicates computably. The
finite enumeration and equality procedure share a single generated-relation table. -/
def compose (g : FiniteGraph G n m) (h : FiniteGraph G m k) : FiniteGraph G n k :=
  let _sourceDecidableEq : DecidableEq (g.Vertex ⊕ h.Vertex) := Sum.decidableEq
  let _edgeDecidableEq : DecidableEq (g.Edge ⊕ h.Edge) := Sum.decidableEq
  let pairs := Hypergraph.composePairs g.graph h.graph
  let table := Setoid.FiniteGenerated.relationTable pairs
  let decision : DecidableRel (Setoid.FiniteGenerated.setoid pairs).r :=
    fun x y => decidable_of_iff ((x, y) ∈ table)
      (Setoid.FiniteGenerated.mem_relationTable pairs x y)
  let vertexFintype :=
    @Quotient.fintype (g.Vertex ⊕ h.Vertex) inferInstance
      (Setoid.FiniteGenerated.setoid pairs) decision
  let vertexDecidableEq : DecidableEq (Setoid.FiniteGenerated.Carrier pairs) :=
    @Quotient.decidableEq (g.Vertex ⊕ h.Vertex)
      (Setoid.FiniteGenerated.setoid pairs) decision
  { Vertex := Setoid.FiniteGenerated.Carrier pairs
    Edge := g.Edge ⊕ h.Edge
    vertexFintype := vertexFintype
    vertexDecidableEq := vertexDecidableEq
    edgeFintype := inferInstance
    edgeDecidableEq := inferInstance
    graph := Hypergraph.compose g.graph h.graph
    order :=
      ⟨((g.order.vertices.map Sum.inl ++ h.order.vertices.map Sum.inr).map
          (Setoid.FiniteGenerated.map pairs)).eraseDups,
        g.order.edges.map Sum.inl ++ h.order.edges.map Sum.inr⟩ }

/-- Change generator labels without changing carriers, incidence or traversal choices. -/
def mapLabels (f : G → H) (g : FiniteGraph G n m) : FiniteGraph H n m :=
  { g with graph := g.graph.mapLabels f }

private theorem toTensor_instances [DecidableEq A] [CommSemiring R]
    {V E : Type} (v v' : Fintype V) (dv dv' : DecidableEq V) (e e' : Fintype E)
    (d : Domain A) (I : G → List A → List A → R) (g : Hypergraph G V E n m) :
    @Hypergraph.toTensor G A R V E n m v dv e _ _ d I g =
      @Hypergraph.toTensor G A R V E n m v' dv' e' _ _ d I g := by
  cases Subsingleton.elim v v'
  cases Subsingleton.elim dv dv'
  cases Subsingleton.elim e e'
  rfl

/-- The generator presentation has the ordered interpretation supplied for its label. -/
theorem toTensor_generator [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (label : G) (n m : ℕ) :
    Tensor.EqOn d ((generator label n m).toTensor d I)
      (fun v w => I label (List.ofFn v) (List.ofFn w)) := by
  have h : (generator label n m).toTensor d I =
      (Hypergraph.generator label n m).toTensor d I :=
    toTensor_instances _ _ _ _ _ _ d I _
  rw [h]
  exact Hypergraph.toTensor_generator d hd I label n m

@[simp] theorem toTensor_stack [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (g : FiniteGraph G n m) (h : FiniteGraph G p q) :
    (stack g h).toTensor d I = Tensor.stack (g.toTensor d I) (h.toTensor d I) := by
  calc
    _ = (Hypergraph.stack g.graph h.graph).toTensor d I :=
      toTensor_instances _ _ _ _ _ _ d I _
    _ = _ := Hypergraph.toTensor_stack d I g.graph h.graph

/-- Composition of graph presentations preserves tensor composition on a duplicate-free domain. -/
@[simp] theorem toTensor_compose [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (g : FiniteGraph G n m) (h : FiniteGraph G m k) :
    (compose g h).toTensor d I = Tensor.compose d (g.toTensor d I) (h.toTensor d I) := by
  calc
    _ = (Hypergraph.compose g.graph h.graph).toTensor d I :=
      toTensor_instances _ _ _ _ _ _ d I _
    _ = _ := Hypergraph.toTensor_compose d hd I g.graph h.graph

@[simp] theorem toTensor_mapLabels [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : H → List A → List A → R) (f : G → H)
    (g : FiniteGraph G n m) :
    (g.mapLabels f).toTensor d I = g.toTensor d (fun label => I (f label)) := rfl

end FiniteGraph
end TensorLean
