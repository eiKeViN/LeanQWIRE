/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.OfFn

/-!
# Directed labelled hypergraphs with ordered boundaries

Vertex and edge carriers are independent. Every vertex in the carrier belongs to the graph,
including isolated vertices. Ordered port lists and boundary maps may repeat vertices.
Finite carriers are required by interpretation, rather than by the incidence data itself.
-/

@[expose] public section

namespace TensorLean

/-- A directed labelled hyperedge with ordered, possibly repeated ports. -/
@[ext] structure Hyperedge (G V : Type*) where
  label : G
  inputs : List V
  outputs : List V
  deriving DecidableEq

namespace Hyperedge

/-- Change vertex names without changing the label or port order. -/
def mapVertices {G V W : Type*} (f : V → W) (e : Hyperedge G V) : Hyperedge G W :=
  ⟨e.label, e.inputs.map f, e.outputs.map f⟩

/-- Change the generator label without changing incidence. -/
def mapLabel {G H V : Type*} (f : G → H) (e : Hyperedge G V) : Hyperedge H V :=
  ⟨f e.label, e.inputs, e.outputs⟩

@[simp] theorem mapVertices_id {G V : Type*} (e : Hyperedge G V) :
    e.mapVertices id = e := by cases e; simp [mapVertices]

@[simp] theorem mapVertices_comp {G U V W : Type*} (e : Hyperedge G U)
    (f : U → V) (g : V → W) :
    (e.mapVertices f).mapVertices g = e.mapVertices (g ∘ f) := by
  cases e; simp [mapVertices, List.map_map]

end Hyperedge

/-- A boundary hypergraph. Edge identities are the elements of `E`, independently of labels.
All vertices in `V` are present, so an unused vertex is retained as a closed component. -/
@[ext] structure Hypergraph (G V E : Type*) (n m : ℕ) where
  edge : E → Hyperedge G V
  inputs : Fin n → V
  outputs : Fin m → V

namespace Hypergraph

variable {G H U V W E F : Type*} {n m p q : ℕ}

/-- Map vertices into the full target carrier. Noninjective maps identify vertices;
nonsurjective maps add isolated target vertices. Tensor invariance requires a bijection. -/
def mapVertices (f : V → W) (g : Hypergraph G V E n m) : Hypergraph G W E n m where
  edge e := (g.edge e).mapVertices f
  inputs := f ∘ g.inputs
  outputs := f ∘ g.outputs

/-- Reindex edges by precomposition. Only bijections preserve their multiplicity. -/
def reindexEdges (f : F → E) (g : Hypergraph G V E n m) : Hypergraph G V F n m :=
  { g with edge := g.edge ∘ f }

/-- Apply a map of generator labels, as in the source's `CospanHyperGraph/Hom.v`. -/
def mapLabels (f : G → H) (g : Hypergraph G V E n m) : Hypergraph H V E n m where
  edge e := (g.edge e).mapLabel f
  inputs := g.inputs
  outputs := g.outputs

@[simp] theorem mapVertices_id (g : Hypergraph G V E n m) : g.mapVertices id = g := by
  ext e <;> simp [mapVertices]

@[simp] theorem mapVertices_comp (g : Hypergraph G U E n m) (f : U → V) (h : V → W) :
    (g.mapVertices f).mapVertices h = g.mapVertices (h ∘ f) := by
  ext e <;> simp [mapVertices, Hyperedge.mapVertices_comp, Function.comp_def]

@[simp] theorem mapLabels_id (g : Hypergraph G V E n m) : g.mapLabels id = g := rfl

@[simp] theorem mapLabels_comp {K : Type*} (g : Hypergraph G V E n m)
    (f : G → H) (h : H → K) :
    (g.mapLabels f).mapLabels h = g.mapLabels (h ∘ f) := rfl

/-- Independently biject vertices and edge identities, preserving labels, ordered incidence
and both ordered boundaries. This is stronger than equality of interpreted tensors. -/
structure Iso (g : Hypergraph G V E n m) (h : Hypergraph G W F n m) where
  vertices : V ≃ W
  edges : E ≃ F
  edge_eq (e : E) : h.edge (edges e) = (g.edge e).mapVertices vertices
  inputs_eq (i : Fin n) : h.inputs i = vertices (g.inputs i)
  outputs_eq (i : Fin m) : h.outputs i = vertices (g.outputs i)

/-- Reflexive graph isomorphism. -/
def Iso.refl (g : Hypergraph G V E n m) : Iso g g where
  vertices := Equiv.refl V
  edges := Equiv.refl E
  edge_eq e := (Hyperedge.mapVertices_id (g.edge e)).symm
  inputs_eq _ := rfl
  outputs_eq _ := rfl

/-- Reverse the two independent renamings of a graph isomorphism. -/
def Iso.symm {g : Hypergraph G V E n m} {h : Hypergraph G W F n m}
    (i : Iso g h) : Iso h g where
  vertices := i.vertices.symm
  edges := i.edges.symm
  edge_eq e := by
    have he := congrArg (Hyperedge.mapVertices i.vertices.symm) (i.edge_eq (i.edges.symm e))
    rw [Hyperedge.mapVertices_comp] at he
    have hf : i.vertices.symm ∘ i.vertices = id := by funext x; simp
    rw [hf, Hyperedge.mapVertices_id] at he
    simpa using he.symm
  inputs_eq j := by rw [i.inputs_eq]; simp
  outputs_eq j := by rw [i.outputs_eq]; simp

/-- Compose vertex and edge renamings without changing the ordered boundaries. -/
def Iso.trans {X Y : Type*} {g : Hypergraph G V E n m} {h : Hypergraph G W F n m}
    {k : Hypergraph G X Y n m} (i : Iso g h) (j : Iso h k) : Iso g k where
  vertices := i.vertices.trans j.vertices
  edges := i.edges.trans j.edges
  edge_eq e := by
    rw [Equiv.trans_apply, j.edge_eq, i.edge_eq, Hyperedge.mapVertices_comp]
    rfl
  inputs_eq a := by rw [j.inputs_eq, i.inputs_eq]; rfl
  outputs_eq a := by rw [j.outputs_eq, i.outputs_eq]; rfl

/-- Structural equivalence retains every isolated vertex and every parallel edge. -/
def Isomorphic (g : Hypergraph G V E n m) (h : Hypergraph G W F n m) : Prop :=
  Nonempty (Iso g h)

theorem Isomorphic.refl (g : Hypergraph G V E n m) : Isomorphic g g := ⟨Iso.refl g⟩

theorem Isomorphic.symm {g : Hypergraph G V E n m} {h : Hypergraph G W F n m}
    (i : Isomorphic g h) : Isomorphic h g := i.map Iso.symm

theorem Isomorphic.trans {X Y : Type*} {g : Hypergraph G V E n m}
    {h : Hypergraph G W F n m} {k : Hypergraph G X Y n m}
    (i : Isomorphic g h) (j : Isomorphic h k) : Isomorphic g k := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  exact ⟨i.trans j⟩

end Hypergraph
end TensorLean
