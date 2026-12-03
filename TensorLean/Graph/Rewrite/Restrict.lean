/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Presentation

/-!
# Checked restrictions of finite incidence graphs

Native subtypes retain selected host vertices and edge identities. A finite guard checks
that every retained ordered port and external boundary belongs to the selected vertices.
Traversal lists are filtered from the supplied host order; they remain search choices,
rather than completeness premises of the resulting graph.
-/

@[expose] public section

namespace TensorLean.FiniteGraph

variable {G : Type*} {n m a b : ℕ}

/-- Closure conditions for restricting incidence data to chosen vertex and edge predicates. -/
def RestrictionClosed (H : FiniteGraph G n m)
    (vertices : H.Vertex → Prop) (edges : H.Edge → Prop)
    (inputs : Fin a → H.Vertex) (outputs : Fin b → H.Vertex) : Prop :=
  (∀ e, edges e → ∀ v,
    v ∈ (H.graph.edge e).inputs ∨ v ∈ (H.graph.edge e).outputs → vertices v) ∧
    (∀ i, vertices (inputs i)) ∧ ∀ j, vertices (outputs j)

instance (H : FiniteGraph G n m)
    (vertices : H.Vertex → Prop) (edges : H.Edge → Prop)
    [DecidablePred vertices] [DecidablePred edges]
    (inputs : Fin a → H.Vertex) (outputs : Fin b → H.Vertex) :
    Decidable (RestrictionClosed H vertices edges inputs outputs) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop) ∧ (_ : Prop)))

/-- Checked closure data for a native subtype restriction of a finite graph. -/
structure Restriction (H : FiniteGraph G n m)
    (vertices : H.Vertex → Prop) (edges : H.Edge → Prop)
    (inputs : Fin a → H.Vertex) (outputs : Fin b → H.Vertex) : Type where
  closed : RestrictionClosed H vertices edges inputs outputs

namespace Restriction

variable {H : FiniteGraph G n m}
  {vertices : H.Vertex → Prop} {edges : H.Edge → Prop}
  {inputs : Fin a → H.Vertex} {outputs : Fin b → H.Vertex}

/-- Restrict each ordered incidence list using its membership proof. -/
def graph (r : Restriction H vertices edges inputs outputs) :
    Hypergraph G {v // vertices v} {e // edges e} a b where
  edge e :=
    ⟨(H.graph.edge e.val).label,
      (H.graph.edge e.val).inputs.attach.map fun v =>
        ⟨v.val, r.closed.1 e.val e.property v.val (Or.inl v.property)⟩,
      (H.graph.edge e.val).outputs.attach.map fun v =>
        ⟨v.val, r.closed.1 e.val e.property v.val (Or.inr v.property)⟩⟩
  inputs i := ⟨inputs i, r.closed.2.1 i⟩
  outputs j := ⟨outputs j, r.closed.2.2 j⟩

/-- Package the actual restricted graph and filter the chosen traversal lists. -/
def toFiniteGraph [DecidablePred vertices] [DecidablePred edges]
    (r : Restriction H vertices edges inputs outputs) : FiniteGraph G a b :=
  ofGraph r.graph
    ⟨H.order.vertices.filterMap (fun v => if hv : vertices v then some ⟨v, hv⟩ else none),
      H.order.edges.filterMap (fun e => if he : edges e then some ⟨e, he⟩ else none)⟩

/-- The retained vertices embed into their original host carrier. -/
def vertexInclusion (_r : Restriction H vertices edges inputs outputs) :
    {v // vertices v} ↪ H.Vertex := ⟨Subtype.val, Subtype.val_injective⟩

/-- The retained edges keep their independent host identities. -/
def edgeInclusion (_r : Restriction H vertices edges inputs outputs) :
    {e // edges e} ↪ H.Edge := ⟨Subtype.val, Subtype.val_injective⟩

/-- Restriction preserves labels, ordered ports and every repeated occurrence. -/
@[simp] theorem edge_eq (r : Restriction H vertices edges inputs outputs)
    (e : {e // edges e}) :
    (r.graph.edge e).mapVertices Subtype.val = H.graph.edge e.val := by
  apply Hyperedge.ext <;> simp [graph, Hyperedge.mapVertices, List.map_map]

@[simp] theorem inputs_eq (r : Restriction H vertices edges inputs outputs) (i : Fin a) :
    (r.graph.inputs i).val = inputs i := rfl

@[simp] theorem outputs_eq (r : Restriction H vertices edges inputs outputs) (j : Fin b) :
    (r.graph.outputs j).val = outputs j := rfl

end Restriction

/-- Recheck all selected incidence and boundaries before constructing a restriction. -/
def restrict? (H : FiniteGraph G n m)
    (vertices : H.Vertex → Prop) (edges : H.Edge → Prop)
    [DecidablePred vertices] [DecidablePred edges]
    (inputs : Fin a → H.Vertex) (outputs : Fin b → H.Vertex) :
    Option (Restriction H vertices edges inputs outputs) :=
  if h : RestrictionClosed H vertices edges inputs outputs then some ⟨h⟩ else none

/-- The finite guard is exact for the stated restriction closure conditions. -/
@[simp] theorem restrict?_isSome (H : FiniteGraph G n m)
    (vertices : H.Vertex → Prop) (edges : H.Edge → Prop)
    [DecidablePred vertices] [DecidablePred edges]
    (inputs : Fin a → H.Vertex) (outputs : Fin b → H.Vertex) :
    (restrict? H vertices edges inputs outputs).isSome = true ↔
      RestrictionClosed H vertices edges inputs outputs := by
  simp [restrict?]

end TensorLean.FiniteGraph
