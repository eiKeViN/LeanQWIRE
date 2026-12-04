/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Rewrite.Restrict
public import TensorLean.Graph.Matching

/-!
# Cutting a matched graph out of its host

Matched internal vertices and matched edge identities are removed from the context. Every
other host vertex remains, including isolated vertices. Ordered pattern boundary images
become the hole interface, retaining repetition and overlap. Extraction checks dangling
incidence but does not itself claim that plugging the pattern reconstructs the host: that
whole-graph claim belongs to the independent rewrite certificate.
-/

@[expose] public section

namespace TensorLean.Hypergraph.EmbeddingShape

variable {G K : Type*} {n m i j : ℕ}
  {P : FiniteGraph G i j} {H : FiniteGraph K n m}

/-- A pattern vertex exposed at at least one input or output position. -/
def BoundaryVertex (P : FiniteGraph G i j) (v : P.Vertex) : Prop :=
  (∃ a, P.graph.inputs a = v) ∨ ∃ b, P.graph.outputs b = v

instance (P : FiniteGraph G i j) : DecidablePred (BoundaryVertex P) :=
  fun _ => inferInstanceAs (Decidable ((_ : Prop) ∨ (_ : Prop)))

/-- Host vertices occupied by pattern vertices outside its whole ordered boundary. -/
def InternalImage (s : EmbeddingShape P.graph H.graph) (v : H.Vertex) : Prop :=
  ∃ p, s.vertices p = v ∧ ¬ BoundaryVertex P p

instance (s : EmbeddingShape P.graph H.graph) : DecidablePred s.InternalImage :=
  fun _ => inferInstanceAs (Decidable (∃ _, (_ : Prop) ∧ (_ : Prop)))

/-- Context vertices retain every host vertex except matched interior vertices. -/
def KeepVertex (s : EmbeddingShape P.graph H.graph) (v : H.Vertex) : Prop :=
  ¬ s.InternalImage v

instance (s : EmbeddingShape P.graph H.graph) : DecidablePred s.KeepVertex :=
  fun _ => inferInstanceAs (Decidable (¬ (_ : Prop)))

/-- Context edges are precisely the complement of the selected independent edge identities. -/
def KeepEdge (s : EmbeddingShape P.graph H.graph) (e : H.Edge) : Prop :=
  ¬ ∃ p, s.edges p = e

instance (s : EmbeddingShape P.graph H.graph) : DecidablePred s.KeepEdge :=
  fun _ => inferInstanceAs (Decidable (¬ ∃ _, (_ : Prop)))

theorem boundary_kept (s : EmbeddingShape P.graph H.graph) {p : P.Vertex}
    (hp : BoundaryVertex P p) : s.KeepVertex (s.vertices p) := by
  rintro ⟨q, hq, hinternal⟩
  exact hinternal (s.vertices.injective hq ▸ hp)

theorem input_kept (s : EmbeddingShape P.graph H.graph) (a : Fin i) :
    s.KeepVertex (s.inputImages a) :=
  s.boundary_kept (Or.inl ⟨a, rfl⟩)

theorem output_kept (s : EmbeddingShape P.graph H.graph) (b : Fin j) :
    s.KeepVertex (s.outputImages b) :=
  s.boundary_kept (Or.inr ⟨b, rfl⟩)

/-- An unselected vertex, in particular an unmatched isolated vertex, stays in the context. -/
theorem kept_of_not_in_image (s : EmbeddingShape P.graph H.graph) {v : H.Vertex}
    (hv : ¬ ∃ p, s.vertices p = v) : s.KeepVertex v := by
  rintro ⟨p, hp, _⟩
  exact hv ⟨p, hp⟩

/-- A matched interior belongs to the hole, rather than being duplicated in the context. -/
theorem internal_not_kept (s : EmbeddingShape P.graph H.graph) {p : P.Vertex}
    (hp : ¬ BoundaryVertex P p) : ¬ s.KeepVertex (s.vertices p) := by
  intro h
  exact h ⟨p, rfl, hp⟩

theorem matched_edge_not_kept (s : EmbeddingShape P.graph H.graph) (e : P.Edge) :
    ¬ s.KeepEdge (s.edges e) := by
  intro h
  exact h ⟨e, rfl⟩

/-- Every host edge belongs either to the selected image or to its exact complement. -/
theorem edge_partition (s : EmbeddingShape P.graph H.graph) (e : H.Edge) :
    (∃ p, s.edges p = e) ∨ s.KeepEdge e := by
  by_cases h : ∃ p, s.edges p = e
  · exact Or.inl h
  · exact Or.inr h

/-- Unmatched edge ports and external host boundaries cannot use a removed interior vertex. -/
def Dangling (s : EmbeddingShape P.graph H.graph) : Prop :=
  FiniteGraph.RestrictionClosed H s.KeepVertex s.KeepEdge H.graph.inputs H.graph.outputs

instance (s : EmbeddingShape P.graph H.graph) : Decidable s.Dangling :=
  inferInstanceAs (Decidable (FiniteGraph.RestrictionClosed H _ _ _ _))

/-- Closure-checked restriction carrying the compact hole's ordered external and inner ports. -/
abbrev Cut (s : EmbeddingShape P.graph H.graph) :=
  FiniteGraph.Restriction H s.KeepVertex s.KeepEdge
    (Tensor.append H.graph.inputs s.outputImages)
    (Tensor.append H.graph.outputs s.inputImages)

namespace Cut

variable {s : EmbeddingShape P.graph H.graph}

/-- The context receives hole outputs at its extra inputs and feeds hole inputs at its extra
outputs. No injectivity or disjointness of the ordered hole boundary is assumed. -/
def context (c : Cut s) : FiniteGraph K (n + j) (m + i) := c.toFiniteGraph

/-- Canonical inclusion of context vertices in the original host. -/
def vertices (c : Cut s) : c.context.Vertex ↪ H.Vertex := c.vertexInclusion

/-- Canonical inclusion of the complementary edge identities in the original host. -/
def edges (c : Cut s) : c.context.Edge ↪ H.Edge := c.edgeInclusion

@[simp] theorem edge_eq (c : Cut s) (e : c.context.Edge) :
    (c.context.graph.edge e).mapVertices c.vertices = H.graph.edge (c.edges e) :=
  FiniteGraph.Restriction.edge_eq c e

@[simp] theorem inputs_eq (c : Cut s) (a : Fin (n + j)) :
    c.vertices (c.context.graph.inputs a) =
      Tensor.append H.graph.inputs s.outputImages a := rfl

@[simp] theorem outputs_eq (c : Cut s) (b : Fin (m + i)) :
    c.vertices (c.context.graph.outputs b) =
      Tensor.append H.graph.outputs s.inputImages b := rfl

/-- The extracted data proves the external dangling condition independently of replugging. -/
theorem dangling (c : Cut s) : s.Dangling := by
  refine ⟨c.closed.1, ?_, ?_⟩
  · intro a
    simpa [Tensor.append] using c.closed.2.1 (Fin.castAdd j a)
  · intro b
    simpa [Tensor.append] using c.closed.2.2 (Fin.castAdd i b)

end Cut

/-- Extract the actual context restriction, preserving boundary ordering and overlap.
The independent whole-graph checker must still certify the requested selected occurrence. -/
def cut? (s : EmbeddingShape P.graph H.graph) : Option (Cut s) :=
  FiniteGraph.restrict? H s.KeepVertex s.KeepEdge
    (Tensor.append H.graph.inputs s.outputImages)
    (Tensor.append H.graph.outputs s.inputImages)

/-- Every successful extraction satisfies the external dangling condition. -/
theorem cut?_dangling (s : EmbeddingShape P.graph H.graph) {c : Cut s}
    (_h : cut? s = some c) : s.Dangling := c.dangling

/-- The extraction guard is exactly the external dangling condition. Ordered hole boundaries
automatically survive because the checked vertex embedding is injective. -/
@[simp] theorem cut?_isSome (s : EmbeddingShape P.graph H.graph) :
    (cut? s).isSome = true ↔ s.Dangling := by
  rw [cut?, FiniteGraph.restrict?_isSome]
  constructor
  · intro h
    exact Cut.dangling ⟨h⟩
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro a
      refine Fin.addCases (fun a => ?_) (fun b => ?_) a
      · simpa [Tensor.append] using h.2.1 a
      · simpa [Tensor.append] using s.output_kept b
    · intro b
      refine Fin.addCases (fun b => ?_) (fun a => ?_) b
      · simpa [Tensor.append] using h.2.2 b
      · simpa [Tensor.append] using s.input_kept a

end TensorLean.Hypergraph.EmbeddingShape
