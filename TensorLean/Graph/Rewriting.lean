/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Context
public import TensorLean.Graph.Rewrite.Cut
public import TensorLean.Graph.Matching.Search

/-!
# Checked graph contexts at selected occurrences

Cut extraction proposes the complementary context. Canonical partial maps then undergo the
complete graph checker, and the resulting certificate also rechecks alignment with the
requested occurrence. Shape checking leaves exact generator-label obligations available to
callers whose labels do not have executable equality. Replacement uses the actual quotient
plug operation; semantic soundness requires a proved rule and a well-formed selected domain.
-/

@[expose] public section

namespace TensorLean.GraphRewrite

variable {G A R : Type*} {i j n m : ℕ}

/-- The whole-context bijection must realize the requested vertex and edge placement. -/
def Aligned (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (s : Hypergraph.EmbeddingShape lhs.graph host.graph)
    (context : GraphContext G n m i j)
    (shape : Hypergraph.IsoShape (context.plug lhs).graph host.graph) : Prop :=
  (∀ v, shape.vertices (GraphContext.holeVertex context lhs v) = s.vertices v) ∧
    ∀ e, shape.edges (GraphContext.holeEdge context lhs e) = s.edges e

instance (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (s : Hypergraph.EmbeddingShape lhs.graph host.graph)
    (context : GraphContext G n m i j)
    (shape : Hypergraph.IsoShape (context.plug lhs).graph host.graph) :
    Decidable (Aligned lhs host s context shape) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop)))

/-- A whole-context shape certificate tied to an actual chosen occurrence. -/
structure Shape (lhs : FiniteGraph G i j) (host : FiniteGraph G n m) where
  occurrence : Hypergraph.EmbeddingShape lhs.graph host.graph
  context : GraphContext G n m i j
  shape : Hypergraph.IsoShape (context.plug lhs).graph host.graph
  aligned : Aligned lhs host occurrence context shape

/-- A context whose complete graph and selected occurrence have both been certified. -/
structure Decomposition (lhs : FiniteGraph G i j) (host : FiniteGraph G n m) where
  occurrence : Hypergraph.EmbeddingShape lhs.graph host.graph
  context : GraphContext G n m i j
  iso : Hypergraph.Iso (context.plug lhs).graph host.graph
  vertices_match (v : lhs.Vertex) :
    iso.vertices (GraphContext.holeVertex context lhs v) = occurrence.vertices v
  edges_match (e : lhs.Edge) :
    iso.edges (GraphContext.holeEdge context lhs e) = occurrence.edges e

/-- Exact labels remain separate from finite structural acceptance. -/
def Shape.LabelsEqual {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Shape lhs host) : Prop := s.shape.LabelsRelated Eq

instance [DecidableEq G] {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Shape lhs host) : Decidable s.LabelsEqual :=
  inferInstanceAs (Decidable (s.shape.LabelsRelated Eq))

/-- Supplied label proofs promote a checked shape without deciding label equality. -/
def Shape.toDecomposition {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Shape lhs host) (labels : s.LabelsEqual) : Decomposition lhs host where
  occurrence := s.occurrence
  context := s.context
  iso := s.shape.toIso labels
  vertices_match := s.aligned.1
  edges_match := s.aligned.2

/-- Recheck occurrence alignment of an independently supplied exact graph certificate. -/
def checkDecomposition {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Hypergraph.EmbeddingShape lhs.graph host.graph)
    (context : GraphContext G n m i j)
    (iso : Hypergraph.Iso (context.plug lhs).graph host.graph) :
    Option (Decomposition lhs host) :=
  if hv : ∀ v, iso.vertices (GraphContext.holeVertex context lhs v) = s.vertices v then
    if he : ∀ e, iso.edges (GraphContext.holeEdge context lhs e) = s.edges e then
      some ⟨s, context, iso, hv, he⟩
    else none
  else none

/-- Propose the full quotient-to-host maps from context inclusions and the chosen match,
then independently check total bijectivity, ordered incidence, boundaries and alignment. -/
def checkContextShapeAt (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (s : Hypergraph.EmbeddingShape lhs.graph host.graph)
    (context : GraphContext G n m i j)
    (contextVertices : context.Vertex → host.Vertex)
    (contextEdges : context.Edge → host.Edge) : Option (Shape lhs host) :=
  let glued := context.plug lhs
  let vertexPairs :=
    context.order.vertices.map (fun v => (GraphContext.contextVertex context lhs v,
      contextVertices v)) ++
      lhs.order.vertices.map (fun v => (GraphContext.holeVertex context lhs v, s.vertices v))
  let edgePairs :=
    context.order.edges.map (fun e => (GraphContext.contextEdge context lhs e, contextEdges e)) ++
      lhs.order.edges.map (fun e => (GraphContext.holeEdge context lhs e, s.edges e))
  match (⊥ : glued.Vertex ≃. host.Vertex).insertPairs vertexPairs with
  | none => none
  | some vertices =>
      match (⊥ : glued.Edge ≃. host.Edge).insertPairs edgePairs with
      | none => none
      | some edges =>
          match Hypergraph.checkIsoShape glued.graph host.graph vertices edges with
          | none => none
          | some shape =>
              if h : Aligned lhs host s context shape then some ⟨s, context, shape, h⟩
              else none

/-- Cut and certify a selected incidence embedding, leaving generator equality unproved. -/
def decomposeShapeAt (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (s : Hypergraph.EmbeddingShape lhs.graph host.graph) : Option (Shape lhs host) :=
  match Hypergraph.EmbeddingShape.cut? (P := lhs) (H := host) s with
  | none => none
  | some cut => checkContextShapeAt lhs host s cut.context cut.vertices cut.edges

/-- Discharge every exact-label obligation of a finite context shape. -/
def Shape.checkLabels [DecidableEq G] {lhs : FiniteGraph G i j}
    {host : FiniteGraph G n m} (s : Shape lhs host) : Option (Decomposition lhs host) :=
  if h : s.LabelsEqual then some (s.toDecomposition h) else none

/-- Certify a specified occurrence, including the complete exact-label host context. -/
def decomposeAt [DecidableEq G] (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (s : Hypergraph.EmbeddingShape lhs.graph host.graph) : Option (Decomposition lhs host) :=
  match decomposeShapeAt lhs host s with
  | none => none
  | some shape => shape.checkLabels

/-- Select an occurrence from bounded distinct incidence matches, then check its context.
An unavailable occurrence, dangling incidence or incomplete traversal can fail conservatively. -/
def decomposeShapeBy (labelTest : G → G → Bool)
    (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (occurrence : ℕ := 0) (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (Shape lhs host) :=
  let placements := Hypergraph.findEmbeddingShapesByWith (occurrence + 1)
    labelTest lhs.order host.order lhs.graph host.graph config
  match placements[occurrence]? with
  | none => none
  | some selected => decomposeShapeAt lhs host selected

/-- Exact-label specialization of shape discovery and independent label checking. -/
def decompose [DecidableEq G] (lhs : FiniteGraph G i j) (host : FiniteGraph G n m)
    (occurrence : ℕ := 0) (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (Decomposition lhs host) :=
  match decomposeShapeBy (fun a b => decide (a = b)) lhs host occurrence config with
  | none => none
  | some shape => shape.checkLabels

/-- Related-label acceptance retains the source graph relation rather than replacing it
by exact label equality. All generator obligations must still be discharged. -/
theorem Shape.relIsomorphic {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Shape lhs host) {r : G → G → Prop} (labels : s.shape.LabelsRelated r) :
    Hypergraph.RelIsomorphic r (s.context.plug lhs).graph host.graph :=
  s.shape.toRelIsomorphic labels

/-- Interpretation-compatible generator obligations preserve the complete original graph,
even when their relation is not decidable or is weaker than exact label equality. -/
theorem Shape.original_toTensor [DecidableEq A] [CommSemiring R]
    {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Shape lhs host) {r : G → G → Prop} (labels : s.shape.LabelsRelated r)
    (d : Domain A) (I : G → List A → List A → R)
    (compatible : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I a xs ys = I b xs ys) :
    host.toTensor d I = (s.context.plug lhs).toTensor d I :=
  s.shape.toTensor_eq labels d I I compatible

/-- A relation-labelled shape can be rewritten after proving both its generator obligations
and the local rule. No executable equality or decision procedure on labels is required. -/
theorem Shape.replace_semanticEq [DecidableEq A] [CommSemiring R]
    {lhs rhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (s : Shape lhs host) {r : G → G → Prop} (labels : s.shape.LabelsRelated r)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (compatible : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I a xs ys = I b xs ys)
    (rule : Tensor.EqOn d (lhs.toTensor d I) (rhs.toTensor d I)) :
    Tensor.EqOn d (host.toTensor d I) ((s.context.plug rhs).toTensor d I) := by
  rw [s.original_toTensor labels d I compatible]
  exact GraphContext.plug_congr d hd I s.context rule

/-- Replace the hole using actual quotient gluing; no new match search is performed. -/
def Decomposition.replace {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (D : Decomposition lhs host) (rhs : FiniteGraph G i j) : FiniteGraph G n m :=
  D.context.plug rhs

/-- The checked original context preserves raw graph semantics. -/
theorem Decomposition.original_toTensor [DecidableEq A] [CommSemiring R]
    {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (D : Decomposition lhs host) (d : Domain A) (I : G → List A → List A → R) :
    host.toTensor d I = (D.context.plug lhs).toTensor d I := D.iso.toTensor_eq d I

/-- A proved rule preserves supported semantics in every certified context.
The rule is local; the complete-host relation comes from the independently checked `Iso`. -/
theorem Decomposition.replace_semanticEq [DecidableEq A] [CommSemiring R]
    {lhs rhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (D : Decomposition lhs host) (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R)
    (rule : Tensor.EqOn d (lhs.toTensor d I) (rhs.toTensor d I)) :
    Tensor.EqOn d (host.toTensor d I) ((D.replace rhs).toTensor d I) := by
  rw [D.original_toTensor d I]
  exact GraphContext.plug_congr d hd I D.context rule

end TensorLean.GraphRewrite
