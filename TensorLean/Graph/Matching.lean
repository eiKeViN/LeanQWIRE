/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Semantics
public import ForMathlib.Basic.PEquiv

/-!
# Checked incidence embeddings

An embedding keeps every pattern vertex and edge identity distinct and preserves each
edge's ordered ports. Pattern boundaries are mapped to host vertices, independently of
the host's external boundary. A successful incidence match is not yet a decomposition
of the host into a valid rewriting context.

Labels remain separate obligations, so checking the finite shape does not require
decidable equality of mathematical parameters in generator labels.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G H A R V W E F : Type*} {i j n m : ℕ}

/-- An injective incidence embedding, with generator labels left as obligations.
The host may have additional vertices and edges incident to the image. -/
structure EmbeddingShape (g : Hypergraph G V E i j) (h : Hypergraph H W F n m) where
  vertices : V ↪ W
  edges : E ↪ F
  edge_inputs_eq (e : E) : (h.edge (edges e)).inputs = (g.edge e).inputs.map vertices
  edge_outputs_eq (e : E) : (h.edge (edges e)).outputs = (g.edge e).outputs.map vertices

namespace EmbeddingShape

variable {g : Hypergraph G V E i j} {h : Hypergraph H W F n m}

/-- The identity incidence embedding. -/
def refl (g : Hypergraph G V E i j) : EmbeddingShape g g where
  vertices := Function.Embedding.refl V
  edges := Function.Embedding.refl E
  edge_inputs_eq e := by change (g.edge e).inputs = (g.edge e).inputs.map id; simp
  edge_outputs_eq e := by change (g.edge e).outputs = (g.edge e).outputs.map id; simp

/-- Compose incidence embeddings without imposing conditions on external boundaries. -/
def trans {K X Y : Type*} {a b : ℕ} {k : Hypergraph K X Y a b}
    (s : EmbeddingShape g h) (t : EmbeddingShape h k) : EmbeddingShape g k where
  vertices := s.vertices.trans t.vertices
  edges := s.edges.trans t.edges
  edge_inputs_eq e := by
    rw [Function.Embedding.trans_apply, t.edge_inputs_eq, s.edge_inputs_eq, List.map_map]
    rfl
  edge_outputs_eq e := by
    rw [Function.Embedding.trans_apply, t.edge_outputs_eq, s.edge_outputs_eq, List.map_map]
    rfl

/-- Images of the ordered pattern inputs; these may lie inside the host. -/
def inputImages (s : EmbeddingShape g h) : Fin i → W := s.vertices ∘ g.inputs

/-- Images of the ordered pattern outputs; these may lie inside the host. -/
def outputImages (s : EmbeddingShape g h) : Fin j → W := s.vertices ∘ g.outputs

/-- Placements are distinguished by their vertex and edge images, independently of proofs. -/
def SamePlacement (s t : EmbeddingShape g h) : Prop :=
  (∀ v, s.vertices v = t.vertices v) ∧ ∀ e, s.edges e = t.edges e

instance [Fintype V] [Fintype E] [DecidableEq W] [DecidableEq F]
    (s t : EmbeddingShape g h) : Decidable (s.SamePlacement t) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop)))

/-- A finite executable comparison of two occurrence placements. -/
def samePlacement [Fintype V] [Fintype E] [DecidableEq W] [DecidableEq F]
    (s t : EmbeddingShape g h) : Bool := decide (s.SamePlacement t)

@[simp] theorem samePlacement_eq_true [Fintype V] [Fintype E]
    [DecidableEq W] [DecidableEq F] (s t : EmbeddingShape g h) :
    s.samePlacement t = true ↔ s.SamePlacement t := by simp [samePlacement]

/-- Generator obligations for every independent matched pattern edge. -/
def LabelsRelated (r : G → H → Prop) (s : EmbeddingShape g h) : Prop :=
  ∀ e, r (g.edge e).label (h.edge (s.edges e)).label

/-- Remaining label pairs, preserving multiplicity without choosing an order on labels. -/
def labelPairs [Fintype E] (s : EmbeddingShape g h) : Multiset (G × H) :=
  Finset.univ.val.map fun e => ((g.edge e).label, (h.edge (s.edges e)).label)

theorem labelsRelated_iff [Fintype E] (r : G → H → Prop) (s : EmbeddingShape g h) :
    s.LabelsRelated r ↔ ∀ p ∈ s.labelPairs, r p.1 p.2 := by
  simp [LabelsRelated, labelPairs]

/-- A sound finite Boolean filter discharges labels without deciding the chosen relation. -/
def checkLabels [Fintype E] (s : EmbeddingShape g h) (r : G → H → Prop)
    (test : G → H → Bool) (sound : ∀ a b, test a b = true → r a b) :
    Option {s' : EmbeddingShape g h // s'.LabelsRelated r} :=
  if ht : ∀ e, test (g.edge e).label (h.edge (s.edges e)).label = true then
    some ⟨s, fun e => sound _ _ (ht e)⟩
  else none

/-- Interpretation-compatible labels give equal values on each matched edge after pullback.
This does not assert equality with the tensor of the entire host graph. -/
theorem edgeValue_eq {r : G → H → Prop} (s : EmbeddingShape g h)
    (hr : s.LabelsRelated r) (d : Domain A)
    (I : G → List A → List A → R) (J : H → List A → List A → R)
    (hI : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I a xs ys = J b xs ys)
    (ρ : W → A) (hρ : ∀ w, d.Supported (ρ w)) (e : E) :
    edgeValue J (h.edge (s.edges e)) ρ = edgeValue I (g.edge e) (ρ ∘ s.vertices) := by
  unfold edgeValue
  rw [s.edge_inputs_eq, s.edge_outputs_eq, List.map_map, List.map_map]
  symm
  apply hI _ _ (hr e)
  · intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hρ (s.vertices v)
  · intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hρ (s.vertices v)

/-- Product of the selected host edges, indexed by their pattern identities. -/
def selectedValue [Fintype E] [CommMonoid R] (s : EmbeddingShape g h)
    (J : H → List A → List A → R) (ρ : W → A) : R :=
  ∏ e, edgeValue J (h.edge (s.edges e)) ρ

/-- The selected host-edge product agrees with the pattern's product under pullback. -/
theorem selectedValue_eq [Fintype E] [CommMonoid R] {r : G → H → Prop}
    (s : EmbeddingShape g h) (hr : s.LabelsRelated r) (d : Domain A)
    (I : G → List A → List A → R) (J : H → List A → List A → R)
    (hI : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I a xs ys = J b xs ys)
    (ρ : W → A) (hρ : ∀ w, d.Supported (ρ w)) :
    s.selectedValue J ρ = g.value I (ρ ∘ s.vertices) := by
  apply Finset.prod_congr rfl
  intro e _
  exact s.edgeValue_eq hr d I J hI ρ hρ e

end EmbeddingShape

/-- Check total injective maps and every ordered incidence constraint before constructing
an embedding certificate. Pattern/host external boundaries are deliberately independent. -/
def checkEmbeddingShape [Fintype V] [Fintype E] [DecidableEq W]
    (g : Hypergraph G V E i j) (h : Hypergraph H W F n m)
    (pv : V ≃. W) (pe : E ≃. F) : Option (EmbeddingShape g h) :=
  match pv.toEmbedding?, pe.toEmbedding? with
  | some vertices, some edges =>
      if hs : ∀ e, (h.edge (edges e)).inputs = (g.edge e).inputs.map vertices ∧
          (h.edge (edges e)).outputs = (g.edge e).outputs.map vertices then
        some {
          vertices := vertices
          edges := edges
          edge_inputs_eq := fun e => (hs e).1
          edge_outputs_eq := fun e => (hs e).2 }
      else none
  | _, _ => none

end TensorLean.Hypergraph
