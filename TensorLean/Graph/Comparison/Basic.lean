/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Relations

/-!
# Checked graph shapes and separate generator obligations

An `IsoShape` bijects all vertex and edge identities and preserves ordered incidence and
boundaries. It deliberately leaves labels unproved: a structural search can return the
remaining generator obligations even when labels contain noncomputable parameters.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G H A R V W E F : Type*} {n m : ℕ}

/-- A full structural graph isomorphism with generator labels left as separate obligations. -/
structure IsoShape (g : Hypergraph G V E n m) (h : Hypergraph H W F n m) where
  vertices : V ≃ W
  edges : E ≃ F
  edge_inputs_eq (e : E) : (h.edge (edges e)).inputs = (g.edge e).inputs.map vertices
  edge_outputs_eq (e : E) : (h.edge (edges e)).outputs = (g.edge e).outputs.map vertices
  inputs_eq (i : Fin n) : h.inputs i = vertices (g.inputs i)
  outputs_eq (i : Fin m) : h.outputs i = vertices (g.outputs i)

namespace IsoShape

variable {g : Hypergraph G V E n m} {h : Hypergraph H W F n m}

/-- Generator obligations at each independent source edge identity. -/
def LabelsRelated (r : G → H → Prop) (s : IsoShape g h) : Prop :=
  ∀ e, r (g.edge e).label (h.edge (s.edges e)).label

/-- The finite multiset of outstanding label pairs, keeping parallel edges independently.
No choice of edge enumeration or decidable equality on labels is needed. -/
def labelPairs [Fintype E] (s : IsoShape g h) : Multiset (G × H) :=
  Finset.univ.val.map fun e =>
    ((g.edge e).label, (h.edge (s.edges e)).label)

/-- Discharging every listed pair is precisely the supplied relation on every edge. -/
theorem labelsRelated_iff [Fintype E] (r : G → H → Prop) (s : IsoShape g h) :
    s.LabelsRelated r ↔ ∀ p ∈ s.labelPairs, r p.1 p.2 := by
  simp [LabelsRelated, labelPairs]

/-- Label obligations turn a checked structural shape into the intended graph relation. -/
theorem toRelIsomorphic (s : IsoShape g h) {r : G → H → Prop}
    (hr : s.LabelsRelated r) : RelIsomorphic r g h := by
  let t := (g.mapVertices s.vertices).reindexEdges s.edges.symm
  refine ⟨t, ⟨?_, ?_⟩⟩
  · exact ⟨{
      vertices := s.vertices
      edges := s.edges
      edge_eq := fun e => by simp [t, reindexEdges, mapVertices]
      inputs_eq := fun _ => rfl
      outputs_eq := fun _ => rfl }⟩
  · refine {
      inputs_eq := ?_
      outputs_eq := ?_
      edge_inputs_eq := ?_
      edge_outputs_eq := ?_
      label_rel := ?_ }
    · funext i
      exact (s.inputs_eq i).symm
    · funext i
      exact (s.outputs_eq i).symm
    · intro e
      simpa [t, reindexEdges, mapVertices, Hyperedge.mapVertices] using
        (s.edge_inputs_eq (s.edges.symm e)).symm
    · intro e
      simpa [t, reindexEdges, mapVertices, Hyperedge.mapVertices] using
        (s.edge_outputs_eq (s.edges.symm e)).symm
    · intro e
      simpa [t, reindexEdges, mapVertices, Hyperedge.mapVertices] using hr (s.edges.symm e)

/-- A checked shape with interpretation-compatible generator obligations preserves tensors. -/
theorem toTensor_eq [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq A] [CommSemiring R]
    (s : IsoShape g h) {r : G → H → Prop} (hr : s.LabelsRelated r)
    (d : Domain A) (I : G → List A → List A → R) (J : H → List A → List A → R)
    (hI : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I a xs ys = J b xs ys) :
    h.toTensor d J = g.toTensor d I :=
  (s.toRelIsomorphic hr).toTensor_eq d I J hI

/-- A sound executable label filter can discharge the obligations without deciding `r`. -/
def checkLabels [Fintype E] (s : IsoShape g h) (r : G → H → Prop)
    (test : G → H → Bool) (sound : ∀ a b, test a b = true → r a b) :
    Option {s' : IsoShape g h // s'.LabelsRelated r} :=
  if ht : ∀ e, test (g.edge e).label (h.edge (s.edges e)).label = true then
    some ⟨s, fun e => sound _ _ (ht e)⟩
  else none

end IsoShape

namespace IsoShape

variable {g : Hypergraph G V E n m} {h : Hypergraph G W F n m}

/-- Exact label equality recovers the ordinary graph-isomorphism witness. -/
def toIso (s : IsoShape g h) (hr : s.LabelsRelated Eq) : Iso g h where
  vertices := s.vertices
  edges := s.edges
  edge_eq e := by
    apply Hyperedge.ext
    · exact (hr e).symm
    · exact s.edge_inputs_eq e
    · exact s.edge_outputs_eq e
  inputs_eq := s.inputs_eq
  outputs_eq := s.outputs_eq

end IsoShape

/-- Forget exact generator equality while retaining the existing structural bijections. -/
def Iso.toShape {g : Hypergraph G V E n m} {h : Hypergraph G W F n m}
    (i : Iso g h) : IsoShape g h where
  vertices := i.vertices
  edges := i.edges
  edge_inputs_eq e := congrArg Hyperedge.inputs (i.edge_eq e)
  edge_outputs_eq e := congrArg Hyperedge.outputs (i.edge_eq e)
  inputs_eq := i.inputs_eq
  outputs_eq := i.outputs_eq

/-- Forgetting an exact isomorphism leaves already proved label obligations. -/
theorem Iso.toShape_labelsRelated {g : Hypergraph G V E n m}
    {h : Hypergraph G W F n m} (i : Iso g h) : i.toShape.LabelsRelated Eq :=
  fun e => (congrArg Hyperedge.label (i.edge_eq e)).symm

@[simp] theorem Iso.toShape_toIso {g : Hypergraph G V E n m}
    {h : Hypergraph G W F n m} (i : Iso g h) :
    i.toShape.toIso i.toShape_labelsRelated = i := by
  cases i
  rfl

@[simp] theorem IsoShape.toIso_toShape {g : Hypergraph G V E n m}
    {h : Hypergraph G W F n m} (s : IsoShape g h) (hr : s.LabelsRelated Eq) :
    (s.toIso hr).toShape = s := by
  cases s
  rfl

end TensorLean.Hypergraph
