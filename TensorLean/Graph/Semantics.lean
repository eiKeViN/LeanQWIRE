/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Basic
public import TensorLean.Graph.Sum

/-!
# Hypergraph tensor interpretation

All vertices, including boundary and isolated vertices, receive a summed selected value.
Boundary equalities constrain these values to the external ordered assignments. Edge values
are multiplied independently by edge identity, retaining parallel edges and ordered ports.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Hypergraph

variable {G H A R V W E F : Type*} {n m : ℕ}

/-- Value of one directed edge at an assignment; port lists retain their order and repeats. -/
def edgeValue (I : G → List A → List A → R) (e : Hyperedge G V) (ρ : V → A) : R :=
  I e.label (e.inputs.map ρ) (e.outputs.map ρ)

/-- Product indexed by edge identities. Equal labels/ports do not collapse parallel edges. -/
def value [Fintype E] [CommMonoid R] (I : G → List A → List A → R)
    (g : Hypergraph G V E n m) (ρ : V → A) : R :=
  ∏ e, edgeValue I (g.edge e) ρ

/-- The ordered external assignments agree with every corresponding internal vertex. -/
def BoundaryMatches (g : Hypergraph G V E n m) (ρ : V → A)
    (v : Boundary A n) (w : Boundary A m) : Prop :=
  ρ ∘ g.inputs = v ∧ ρ ∘ g.outputs = w

instance [DecidableEq A] (g : Hypergraph G V E n m) (ρ : V → A)
    (v : Boundary A n) (w : Boundary A m) : Decidable (g.BoundaryMatches ρ v w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Interpret a boundary hypergraph by summing all selected assignments. Raw domain
multiplicities are retained once for each vertex, including isolated vertices. -/
def toTensor [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R) (g : Hypergraph G V E n m) :
    Tensor A R n m :=
  fun v w => d.assignmentSum (fun ρ => if g.BoundaryMatches ρ v w then g.value I ρ else 0)

/-- The semantic equality compares only supported external assignments. -/
def SemanticEq [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m) : Prop :=
  Tensor.EqOn d (g.toTensor d I) (h.toTensor d I)

/-- Duplicate-free domains give the direct state-sum formula. -/
theorem toTensor_eq_sum [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (v : Boundary A n) (w : Boundary A m) :
    g.toTensor d I v w = ∑ ρ : V → {a // d.Supported a},
      if g.BoundaryMatches (fun x => (ρ x).val) v w then
        g.value I (fun x => (ρ x).val) else 0 :=
  d.assignmentSum_eq_sum hd _

@[simp] theorem edgeValue_mapVertices (I : G → List A → List A → R)
    (e : Hyperedge G V) (f : V → W) (ρ : W → A) :
    edgeValue I (e.mapVertices f) ρ = edgeValue I e (ρ ∘ f) := by
  simp [edgeValue, Hyperedge.mapVertices, List.map_map]

@[simp] theorem value_mapVertices [Fintype E] [CommMonoid R]
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (f : V → W) (ρ : W → A) :
    (g.mapVertices f).value I ρ = g.value I (ρ ∘ f) := by
  simp [value, mapVertices]

@[simp] theorem boundaryMatches_mapVertices (g : Hypergraph G V E n m)
    (f : V → W) (ρ : W → A) (v : Boundary A n) (w : Boundary A m) :
    (g.mapVertices f).BoundaryMatches ρ v w ↔ g.BoundaryMatches (ρ ∘ f) v w := Iff.rfl

/-- The products of isomorphic graphs agree after transporting the vertex assignment. -/
theorem Iso.value_eq [Fintype E] [Fintype F] [CommMonoid R]
    {g : Hypergraph G V E n m} {h : Hypergraph G W F n m} (i : Iso g h)
    (I : G → List A → List A → R) (ρ : W → A) :
    h.value I ρ = g.value I (ρ ∘ i.vertices) := by
  unfold value
  rw [← i.edges.prod_comp]
  apply Finset.prod_congr rfl
  intro e _
  rw [i.edge_eq, edgeValue_mapVertices]

/-- Isomorphisms preserve both ordered boundary constraints. -/
theorem Iso.boundaryMatches_iff {g : Hypergraph G V E n m}
    {h : Hypergraph G W F n m} (i : Iso g h) (ρ : W → A)
    (v : Boundary A n) (w : Boundary A m) :
    h.BoundaryMatches ρ v w ↔ g.BoundaryMatches (ρ ∘ i.vertices) v w := by
  have hi : ρ ∘ h.inputs = (ρ ∘ i.vertices) ∘ g.inputs := by
    funext x
    simp [Function.comp_def, i.inputs_eq]
  have ho : ρ ∘ h.outputs = (ρ ∘ i.vertices) ∘ g.outputs := by
    funext x
    simp [Function.comp_def, i.outputs_eq]
  simp only [BoundaryMatches, hi, ho]

/-- Independent bijections of all vertices and edge identities preserve the tensor
pointwise, even for raw duplicate-containing or empty domains. -/
theorem Iso.toTensor_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype E] [Fintype F] [DecidableEq A] [CommSemiring R]
    {g : Hypergraph G V E n m} {h : Hypergraph G W F n m} (i : Iso g h)
    (d : Domain A) (I : G → List A → List A → R) :
    h.toTensor d I = g.toTensor d I := by
  funext v w
  change d.assignmentSum (fun ρ : W → A =>
      if h.BoundaryMatches ρ v w then h.value I ρ else 0) =
    d.assignmentSum (fun ρ : V → A =>
      if g.BoundaryMatches ρ v w then g.value I ρ else 0)
  calc
    d.assignmentSum (fun ρ => if h.BoundaryMatches ρ v w then h.value I ρ else 0) =
        d.assignmentSum (fun ρ => if g.BoundaryMatches (ρ ∘ i.vertices) v w then
          g.value I (ρ ∘ i.vertices) else 0) := by
      apply d.assignmentSum_congr
      intro ρ _
      by_cases hh : h.BoundaryMatches ρ v w
      · have hg := (i.boundaryMatches_iff ρ v w).mp hh
        simp only [ite_eq_left hh, ite_eq_left hg]
        exact i.value_eq I ρ
      · have hg := mt (i.boundaryMatches_iff ρ v w).mpr hh
        simp only [ite_eq_right hh, ite_eq_right hg]
    _ = _ := d.assignmentSum_comp_equiv i.vertices (fun ρ : V → A =>
      if g.BoundaryMatches ρ v w then g.value I ρ else 0)

/-- Mapping generator labels changes only the interpretation used at each edge. -/
@[simp] theorem value_mapLabels [Fintype E] [CommMonoid R]
    (I : H → List A → List A → R) (f : G → H)
    (g : Hypergraph G V E n m) (ρ : V → A) :
    (g.mapLabels f).value I ρ = g.value (fun l => I (f l)) ρ := rfl

/-- Generator-label maps commute with the complete raw tensor interpretation. -/
@[simp] theorem toTensor_mapLabels [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] (d : Domain A)
    (I : H → List A → List A → R) (f : G → H) (g : Hypergraph G V E n m) :
    (g.mapLabels f).toTensor d I = g.toTensor d (fun l => I (f l)) := rfl

/-- Pointwise equal interpretations of generators induce equal graph tensors. -/
theorem toTensor_congr_interpretation [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] (d : Domain A)
    {I J : G → List A → List A → R} (h : ∀ l xs ys, I l xs ys = J l xs ys)
    (g : Hypergraph G V E n m) : g.toTensor d I = g.toTensor d J := by
  have hij : I = J := by funext l xs ys; exact h l xs ys
  rw [hij]

/-- A graph tensor is zero at an input assignment outside the selected domain. -/
theorem toTensor_eq_zero_of_not_supported_input [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq A] [CommSemiring R] (d : Domain A)
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (v : Boundary A n) (w : Boundary A m) (hv : ¬(d.power n).Supported v) :
    g.toTensor d I v w = 0 := by
  unfold toTensor
  calc
    d.assignmentSum (fun ρ => if g.BoundaryMatches ρ v w then g.value I ρ else 0) =
        d.assignmentSum (fun _ : V → A => (0 : R)) := by
      apply d.assignmentSum_congr
      intro ρ hρ
      have hb : ¬g.BoundaryMatches ρ v w := by
        intro h
        apply hv
        apply (d.supported_power n v).mpr
        intro i
        rw [← congrFun h.1 i]
        exact hρ (g.inputs i)
      exact ite_eq_right hb
    _ = 0 := by simp [Domain.assignmentSum]

/-- A graph tensor is zero at an output assignment outside the selected domain. -/
theorem toTensor_eq_zero_of_not_supported_output [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq A] [CommSemiring R] (d : Domain A)
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (v : Boundary A n) (w : Boundary A m) (hw : ¬(d.power m).Supported w) :
    g.toTensor d I v w = 0 := by
  unfold toTensor
  calc
    d.assignmentSum (fun ρ => if g.BoundaryMatches ρ v w then g.value I ρ else 0) =
        d.assignmentSum (fun _ : V → A => (0 : R)) := by
      apply d.assignmentSum_congr
      intro ρ hρ
      have hb : ¬g.BoundaryMatches ρ v w := by
        intro h
        apply hw
        apply (d.supported_power m w).mpr
        intro i
        rw [← congrFun h.2 i]
        exact hρ (g.outputs i)
      exact ite_eq_right hb
    _ = 0 := by simp [Domain.assignmentSum]

end TensorLean.Hypergraph
