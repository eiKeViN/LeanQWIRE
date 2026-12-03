/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Semantics

/-!
# Generator relations and graph equivalence

A supplied generator relation can change labels while preserving incidence and ordered
boundaries. Combining this relation with structural isomorphism models the source's
syntactic graph equivalence without equating it with tensor equality.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G H A R V W E F : Type*} {n m : ℕ}

/-- Pointwise related labels on identical edge identities, ordered incidence and boundaries.
The relation may compare two different label languages. -/
structure Related (r : G → H → Prop) (g : Hypergraph G V E n m)
    (h : Hypergraph H V E n m) : Prop where
  inputs_eq : g.inputs = h.inputs
  outputs_eq : g.outputs = h.outputs
  edge_inputs_eq (e : E) : (g.edge e).inputs = (h.edge e).inputs
  edge_outputs_eq (e : E) : (g.edge e).outputs = (h.edge e).outputs
  label_rel (e : E) : r (g.edge e).label (h.edge e).label

/-- A label relation can be weakened without changing graph data. -/
theorem Related.mono {r s : G → H → Prop}
    {g : Hypergraph G V E n m} {h : Hypergraph H V E n m}
    (hr : Related r g h) (hrs : ∀ a b, r a b → s a b) : Related s g h :=
  { hr with label_rel := fun e => hrs _ _ (hr.label_rel e) }

/-- Reverse the label relation and both equalities of ordered incidence. -/
theorem Related.symm {r : G → H → Prop}
    {g : Hypergraph G V E n m} {h : Hypergraph H V E n m}
    (hr : Related r g h) : Related (fun b a => r a b) h g where
  inputs_eq := hr.inputs_eq.symm
  outputs_eq := hr.outputs_eq.symm
  edge_inputs_eq e := (hr.edge_inputs_eq e).symm
  edge_outputs_eq e := (hr.edge_outputs_eq e).symm
  label_rel := hr.label_rel

/-- Reflexive generator relations induce reflexive pointwise graph relations. -/
theorem Related.refl {r : G → G → Prop} (hr : ∀ a, r a a)
    (g : Hypergraph G V E n m) : Related r g g where
  inputs_eq := rfl
  outputs_eq := rfl
  edge_inputs_eq _ := rfl
  edge_outputs_eq _ := rfl
  label_rel e := hr (g.edge e).label

/-- Generator equivalence together with independent bijections of all vertices and edges.
The intermediate graph reuses `Iso` for the structural data. -/
def RelIsomorphic (r : G → H → Prop) (g : Hypergraph G V E n m)
    (h : Hypergraph H W F n m) : Prop :=
  ∃ g' : Hypergraph G W F n m, Isomorphic g g' ∧ Related r g' h

/-- An interpretation-compatible relation of labels preserves each complete graph tensor. -/
theorem Related.toTensor_eq [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] {r : G → H → Prop}
    {g : Hypergraph G V E n m} {h : Hypergraph H V E n m} (hr : Related r g h)
    (d : Domain A) (I : G → List A → List A → R) (J : H → List A → List A → R)
    (hI : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) →
      I a xs ys = J b xs ys) :
    h.toTensor d J = g.toTensor d I := by
  funext v w
  unfold toTensor
  apply d.assignmentSum_congr
  intro ρ hρ
  have hb : h.BoundaryMatches ρ v w ↔ g.BoundaryMatches ρ v w := by
    simp only [BoundaryMatches, ← hr.inputs_eq, ← hr.outputs_eq]
  have hv : h.value J ρ = g.value I ρ := by
    unfold value
    apply Finset.prod_congr rfl
    intro e _
    unfold edgeValue
    rw [← hr.edge_inputs_eq e, ← hr.edge_outputs_eq e]
    apply Eq.symm
    apply hI _ _ (hr.label_rel e)
    · intro x hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact hρ v
    · intro y hy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact hρ v
  simp only [hb, hv]

/-- Structural renaming and interpretation-compatible generator equivalence preserve
semantics pointwise, including raw duplicate-containing and empty domains. -/
theorem RelIsomorphic.toTensor_eq [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq A] [CommSemiring R]
    {r : G → H → Prop} {g : Hypergraph G V E n m} {h : Hypergraph H W F n m}
    (hr : RelIsomorphic r g h) (d : Domain A)
    (I : G → List A → List A → R) (J : H → List A → List A → R)
    (hI : ∀ a b, r a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) →
      I a xs ys = J b xs ys) :
    h.toTensor d J = g.toTensor d I := by
  obtain ⟨g', ⟨i⟩, hrel⟩ := hr
  exact (hrel.toTensor_eq d I J hI).trans (i.toTensor_eq d I)

end TensorLean.Hypergraph
