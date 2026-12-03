/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Operations
public import TensorLean.Graph.Semantics

/-!
# Interpretation of graph operations

Parallel composition preserves raw enumeration multiplicities. Vertex identification,
composition and contraction use duplicate-free selected domains: a glued vertex is summed
once, regardless of how many source ports identified it.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Hypergraph


variable {G A R V W E F : Type*} {n m k p q : ℕ}

theorem append_eq_iff (a : Boundary A n) (b : Boundary A m) (v : Boundary A (n + m)) :
    Tensor.append a b = v ↔ a = Tensor.left v ∧ b = Tensor.right v := by
  constructor
  · intro h
    constructor
    · simpa using congrArg Tensor.left h
    · simpa using congrArg Tensor.right h
  · rintro ⟨rfl, rfl⟩
    exact Tensor.append_left_right v

theorem comp_append (f : V → A) (a : Fin n → V) (b : Fin m → V) :
    f ∘ Tensor.append a b = Tensor.append (f ∘ a) (f ∘ b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Tensor.append, Function.comp_def]

@[simp] theorem value_stack [Fintype E] [Fintype F] [CommMonoid R]
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (h : Hypergraph G W F p q) (ρ : V ⊕ W → A) :
    (stack g h).value I ρ = g.value I (ρ ∘ Sum.inl) * h.value I (ρ ∘ Sum.inr) := by
  simp [value, stack, Fintype.prod_sum_type]

@[simp] theorem boundaryMatches_stack (g : Hypergraph G V E n m)
    (h : Hypergraph G W F p q) (ρ : V ⊕ W → A)
    (v : Boundary A (n + p)) (w : Boundary A (m + q)) :
    (stack g h).BoundaryMatches ρ v w ↔
      g.BoundaryMatches (ρ ∘ Sum.inl) (Tensor.left v) (Tensor.left w) ∧
      h.BoundaryMatches (ρ ∘ Sum.inr) (Tensor.right v) (Tensor.right w) := by
  simp only [BoundaryMatches, stack, comp_append, append_eq_iff]
  tauto

/-- Disjoint graph union interprets as tensor stacking, including raw multiplicities. -/
theorem toTensor_stack [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype E] [Fintype F] [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F p q) :
    (stack g h).toTensor d I = Tensor.stack (g.toTensor d I) (h.toTensor d I) := by
  funext v w
  unfold toTensor Tensor.stack
  calc
    d.assignmentSum (fun ρ => if (stack g h).BoundaryMatches ρ v w then
        (stack g h).value I ρ else 0) =
        d.assignmentSum (fun ρ : V ⊕ W → A =>
          (if g.BoundaryMatches (ρ ∘ Sum.inl) (Tensor.left v) (Tensor.left w)
            then g.value I (ρ ∘ Sum.inl) else 0) *
          (if h.BoundaryMatches (ρ ∘ Sum.inr) (Tensor.right v) (Tensor.right w)
            then h.value I (ρ ∘ Sum.inr) else 0)) := by
      apply d.assignmentSum_congr
      intro ρ _
      simp only [boundaryMatches_stack, value_stack]
      split_ifs <;> simp_all
    _ = _ := d.assignmentSum_mul
      (fun ρ : V → A => if g.BoundaryMatches ρ (Tensor.left v) (Tensor.left w)
        then g.value I ρ else 0)
      (fun ρ : W → A => if h.BoundaryMatches ρ (Tensor.right v) (Tensor.right w)
        then h.value I ρ else 0)

/-- Moving the prospective shared boundary into final blocks factors the two state sums. -/
theorem toTensor_composeOpen [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype E] [Fintype F] [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F m k)
    (v : Boundary A (n + m)) (w : Boundary A (k + m)) :
    (composeOpen g h).toTensor d I v w =
      g.toTensor d I (Tensor.left v) (Tensor.right v) *
        h.toTensor d I (Tensor.right w) (Tensor.left w) := by
  unfold toTensor
  calc
    d.assignmentSum (fun ρ => if (composeOpen g h).BoundaryMatches ρ v w then
        (composeOpen g h).value I ρ else 0) =
        d.assignmentSum (fun ρ : V ⊕ W → A =>
          (if g.BoundaryMatches (ρ ∘ Sum.inl) (Tensor.left v) (Tensor.right v)
            then g.value I (ρ ∘ Sum.inl) else 0) *
          (if h.BoundaryMatches (ρ ∘ Sum.inr) (Tensor.right w) (Tensor.left w)
            then h.value I (ρ ∘ Sum.inr) else 0)) := by
      apply d.assignmentSum_congr
      intro ρ _
      have hb : (composeOpen g h).BoundaryMatches ρ v w ↔
          g.BoundaryMatches (ρ ∘ Sum.inl) (Tensor.left v) (Tensor.right v) ∧
            h.BoundaryMatches (ρ ∘ Sum.inr) (Tensor.right w) (Tensor.left w) := by
        simp only [BoundaryMatches, composeOpen, comp_append, append_eq_iff]
        tauto
      have hv : (composeOpen g h).value I ρ =
          g.value I (ρ ∘ Sum.inl) * h.value I (ρ ∘ Sum.inr) :=
        value_stack I g h ρ
      simp only [hb, hv]
      split_ifs <;> simp_all
    _ = _ := d.assignmentSum_mul
      (fun ρ : V → A => if g.BoundaryMatches ρ (Tensor.left v) (Tensor.right v)
        then g.value I ρ else 0)
      (fun ρ : W → A => if h.BoundaryMatches ρ (Tensor.right w) (Tensor.left w)
        then h.value I ρ else 0)

/-- Quotient interpretation imposes exactly the requested equalities on source assignments.
Every resulting vertex class contributes one selected value. -/
theorem toTensor_identify [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq A] [CommSemiring R] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (pairs : List (V × V))
    (g : Hypergraph G V E n m) (v : Boundary A n) (w : Boundary A m) :
    (identify pairs g).toTensor d I v w =
      ∑ ρ : V → {a // d.Supported a},
        if (∀ pair ∈ pairs, (ρ pair.1).val = (ρ pair.2).val) ∧
            g.BoundaryMatches (fun x => (ρ x).val) v w then
          g.value I (fun x => (ρ x).val) else 0 := by
  rw [toTensor_eq_sum d hd]
  simp only [identify, boundaryMatches_mapVertices, value_mapVertices]
  change (∑ ρ : Setoid.FiniteGenerated.Carrier pairs → {a // d.Supported a},
      (fun σ : V → {a // d.Supported a} =>
        if g.BoundaryMatches (fun x => (σ x).val) v w then
          g.value I (fun x => (σ x).val) else 0) (ρ ∘ Setoid.FiniteGenerated.map pairs)) = _
  rw [Setoid.FiniteGenerated.sum_quotient pairs (fun σ : V → {a // d.Supported a} =>
    if g.BoundaryMatches (fun x => (σ x).val) v w then
      g.value I (fun x => (σ x).val) else 0)]
  apply Finset.sum_congr rfl
  intro ρ _
  have hp : (∀ pair ∈ pairs, ρ pair.1 = ρ pair.2) ↔
      (∀ pair ∈ pairs, (ρ pair.1).val = (ρ pair.2).val) := by
    simp only [Subtype.ext_iff]
  by_cases hp0 : ∀ pair ∈ pairs, ρ pair.1 = ρ pair.2
  · have hp1 := hp.mp hp0
    by_cases hb : g.BoundaryMatches (fun x => (ρ x).val) v w
    · simp only [ite_eq_left hp0, ite_eq_left hb, ite_eq_left (And.intro hp1 hb)]
    · have hn : ¬ ((∀ pair ∈ pairs, (ρ pair.1).val = (ρ pair.2).val) ∧
          g.BoundaryMatches (fun x => (ρ x).val) v w) := fun h => hb h.2
      simp only [ite_eq_left hp0, ite_eq_right hb, ite_eq_right hn]
  · have hp1 := mt hp.mpr hp0
    have hn : ¬ ((∀ pair ∈ pairs, (ρ pair.1).val = (ρ pair.2).val) ∧
        g.BoundaryMatches (fun x => (ρ x).val) v w) := fun h => hp1 h.1
    simp only [ite_eq_right hp0, ite_eq_right hn]

end TensorLean.Hypergraph
