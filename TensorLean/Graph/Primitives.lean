/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Operations
public import TensorLean.Graph.Semantics

/-!
# Primitive graph interpretations

For graphs whose boundary covers every vertex, boundary values determine the internal
assignment uniquely. Duplicate-free selected domains then count that assignment once.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Hypergraph

variable {G A R V E : Type*} {n m : ℕ}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq A] [CommSemiring R]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq A] in
/-- A joint boundary cover makes matching vertex assignments unique. -/
theorem boundaryMatches_unique (g : Hypergraph G V E n m)
    (cover : Function.Surjective (Sum.elim g.inputs g.outputs))
    {ρ σ : V → A} {v : Boundary A n} {w : Boundary A m}
    (hρ : g.BoundaryMatches ρ v w) (hσ : g.BoundaryMatches σ v w) : ρ = σ := by
  funext x
  obtain ⟨i, rfl⟩ := cover x
  cases i with
  | inl i => exact (congrFun hρ.1 i).trans (congrFun hσ.1 i).symm
  | inr i => exact (congrFun hρ.2 i).trans (congrFun hσ.2 i).symm

/-- A supported matching assignment is counted once when every vertex meets the boundary. -/
theorem toTensor_of_boundary_cover (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (cover : Function.Surjective (Sum.elim g.inputs g.outputs))
    (ρ : V → A) (hρ : ∀ x, d.Supported (ρ x))
    {v : Boundary A n} {w : Boundary A m} (hm : g.BoundaryMatches ρ v w) :
    g.toTensor d I v w = g.value I ρ := by
  classical
  rw [toTensor_eq_sum d hd]
  let a : V → {x // d.Supported x} := fun x => ⟨ρ x, hρ x⟩
  rw [Fintype.sum_eq_single a]
  · exact ite_eq_left hm
  · intro b hb
    apply ite_eq_right
    intro hm'
    apply hb
    funext x
    apply Subtype.ext
    exact congrFun (g.boundaryMatches_unique cover hm' hm) x

/-- Impossible boundary constraints have zero interpretation, even on raw domains. -/
theorem toTensor_zero_of_no_match (d : Domain A)
    (I : G → List A → List A → R) (g : Hypergraph G V E n m)
    (v : Boundary A n) (w : Boundary A m)
    (h : ∀ ρ : V → A, ¬g.BoundaryMatches ρ v w) : g.toTensor d I v w = 0 := by
  simp [toTensor, Domain.assignmentSum, h]

/-- Identity graphs agree with the tensor identity on supported boundaries. -/
theorem toTensor_identity (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (n : ℕ) :
    Tensor.EqOn d ((identity (G := G) n).toTensor d I) (Tensor.identity n) := by
  intro v w hv _
  by_cases h : v = w
  · subst w
    rw [toTensor_of_boundary_cover d hd I (identity n)
      (fun x => ⟨Sum.inl x, rfl⟩) v ((d.supported_power n v).mp hv) (v := v) (w := v) ⟨rfl, rfl⟩]
    simp [value, Tensor.identity]
  · rw [toTensor_zero_of_no_match d I (identity n) v w]
    · simp [Tensor.identity, h]
    · intro ρ hm
      exact h (hm.1.symm.trans hm.2)

/-- Generator graphs evaluate to the supplied interpretation at the ordered boundaries. -/
theorem toTensor_generator (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (label : G) (n m : ℕ) :
    Tensor.EqOn d ((generator label n m).toTensor d I)
      (fun v w => I label (List.ofFn v) (List.ofFn w)) := by
  intro v w hv hw
  let ρ : Fin n ⊕ Fin m → A := Sum.elim v w
  have hρ : ∀ x, d.Supported (ρ x) := by
    intro x
    cases x with
    | inl i => exact (d.supported_power n v).mp hv i
    | inr i => exact (d.supported_power m w).mp hw i
  rw [toTensor_of_boundary_cover d hd I (generator label n m)
    (fun x => ⟨x, by cases x <;> rfl⟩) ρ hρ (v := v) (w := w) ⟨rfl, rfl⟩]
  simp [value, edgeValue, generator, List.map_ofFn, ρ, Function.comp_def]

/-- Permutation graphs preserve the specified direction of ordered port renaming. -/
theorem toTensor_permutation (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) {n m : ℕ} (e : Fin n ≃ Fin m) :
    Tensor.EqOn d ((permutation (G := G) e).toTensor d I) (Tensor.permutation e) := by
  intro v w hv _
  by_cases h : v = w ∘ e
  · have ho : v ∘ e.symm = w := by funext i; simpa using congrFun h (e.symm i)
    rw [toTensor_of_boundary_cover d hd I (permutation e)
      (fun x => ⟨Sum.inl x, rfl⟩) v ((d.supported_power n v).mp hv) (v := v) (w := w) ⟨rfl, ho⟩]
    simp [value, Tensor.permutation, h]
  · rw [toTensor_zero_of_no_match d I (permutation e) v w]
    · simp [Tensor.permutation, h]
    · intro ρ hm
      apply h
      funext i
      calc
        v i = ρ i := (congrFun hm.1 i).symm
        _ = w (e i) := by simpa [permutation, Function.comp_def] using congrFun hm.2 (e i)

private theorem comp_append {B C : Type*} {n m : ℕ}
    (f : B → C) (v : Fin n → B) (w : Fin m → B) :
    f ∘ Tensor.append v w = Tensor.append (f ∘ v) (f ∘ w) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Tensor.append]

/-- Cups repeat each vertex in the two ordered output blocks. -/
theorem toTensor_cup (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (n : ℕ) :
    Tensor.EqOn d ((cup (G := G) n).toTensor d I) (Tensor.cup n) := by
  intro v w _ hw
  by_cases h : Tensor.left w = Tensor.right w
  · have ho : Tensor.append (Tensor.left w) (Tensor.left w) = w := by
      conv_lhs => arg 2; rw [h]
      exact Tensor.append_left_right w
    have hρ : ∀ i, d.Supported (Tensor.left w i) := fun i =>
      (d.supported_power _ w).mp hw (Fin.castAdd n i)
    have hm : (cup (G := G) n).BoundaryMatches (Tensor.left w) v w := by
      constructor
      · funext i; exact Fin.elim0 i
      · change Tensor.left w ∘ Tensor.append id id = w
        simpa only [comp_append, Function.comp_id] using ho
    rw [toTensor_of_boundary_cover d hd I (cup n)
      (fun x => ⟨Sum.inr (Fin.castAdd n x), by simp [cup, Tensor.append]⟩)
      (Tensor.left w) hρ (v := v) (w := w) hm]
    simp [value, Tensor.cup, Tensor.identity, h]
  · rw [toTensor_zero_of_no_match d I (cup n) v w]
    · simp [Tensor.cup, Tensor.identity, h]
    · intro ρ hm
      apply h
      have ho : Tensor.append ρ ρ = w := by
        have hh : ρ ∘ Tensor.append id id = w := hm.2
        simpa only [comp_append, Function.comp_id] using hh
      rw [← ho, Tensor.left_append, Tensor.right_append]

/-- Caps impose the same equality on the two ordered input blocks. -/
theorem toTensor_cap (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (n : ℕ) :
    Tensor.EqOn d ((cap (G := G) n).toTensor d I) (Tensor.cap n) := by
  intro v w hv _
  by_cases h : Tensor.left v = Tensor.right v
  · have hi : Tensor.append (Tensor.left v) (Tensor.left v) = v := by
      conv_lhs => arg 2; rw [h]
      exact Tensor.append_left_right v
    have hρ : ∀ i, d.Supported (Tensor.left v i) := fun i =>
      (d.supported_power _ v).mp hv (Fin.castAdd n i)
    have hm : (cap (G := G) n).BoundaryMatches (Tensor.left v) v w := by
      constructor
      · change Tensor.left v ∘ Tensor.append id id = v
        simpa only [comp_append, Function.comp_id] using hi
      · funext i; exact Fin.elim0 i
    rw [toTensor_of_boundary_cover d hd I (cap n)
      (fun x => ⟨Sum.inl (Fin.castAdd n x), by simp [cap, Tensor.append]⟩)
      (Tensor.left v) hρ (v := v) (w := w) hm]
    simp [value, Tensor.cap, Tensor.identity, h]
  · rw [toTensor_zero_of_no_match d I (cap n) v w]
    · simp [Tensor.cap, Tensor.identity, h]
    · intro ρ hm
      apply h
      have hi : Tensor.append ρ ρ = v := by
        have hh : ρ ∘ Tensor.append id id = v := hm.1
        simpa only [comp_append, Function.comp_id] using hh
      rw [← hi, Tensor.left_append, Tensor.right_append]

/-- The empty graph has scalar value one, including on raw or empty domains. -/
theorem toTensor_empty (d : Domain A) (I : G → List A → List A → R) :
    (empty (G := G)).toTensor d I = fun _ _ => 1 := by
  funext v w
  have hb (ρ : Empty → A) : (empty (G := G)).BoundaryMatches ρ v w :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  simp [toTensor, Domain.assignmentSum, Domain.assignmentWeight, hb, value]

/-- Swap graphs exchange the two ordered boundary blocks. -/
theorem toTensor_swap (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (n m : ℕ) :
    Tensor.EqOn d ((swap (G := G) n m).toTensor d I) (Tensor.swap n m) := by
  intro v w hv _
  by_cases h : v = Tensor.append (Tensor.right w) (Tensor.left w)
  · have ho : v ∘ (swap (G := G) n m).outputs = w := by
      rw [h]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [swap, Tensor.append, Tensor.left, Tensor.right]
    rw [toTensor_of_boundary_cover d hd I (swap n m)
      (fun x => ⟨Sum.inl x, rfl⟩) v ((d.supported_power _ v).mp hv)
      (v := v) (w := w) ⟨rfl, ho⟩]
    simp [value, Tensor.swap, h]
  · rw [toTensor_zero_of_no_match d I (swap n m) v w]
    · simp [Tensor.swap, h]
    · intro ρ hm
      apply h
      have hi : ρ = v := by simpa only [swap, Function.comp_id] using hm.1
      have ho : Tensor.append (Tensor.right (n := n) (m := m) ρ)
          (Tensor.left (n := n) (m := m) ρ) = w := by
        have hh : ρ ∘ Tensor.append (Fin.natAdd n) (Fin.castAdd m) = w := hm.2
        rw [comp_append] at hh
        change Tensor.append (ρ ∘ Fin.natAdd n) (ρ ∘ Fin.castAdd m) = w
        exact hh
      rw [← hi, ← ho, Tensor.left_append, Tensor.right_append, Tensor.append_left_right]

end TensorLean.Hypergraph
