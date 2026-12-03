/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Domain
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Selected assignments to finite vertex carriers

Assignments use the finite supported subtype. The weight records the multiplicity of each
chosen value in the original domain, so raw duplicate-containing domains remain meaningful.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Domain

variable {A V W R : Type*} [DecidableEq A] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W] [CommSemiring R]

/-- Multiplicity of a finite vertex assignment in a raw selected enumeration. -/
def assignmentWeight (d : Domain A) (ρ : V → A) : R :=
  ∏ v, (d.elements.count (ρ v) : R)

/-- Sum all selected assignments to a finite vertex carrier, retaining raw multiplicity. -/
def assignmentSum (d : Domain A) (f : (V → A) → R) : R :=
  ∑ ρ : V → {a // d.Supported a},
    d.assignmentWeight (fun v => (ρ v).val) * f (fun v => (ρ v).val)

omit [DecidableEq V] in
/-- On a duplicate-free domain every selected assignment occurs once. -/
theorem assignmentWeight_eq_one (d : Domain A) (hd : d.WellFormed)
    (ρ : V → A) (hρ : ∀ v, d.Supported (ρ v)) :
    d.assignmentWeight ρ = (1 : R) := by
  apply Finset.prod_eq_one
  intro v _
  simp [List.count_eq_one_of_mem hd (hρ v)]

/-- Duplicate-free assignment sums are ordinary finite sums over selected values. -/
theorem assignmentSum_eq_sum (d : Domain A) (hd : d.WellFormed)
    (f : (V → A) → R) :
    d.assignmentSum f = ∑ ρ : V → {a // d.Supported a}, f (fun v => (ρ v).val) := by
  apply Finset.sum_congr rfl
  intro ρ _
  rw [assignmentWeight_eq_one d hd _ (fun v => (ρ v).property), one_mul]

/-- Assignment sums only depend on values at supported assignments. -/
theorem assignmentSum_congr (d : Domain A) {f g : (V → A) → R}
    (h : ∀ ρ, (∀ v, d.Supported (ρ v)) → f ρ = g ρ) :
    d.assignmentSum f = d.assignmentSum g := by
  apply Finset.sum_congr rfl
  intro ρ _
  rw [h _ (fun v => (ρ v).property)]

omit [DecidableEq V] [DecidableEq W] in
/-- Renaming a vertex carrier permutes the factors in an assignment's weight. -/
theorem assignmentWeight_comp_equiv (d : Domain A) (e : V ≃ W) (ρ : W → A) :
    d.assignmentWeight (ρ ∘ e) = (d.assignmentWeight ρ : R) := by
  exact e.prod_comp (fun w => (d.elements.count (ρ w) : R))

/-- Bijections of vertices preserve raw assignment sums, including empty supports. -/
theorem assignmentSum_comp_equiv (d : Domain A) (e : V ≃ W)
    (f : (V → A) → R) :
    d.assignmentSum (fun ρ : W → A => f (ρ ∘ e)) = d.assignmentSum f := by
  let a : (W → {x // d.Supported x}) ≃ (V → {x // d.Supported x}) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  apply Fintype.sum_equiv a
  intro ρ
  change d.assignmentWeight (fun w => (ρ w).val) * f (fun v => (ρ (e v)).val) =
    d.assignmentWeight (fun v => (ρ (e v)).val) * f (fun v => (ρ (e v)).val)
  rw [show d.assignmentWeight (fun v => (ρ (e v)).val) =
    (d.assignmentWeight (fun w => (ρ w).val) : R) from
      assignmentWeight_comp_equiv d e (fun w => (ρ w).val)]

omit [DecidableEq V] [DecidableEq W] in
/-- Raw multiplicity factors over disjoint vertex carriers. -/
theorem assignmentWeight_sumElim (d : Domain A) (ρ : V → A) (σ : W → A) :
    d.assignmentWeight (Sum.elim ρ σ) =
      (d.assignmentWeight ρ : R) * d.assignmentWeight σ := by
  simp [assignmentWeight]

/-- Assignments to a disjoint union split into independent selected assignments. -/
theorem assignmentSum_sumElim (d : Domain A) (f : (V ⊕ W → A) → R) :
    d.assignmentSum f = d.assignmentSum (fun ρ : V → A =>
      d.assignmentSum (fun σ : W → A => f (Sum.elim ρ σ))) := by
  let e := Equiv.sumArrowEquivProdArrow V W {a // d.Supported a}
  calc
    d.assignmentSum f = ∑ p : (V → {a // d.Supported a}) ×
        (W → {a // d.Supported a}),
        d.assignmentWeight (fun v => (p.1 v).val) *
          d.assignmentWeight (fun w => (p.2 w).val) *
          f (Sum.elim (fun v => (p.1 v).val) (fun w => (p.2 w).val)) := by
      apply Fintype.sum_equiv e
      intro ρ
      change d.assignmentWeight (fun x => (ρ x).val) * f (fun x => (ρ x).val) = _
      have hρ : (fun x => (ρ x).val) =
          Sum.elim (fun v => (ρ (.inl v)).val) (fun w => (ρ (.inr w)).val) := by
        funext x
        cases x <;> rfl
      simp only [hρ, assignmentWeight_sumElim]
      rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type, assignmentSum, Finset.mul_sum, mul_assoc]

/-- A factorized disjoint assignment sum is the product of its two sums. -/
theorem assignmentSum_mul (d : Domain A) (f : (V → A) → R) (g : (W → A) → R) :
    d.assignmentSum (fun ρ : V ⊕ W → A => f (ρ ∘ Sum.inl) * g (ρ ∘ Sum.inr)) =
      d.assignmentSum f * d.assignmentSum g := by
  rw [assignmentSum_sumElim]
  simp only [assignmentSum, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ac_rfl

/-- Native supported function assignments agree with the selected power enumeration. -/
theorem power_sum_eq_assignmentSum (d : Domain A) (hd : d.WellFormed) (v : ℕ)
    (f : (Fin v → A) → R) : (d.power v).sum f = d.assignmentSum f := by
  rw [sum_eq_sum_subtype _ (d.wellFormed_power hd v), assignmentSum_eq_sum d hd]
  let e : {ρ : Fin v → A // (d.power v).Supported ρ} ≃
      (Fin v → {a // d.Supported a}) :=
    { toFun := fun ρ i => ⟨ρ.val i, (d.supported_power v ρ.val).mp ρ.property i⟩
      invFun := fun ρ => ⟨fun i => (ρ i).val,
        (d.supported_power v _).mpr (fun i => (ρ i).property)⟩
      left_inv := fun ρ => rfl
      right_inv := fun ρ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)


end TensorLean.Domain
