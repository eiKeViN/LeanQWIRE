/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Sum
public import Mathlib.Algebra.BigOperators.Fin

/-! # Counting raw selected values by their multiplicities -/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Domain

/-- A raw selected sum counts each supported value by its list multiplicity. -/
theorem sum_eq_sum_count {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (f : A → R) :
    d.sum f = ∑ a : {x // d.Supported x}, (d.elements.count a.val : R) * f a.val := by
  rw [← Finset.sum_subtype d.support (fun a => d.mem_support a)
    (fun a => (d.elements.count a : R) * f a)]
  simpa [Domain.sum, Domain.support, nsmul_eq_mul] using
    Finset.sum_list_map_count d.elements f

/-- A new coordinate in a weighted assignment sum is an ordinary raw selected sum. -/
theorem assignmentSum_fin_succ {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (n : ℕ) (f : (Fin (n + 1) → A) → R) :
    d.assignmentSum f = d.sum (fun a => d.assignmentSum (fun ρ => f (Fin.cons a ρ))) := by
  rw [sum_eq_sum_count]
  simp only [assignmentSum, Finset.mul_sum]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => {a // d.Supported a})).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro ρ _
  have hc : (fun i => ((Fin.cons a ρ : Fin (n + 1) → {x // d.Supported x}) i).val) =
      Fin.cons a.val (fun i => (ρ i).val) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp [Fin.consEquiv_apply, assignmentWeight, Fin.prod_univ_succ, mul_assoc, hc]

/-- Enumerating raw finite powers is exactly the weighted sum over supported assignments.
No duplicate-free or full-support assumption is needed. -/
theorem power_sum_eq_assignmentSum_raw {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (n : ℕ) (f : (Fin n → A) → R) :
    (d.power n).sum f = d.assignmentSum f := by
  induction n with
  | zero =>
      simp only [power, sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, assignmentSum, assignmentWeight, Fin.prod_univ_zero, one_mul,
        Fintype.sum_unique]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      have hs : (d.power (n + 1)).sum f =
          d.sum (fun a => (d.power n).sum (fun ρ => f (Fin.cons a ρ))) := by
        simp [power, sum, List.flatMap_def, List.sum_flatten, List.map_map,
          Function.comp_def]
      rw [hs, assignmentSum_fin_succ]
      apply d.sum_congr
      intro a _
      exact ih _

end TensorLean.Domain
