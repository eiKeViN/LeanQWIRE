/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Laws
public import TensorLean.Tensor.Matrix
public import Mathlib.Data.Fintype.BigOperators

/-!
# Parallel and sequential tensor composition

Supported assignments to two consecutive boundary blocks split into independently selected
assignments. This gives the interchange law directly by finite summation, without reducing
graph-isomorphism certificates for every concrete diagram using the law.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Tensor

variable {A R : Type*} {n m k p q r : ℕ}

/-- Selected assignments to consecutive blocks are pairs of selected assignments. -/
def supportedBoundaryAddEquiv (d : Domain A) (n m : ℕ) :
    SupportedBoundary d (n + m) ≃ SupportedBoundary d n × SupportedBoundary d m where
  toFun v :=
    (⟨left v.val, (d.supported_power _ _).mpr
      (fun i => (d.supported_power _ _).mp v.property (Fin.castAdd m i))⟩,
     ⟨right v.val, (d.supported_power _ _).mpr
      (fun i => (d.supported_power _ _).mp v.property (Fin.natAdd n i))⟩)
  invFun v := ⟨append v.1.val v.2.val, supported_append d v.1.property v.2.property⟩
  left_inv v := Subtype.ext (append_left_right v.val)
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext
    · exact left_append _ _
    · exact right_append _ _

/-- A well-formed boundary sum splits over consecutive blocks, including empty blocks. -/
theorem power_sum_append [DecidableEq A] [AddCommMonoid R] (d : Domain A)
    (hd : d.WellFormed) (n m : ℕ) (f : Boundary A (n + m) → R) :
    (d.power (n + m)).sum f =
      (d.power n).sum (fun v => (d.power m).sum (fun w => f (append v w))) := by
  rw [Domain.sum_eq_sum_subtype _ (d.wellFormed_power hd (n + m))]
  simp_rw [Domain.sum_eq_sum_subtype _ (d.wellFormed_power hd n),
    Domain.sum_eq_sum_subtype _ (d.wellFormed_power hd m)]
  calc
    _ = ∑ v : SupportedBoundary d n × SupportedBoundary d m,
        f (append v.1.val v.2.val) := by
      apply Fintype.sum_equiv (supportedBoundaryAddEquiv d n m)
      intro v
      exact congrArg f (append_left_right v.val).symm
    _ = _ := Fintype.sum_prod_type _

/-- Interchange of parallel and sequential composition on a selected finite domain.
The external boundary assignments need not lie in the selected support. -/
theorem compose_stack [DecidableEq A] [CommSemiring R] (d : Domain A)
    (hd : d.WellFormed) (f : Tensor A R n m) (g : Tensor A R p q)
    (f' : Tensor A R m k) (g' : Tensor A R q r) :
    compose d (stack f g) (stack f' g') =
      stack (compose d f f') (compose d g g') := by
  funext v w
  simp only [compose, stack]
  rw [power_sum_append d hd m q]
  simp only [left_append, right_append]
  rw [← Domain.sum_mul]
  apply Domain.sum_congr
  intro u _
  rw [← Domain.mul_sum]
  apply Domain.sum_congr
  intro t _
  ac_rfl

end TensorLean.Tensor
