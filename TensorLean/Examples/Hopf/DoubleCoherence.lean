/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Hopf.Syntax
public import TensorLean.Tensor.Permutation
import Mathlib.Tactic.FinCases

/-!
# Native tensor coherence for the doubled bialgebra diagram

Interchange first puts the four comultiplications and four multiplications into separate
layers. Boundary reindexing moves the source's outer crossings through these layers; the
remaining equality is an eight-wire permutation calculation. No graph with eight opaque
boxes is reduced by the kernel.
-/

@[expose] public section

namespace TensorLean.Examples.Hopf

open TensorLean

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

private def middlePorts (n : ℕ) :
    Fin ((n + (n + n)) + n) ≃ Fin ((n + (n + n)) + n) :=
  Tensor.blockSumEquiv
    (Tensor.blockSumEquiv (Equiv.refl (Fin n))
      (finAddFlip : Fin (n + n) ≃ Fin (n + n)))
    (Equiv.refl (Fin n))

private def withinPorts : Fin 8 ≃ Fin 8 :=
  Tensor.blockSumEquiv (middlePorts 1) (middlePorts 1)

private def four {A R : Type*} [Mul R] {n m : ℕ} (f : Tensor A R n m) :
    Tensor A R ((n + n) + (n + n)) ((m + m) + (m + m)) :=
  Tensor.stack (Tensor.stack f f) (Tensor.stack f f)

private theorem four_comul_entry {A R : Type*} [Mul R] (f : Tensor A R 1 2)
    (v : Boundary A 4) (w : Boundary A 8) :
    four f v w =
      (f ![v 0] ![w 0, w 1] * f ![v 1] ![w 2, w 3]) *
        (f ![v 2] ![w 4, w 5] * f ![v 3] ![w 6, w 7]) := by
  simp only [four, Tensor.stack]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply congrArg₂ f <;> funext i <;> fin_cases i <;> rfl

private theorem four_mul_entry {A R : Type*} [Mul R] (f : Tensor A R 2 1)
    (v : Boundary A 8) (w : Boundary A 4) :
    four f v w =
      (f ![v 0, v 1] ![w 0] * f ![v 2, v 3] ![w 1]) *
        (f ![v 4, v 5] ![w 2] * f ![v 6, v 7] ![w 3]) := by
  simp only [four, Tensor.stack]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply congrArg₂ f <;> funext i <;> fin_cases i <;> rfl

variable {A R : Type*} [DecidableEq A] [CommSemiring R]
  (d : Domain A) (hd : d.WellFormed)

private theorem middle_eval (I : Label → List A → List A → R) (n : ℕ) :
    AProp.eval d I ((wire n ⊗ₐ crossing n n) ⊗ₐ wire n) =
      Tensor.permutation (middlePorts n) := by
  change Tensor.stack (Tensor.stack (Tensor.identity n) (Tensor.swap n n))
    (Tensor.identity n) = _
  simp only [Tensor.swap_eq_permutation, ← Tensor.permutation_refl,
    Tensor.stack_permutation, middlePorts]

include hd

private theorem four_comul_naturality (f : Tensor A R 1 2) :
    Tensor.EqOn d
      (Tensor.compose d (Tensor.permutation (middlePorts 1)) (four f))
      (Tensor.compose d (four f) (Tensor.permutation (middlePorts 2))) := by
  intro v w hv hw
  calc
    _ = four f (v ∘ (middlePorts 1).symm) w :=
      Tensor.permutation_compose d hd _ _ v w hv hw
    _ = four f v (w ∘ middlePorts 2) := by
      rw [four_comul_entry, four_comul_entry]
      change
        (f ![v 0] ![w 0, w 1] * f ![v 2] ![w 2, w 3]) *
          (f ![v 1] ![w 4, w 5] * f ![v 3] ![w 6, w 7]) =
        (f ![v 0] ![w 0, w 1] * f ![v 1] ![w 4, w 5]) *
          (f ![v 2] ![w 2, w 3] * f ![v 3] ![w 6, w 7])
      ac_rfl
    _ = _ := (Tensor.compose_permutation d hd _ _ v w hv hw).symm

private theorem four_mul_naturality (f : Tensor A R 2 1) :
    Tensor.EqOn d
      (Tensor.compose d (four f) (Tensor.permutation (middlePorts 1)))
      (Tensor.compose d (Tensor.permutation (middlePorts 2)) (four f)) := by
  intro v w hv hw
  calc
    _ = four f v (w ∘ middlePorts 1) :=
      Tensor.compose_permutation d hd _ _ v w hv hw
    _ = four f (v ∘ (middlePorts 2).symm) w := by
      rw [four_mul_entry, four_mul_entry]
      change
        (f ![v 0, v 1] ![w 0] * f ![v 2, v 3] ![w 2]) *
          (f ![v 4, v 5] ![w 1] * f ![v 6, v 7] ![w 3]) =
        (f ![v 0, v 1] ![w 0] * f ![v 4, v 5] ![w 1]) *
          (f ![v 2, v 3] ![w 2] * f ![v 6, v 7] ![w 3])
      ac_rfl
    _ = _ := (Tensor.permutation_compose d hd _ _ v w hv hw).symm

private theorem permutation_three (a b c : Fin 8 ≃ Fin 8) :
    Tensor.EqOn d
      (Tensor.compose d (Tensor.permutation a)
        (Tensor.compose d (Tensor.permutation b) (Tensor.permutation c)))
      (Tensor.permutation ((a.trans b).trans c) : Tensor A R 8 8) := by
  rw [← Tensor.compose_assoc]
  exact (Tensor.compose_congr (Tensor.permutation_comp d hd a b)
    (Tensor.EqOn.refl d (Tensor.permutation c))).trans
      (Tensor.permutation_comp d hd (a.trans b) c)

private theorem middle_braid :
    Tensor.EqOn d
      (Tensor.compose d (Tensor.permutation (middlePorts 2))
        (Tensor.compose d (Tensor.permutation withinPorts)
          (Tensor.permutation (middlePorts 2))))
      (Tensor.compose d (Tensor.permutation withinPorts)
        (Tensor.compose d (Tensor.permutation (middlePorts 2))
          (Tensor.permutation withinPorts)) : Tensor A R 8 8) := by
  have same : (((middlePorts 2).trans withinPorts).trans (middlePorts 2)) =
      ((withinPorts.trans (middlePorts 2)).trans withinPorts) := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  apply (permutation_three d hd (middlePorts 2) withinPorts (middlePorts 2)).trans
  rw [same]
  exact (permutation_three d hd withinPorts (middlePorts 2) withinPorts).symm

/-- The doubled source bialgebra coherence is valid for arbitrary generator tensors.
The proof separates the tensor layers and checks only the remaining finite wire map. -/
theorem bialg2_coherence (I : Label → List A → List A → R) : AProp.SemanticEq d I
    (middle ≫ₐ ((((comul ⊗ₐ comul) ≫ₐ middle ≫ₐ (mul ⊗ₐ mul)) ⊗ₐ
      ((comul ⊗ₐ comul) ≫ₐ middle ≫ₐ (mul ⊗ₐ mul))) ≫ₐ middle))
    ((comul2 ⊗ₐ comul2) ≫ₐ ((wire 2 ⊗ₐ crossing 2 2) ⊗ₐ wire 2) ≫ₐ
      (mul2 ⊗ₐ mul2)) := by
  let n : Tensor A R 1 2 := AProp.eval d I comul
  let m : Tensor A R 2 1 := AProp.eval d I mul
  let p : Tensor A R 4 4 := AProp.eval d I middle
  let t : Tensor A R 8 8 := AProp.eval d I ((wire 2 ⊗ₐ crossing 2 2) ⊗ₐ wire 2)
  change Tensor.EqOn d
    (Tensor.compose d p (Tensor.compose d
      (Tensor.stack
        (Tensor.compose d (Tensor.compose d (Tensor.stack n n) p) (Tensor.stack m m))
        (Tensor.compose d (Tensor.compose d (Tensor.stack n n) p) (Tensor.stack m m))) p))
    (Tensor.compose d (Tensor.compose d
      (Tensor.stack (Tensor.compose d (Tensor.stack n n) p)
        (Tensor.compose d (Tensor.stack n n) p)) t)
      (Tensor.stack (Tensor.compose d p (Tensor.stack m m))
        (Tensor.compose d p (Tensor.stack m m))))
  have hp : p = Tensor.permutation (middlePorts 1) := middle_eval d I 1
  have ht : t = Tensor.permutation (middlePorts 2) := middle_eval d I 2
  rw [hp, ht]
  simp only [← Tensor.compose_stack d hd, Tensor.stack_permutation, Tensor.compose_assoc]
  change Tensor.EqOn d
    (Tensor.compose d (Tensor.permutation (middlePorts 1))
      (Tensor.compose d (four n) (Tensor.compose d (Tensor.permutation withinPorts)
        (Tensor.compose d (four m) (Tensor.permutation (middlePorts 1))))))
    (Tensor.compose d (four n) (Tensor.compose d (Tensor.permutation withinPorts)
      (Tensor.compose d (Tensor.permutation (middlePorts 2))
        (Tensor.compose d (Tensor.permutation withinPorts) (four m)))))
  have first := Tensor.compose_congr (four_comul_naturality d hd n)
    (Tensor.EqOn.refl d (Tensor.compose d (Tensor.permutation withinPorts)
      (Tensor.compose d (four m) (Tensor.permutation (middlePorts 1)))))
  have last := Tensor.compose_congr (Tensor.EqOn.refl d (four n))
    (Tensor.compose_congr (Tensor.EqOn.refl d (Tensor.permutation (middlePorts 2)))
      (Tensor.compose_congr (Tensor.EqOn.refl d (Tensor.permutation withinPorts))
        (four_mul_naturality d hd m)))
  have wires := Tensor.compose_congr (Tensor.EqOn.refl d (four n))
    (Tensor.compose_congr (middle_braid d hd) (Tensor.EqOn.refl d (four m)))
  apply (show Tensor.EqOn d _ _ by simpa only [Tensor.compose_assoc] using first).trans
  apply last.trans
  simpa only [Tensor.compose_assoc] using wires

end TensorLean.Examples.Hopf
