/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Monoidal
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block-swap naturality on selected boundaries

The swap tensor is a boundary delta. Eliminating that delta proves its interaction with
arbitrary tensor boxes directly, so large diagrams can use the generic law without
reducing a separate graph-isomorphism certificate for each group of boxes.
-/

@[expose] public section

namespace TensorLean.Tensor

variable {A R : Type*} {n m k p q : ℕ}

/-- The block-swap delta is the tensor of the native finite block equivalence. -/
theorem swap_eq_permutation [DecidableEq A] [Zero R] [One R] (n m : ℕ) :
    (swap n m : Tensor A R (n + m) (m + n)) = permutation finAddFlip := by
  funext v w
  have h : w ∘ (finAddFlip : Fin (n + m) ≃ Fin (m + n)) =
      append (right w) (left w) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [append, left, right]
  simp only [swap, permutation, h]

/-- A leading wire equivalence reindexes the input boundary by its inverse. -/
theorem permutation_compose [DecidableEq A] [Semiring R] (d : Domain A)
    (hd : d.WellFormed) (e : Fin n ≃ Fin m) (f : Tensor A R m k) :
    EqOn d (compose d (permutation e) f) (fun v w => f (v ∘ e.symm) w) := by
  intro v w hv _
  have hs : (d.power m).Supported (v ∘ e.symm) :=
    (d.supported_power _ _).mpr (fun i => (d.supported_power _ _).mp hv (e.symm i))
  have reindex_eq (u : Boundary A m) : v = u ∘ e ↔ u = v ∘ e.symm := by
    constructor
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (congrFun h (e.symm i)).symm
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        (congrFun h (e i)).symm
  change (d.power m).sum (fun u => (if v = u ∘ e then 1 else 0) * f u w) = _
  calc
    _ = (d.power m).sum (fun u => if u = v ∘ e.symm then f u w else 0) := by
      apply Domain.sum_congr
      intro u _
      simp only [reindex_eq u, ite_mul, one_mul, zero_mul]
    _ = _ := Domain.sum_ite_eq _ (d.wellFormed_power hd _) _ hs (fun u => f u w)

private theorem supported_swapped (d : Domain A) (v : Boundary A (n + m))
    (hv : (d.power (n + m)).Supported v) :
    (d.power (m + n)).Supported (append (right v) (left v)) :=
  supported_append d
    ((d.supported_power _ _).mpr
      (fun i => (d.supported_power _ _).mp hv (Fin.natAdd n i)))
    ((d.supported_power _ _).mpr
      (fun i => (d.supported_power _ _).mp hv (Fin.castAdd m i)))

/-- A trailing block swap exchanges the two output blocks of an arbitrary tensor. -/
theorem compose_swap [DecidableEq A] [Semiring R] (d : Domain A) (hd : d.WellFormed)
    (f : Tensor A R k (n + m)) :
    EqOn d (compose d f (swap n m))
      (fun v w => f v (append (right w) (left w))) := by
  intro v w _ hw
  change (d.power (n + m)).sum
    (fun u => f v u * (if u = append (right w) (left w) then 1 else 0)) = _
  calc
    _ = (d.power (n + m)).sum
        (fun u => if u = append (right w) (left w) then f v u else 0) := by
      apply Domain.sum_congr
      intro u _
      split_ifs <;> simp
    _ = _ := Domain.sum_ite_eq _ (d.wellFormed_power hd _) _
      (supported_swapped (n := m) (m := n) d w hw) (fun u => f v u)

/-- A leading block swap exchanges the two input blocks of an arbitrary tensor. -/
theorem swap_compose [DecidableEq A] [Semiring R] (d : Domain A) (hd : d.WellFormed)
    (f : Tensor A R (m + n) k) :
    EqOn d (compose d (swap n m) f)
      (fun v w => f (append (right v) (left v)) w) := by
  intro v w hv _
  have swap_eq (u : Boundary A (m + n)) :
      v = append (right u) (left u) ↔ u = append (right v) (left v) := by
    constructor
    · intro h
      have h' := congrArg
        (fun x : Boundary A (n + m) => append (right x) (left x)) h
      simpa only [left_append, right_append, append_left_right] using h'.symm
    · intro h
      have h' := congrArg
        (fun x : Boundary A (m + n) => append (right x) (left x)) h
      simpa only [left_append, right_append, append_left_right] using h'.symm
  change (d.power (m + n)).sum
    (fun u => (if v = append (right u) (left u) then 1 else 0) * f u w) = _
  calc
    _ = (d.power (m + n)).sum
        (fun u => if u = append (right v) (left v) then f u w else 0) := by
      apply Domain.sum_congr
      intro u _
      simp only [swap_eq u, ite_mul, one_mul, zero_mul]
    _ = _ := Domain.sum_ite_eq _ (d.wellFormed_power hd _) _
      (supported_swapped (n := n) (m := m) d v hv) (fun u => f u w)

/-- Swapping two independent tensor boxes commutes with their parallel composition.
Only selected external boundaries are compared; no completeness or finite-carrier
assumption is imposed on the ambient type. -/
theorem swap_naturality [DecidableEq A] [CommSemiring R] (d : Domain A)
    (hd : d.WellFormed) (f : Tensor A R n m) (g : Tensor A R p q) :
    EqOn d (compose d (stack f g) (swap m q))
      (compose d (swap n p) (stack g f)) := by
  intro v w hv hw
  calc
    _ = stack f g v (append (right w) (left w)) :=
      compose_swap (n := m) (m := q) d hd (stack f g) v w hv hw
    _ = stack g f (append (right v) (left v)) w := by
      simp only [stack, left_append, right_append]
      exact mul_comm _ _
    _ = _ := (swap_compose (n := n) (m := p) d hd (stack g f) v w hv hw).symm

end TensorLean.Tensor
