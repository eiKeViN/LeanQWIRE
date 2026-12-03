/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Basic

/-!
# Native matrix interpretation

The indices are the supported boundary assignments, rather than all points of the carrier.
The bridge is exact on `EqOn`. Its multiplication law explicitly requires no duplicates;
raw repeated-domain composition remains available in `Tensor.Basic`.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean.Tensor

variable {A R : Type*} {n m k : ℕ}

/-- The finite type of boundary assignments drawn from the selected support. -/
abbrev SupportedBoundary (d : Domain A) (n : ℕ) :=
  {v : Boundary A n // (d.power n).Supported v}

/-- Restrict a tensor to its supported input/output values, with inputs indexing rows. -/
def toMatrix (d : Domain A) (f : Tensor A R n m) :
    Matrix (SupportedBoundary d n) (SupportedBoundary d m) R := fun v w => f v w

/-- Supported equality is precisely equality of native matrices. -/
theorem eqOn_iff_toMatrix_eq (d : Domain A) (f g : Tensor A R n m) :
    EqOn d f g ↔ toMatrix d f = toMatrix d g := by
  constructor
  · intro h
    funext v w
    exact h v w v.property w.property
  · intro h v w hv hw
    exact congrFun (congrFun h ⟨v, hv⟩) ⟨w, hw⟩

/-- Raw composition restricts to matrix multiplication under the no-duplicates premise. -/
theorem toMatrix_compose [DecidableEq A] [Semiring R] (d : Domain A)
    (hd : d.WellFormed) (f : Tensor A R n m) (g : Tensor A R m k) :
    toMatrix d (compose d f g) = toMatrix d f * toMatrix d g := by
  funext v w
  exact Domain.sum_eq_sum_subtype (d.power m) (d.wellFormed_power hd m) _

@[simp] theorem toMatrix_identity [DecidableEq A] [Zero R] [One R] (d : Domain A)
    (n : ℕ) : toMatrix d (identity n : Tensor A R n n) = 1 := by
  ext v w
  simp [toMatrix, identity, Matrix.one_apply, Subtype.ext_iff]

end TensorLean.Tensor
