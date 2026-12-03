/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Laws

/-!
# Boundary reindexing and bending

These operations retain the source's arbitrary port functions; bijectivity is not imposed
on a plain reindexing. Native `Matrix.submatrix` supplies the implementation. Boundary
bending is a reassignment of arguments and introduces no scalar conjugation.

Source associators and inverse associators are `permutation (finCongr h)` for the corresponding
size equalities. A reverse-function delta is `Matrix.transpose (ofFunction f)`. The two source
output-wrapping definitions coincide and share `bendOutput` here. The general `repartition`
and contraction operations express the source's differently positioned joins.
-/

@[expose] public section

namespace TensorLean.Tensor

variable {A R : Type*} {n m k p q : ℕ}

/-- Reindex input arguments along a port function. -/
def permuteInput (f : Fin n → Fin p) (t : Tensor A R n m) : Tensor A R p m :=
  t.submatrix (fun v => v ∘ f) id

/-- Reindex output arguments along a port function. -/
def permuteOutput (f : Fin m → Fin q) (t : Tensor A R n m) : Tensor A R n q :=
  t.submatrix id (fun w => w ∘ f)

/-- Change the input/output partition using a function on the joint boundary. -/
def repartition (f : Fin (n + m) → Fin (p + q)) (t : Tensor A R n m) : Tensor A R p q :=
  fun v w => t (left (append v w ∘ f)) (right (append v w ∘ f))

/-- Bend a final block of output arguments into the final block of input arguments. -/
def bendOutput (t : Tensor A R n (m + k)) : Tensor A R (n + k) m :=
  fun v w => t (left v) (append w (right v))

/-- The ordinary two-argument function represented by a one-input one-output tensor. -/
def toFunction (t : Tensor A R 1 1) (a b : A) : R := t (fun _ => a) (fun _ => b)

/-- The delta tensor of a deterministic function on ordered boundaries. -/
def ofFunction [DecidableEq A] [Zero R] [One R] (f : Boundary A n → Boundary A m) :
    Tensor A R n m := fun v w => identity m (f v) w

/-- Pulling back an input boundary preserves supported equality. -/
theorem permuteInput_congr {d : Domain A} {t t' : Tensor A R n m}
    (h : EqOn d t t') (f : Fin n → Fin p) :
    EqOn d (permuteInput f t) (permuteInput f t') := by
  intro v w hv hw
  apply h _ _ _ hw
  exact (d.supported_power _ _).mpr (fun i => (d.supported_power _ _).mp hv (f i))

/-- Pulling back an output boundary preserves supported equality. -/
theorem permuteOutput_congr {d : Domain A} {t t' : Tensor A R n m}
    (h : EqOn d t t') (f : Fin m → Fin q) :
    EqOn d (permuteOutput f t) (permuteOutput f t') := by
  intro v w hv hw
  apply h _ _ hv
  exact (d.supported_power _ _).mpr (fun i => (d.supported_power _ _).mp hw (f i))

/-- Bending ports is compatible with supported semantic equality. -/
theorem bendOutput_congr {d : Domain A} {t t' : Tensor A R n (m + k)}
    (h : EqOn d t t') : EqOn d (bendOutput t) (bendOutput t') := by
  intro v w hv hw
  have hr : (d.power k).Supported (right v) :=
    (d.supported_power _ _).mpr (fun i => (d.supported_power _ _).mp hv (Fin.natAdd n i))
  exact h _ _ ((d.supported_power _ _).mpr
    (fun i => (d.supported_power _ _).mp hv (Fin.castAdd k i))) (supported_append d hw hr)

end TensorLean.Tensor
