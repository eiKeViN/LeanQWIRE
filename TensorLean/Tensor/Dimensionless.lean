/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Arity-polymorphic tensors

Generator interpretation may be defined at every arity. A tensor of one fixed arity extends
by zero at every other arity. The comparison lemmas expose this contract without requiring
clients to unfold dependent transports.
-/

@[expose] public section

namespace TensorLean

/-- A family of tensors indexed by both boundary sizes. -/
abbrev DimensionlessTensor (A R : Type*) := (n m : ℕ) → Tensor A R n m

namespace DimensionlessTensor

/-- Supported equivalence of arity-polymorphic interpretations, at every pair of sizes. -/
def EqOn (d : Domain A) (f g : DimensionlessTensor A R) : Prop :=
  ∀ n m, Tensor.EqOn d (f n m) (g n m)

theorem EqOn.refl (d : Domain A) (f : DimensionlessTensor A R) : EqOn d f f :=
  fun n m => Tensor.EqOn.refl d (f n m)

theorem EqOn.symm {d : Domain A} {f g : DimensionlessTensor A R}
    (h : EqOn d f g) : EqOn d g f := fun n m => (h n m).symm

theorem EqOn.trans {d : Domain A} {f g h : DimensionlessTensor A R}
    (hfg : EqOn d f g) (hgh : EqOn d g h) : EqOn d f h :=
  fun n m => (hfg n m).trans (hgh n m)

end DimensionlessTensor

namespace Tensor

variable {A R : Type*} {n m : ℕ}

/-- Extend a fixed-arity tensor by zero at other input or output arities. -/
def extend [Zero R] (f : Tensor A R n m) : DimensionlessTensor A R :=
  fun n' m' v w =>
    if hn : n' = n then
      if hm : m' = m then
        f (fun i => v (Fin.cast hn.symm i)) (fun i => w (Fin.cast hm.symm i))
      else 0
    else 0

@[simp] theorem extend_same [Zero R] (f : Tensor A R n m) : extend f n m = f := by
  funext v w
  simp [extend]

/-- An input arity mismatch gives the zero tensor. -/
theorem extend_of_ne_left [Zero R] (f : Tensor A R n m) {n' m' : ℕ} (h : n' ≠ n) :
    extend f n' m' = 0 := by
  funext v w
  simp [extend, h]

/-- An output arity mismatch gives the zero tensor, regardless of the input arity. -/
theorem extend_of_ne_right [Zero R] (f : Tensor A R n m) {n' m' : ℕ} (h : m' ≠ m) :
    extend f n' m' = 0 := by
  funext v w
  by_cases hn : n' = n <;> simp [extend, h, hn]

/-- Extending fixed-arity generators preserves supported semantic equivalence. -/
theorem extend_congr [Zero R] {d : Domain A} {f g : Tensor A R n m} (h : EqOn d f g) :
    DimensionlessTensor.EqOn d (extend f) (extend g) := by
  intro n' m' v w hv hw
  by_cases hn : n' = n
  · subst n'
    by_cases hm : m' = m
    · subst m'
      simpa only [extend_same] using h v w hv hw
    · simp [extend, hm]
  · simp [extend, hn]

/-- Parallel copies of a one-wire tensor, using the native finite product. -/
def stackCopies [CommMonoid R] (f : Tensor A R 1 1) (n : ℕ) : Tensor A R n n :=
  fun v w => ∏ i, f (fun _ => v i) (fun _ => w i)

@[simp] theorem stackCopies_zero [CommMonoid R] (f : Tensor A R 1 1)
    (v w : Boundary A 0) : stackCopies f 0 v w = 1 := by simp [stackCopies]

/-- Splitting off the first copy preserves the source's head-before-tail ordering. -/
theorem stackCopies_succ [CommMonoid R] (f : Tensor A R 1 1) (n : ℕ)
    (v w : Boundary A (n + 1)) :
    stackCopies f (n + 1) v w =
      f (fun _ => v 0) (fun _ => w 0) * stackCopies f n (Fin.tail v) (Fin.tail w) := by
  exact Fin.prod_univ_succ _

end Tensor
end TensorLean
