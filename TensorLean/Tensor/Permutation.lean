/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Symmetric

/-! # Ordered sums of wire permutations -/

@[expose] public section

namespace TensorLean.Tensor

variable {A R : Type*} {n m p q : ℕ}

/-- Apply two wire equivalences to successive boundary blocks. -/
def blockSumEquiv (e : Fin n ≃ Fin m) (f : Fin p ≃ Fin q) : Fin (n + p) ≃ Fin (m + q) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr e f)).trans finSumFinEquiv

@[simp] theorem blockSumEquiv_castAdd (e : Fin n ≃ Fin m) (f : Fin p ≃ Fin q)
    (i : Fin n) : blockSumEquiv e f (Fin.castAdd p i) = Fin.castAdd q (e i) := by
  simp [blockSumEquiv]

@[simp] theorem blockSumEquiv_natAdd (e : Fin n ≃ Fin m) (f : Fin p ≃ Fin q)
    (i : Fin p) : blockSumEquiv e f (Fin.natAdd n i) = Fin.natAdd m (f i) := by
  simp [blockSumEquiv]

/-- Stacking two boundary permutations gives their ordered block sum. -/
theorem stack_permutation [DecidableEq A] [Semiring R]
    (e : Fin n ≃ Fin m) (f : Fin p ≃ Fin q) :
    stack (permutation e) (permutation f) =
      (permutation (blockSumEquiv e f) : Tensor A R (n + p) (m + q)) := by
  funext v w
  have heq : v = w ∘ blockSumEquiv e f ↔
      left v = left w ∘ e ∧ right v = right w ∘ f := by
    constructor
    · intro h
      constructor
      · funext i
        simpa only [left, Function.comp_apply, blockSumEquiv_castAdd] using
          congrFun h (Fin.castAdd p i)
      · funext i
        simpa only [right, Function.comp_apply, blockSumEquiv_natAdd] using
          congrFun h (Fin.natAdd n i)
    · rintro ⟨hl, hr⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [left, Function.comp_apply, blockSumEquiv_castAdd] using congrFun hl j
      · simpa only [right, Function.comp_apply, blockSumEquiv_natAdd] using congrFun hr j
  simp only [stack, permutation, heq]
  split_ifs <;> simp_all

/-- The identity delta is the reflexive boundary permutation. -/
theorem identity_eq_permutation [DecidableEq A] [Zero R] [One R] (n : ℕ) :
    identity n = (permutation (Equiv.refl (Fin n)) : Tensor A R n n) := rfl

end TensorLean.Tensor
