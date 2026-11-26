/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.Partition

/-! # Product vectors and local slices for intrinsic wire partitions

These exact finite-product identities supply the concrete tensor action needed when
separated constraints are characterized by pure product vectors.
-/

@[expose] public section
namespace HeisenbergLogic.WirePartition

/-- Replacing a local slice is the same actual wire assignment as updating that block. -/
theorem splitBlock_symm_update {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (a : SQIR.Register (p.width i)) (q : SQIR.Register n) :
    (p.splitBlock i).symm (a, (p.splitBlock i q).2) =
      p.registerEquiv.symm (Function.update (p.registerEquiv q) i a) := by
  apply p.registerEquiv.injective
  change p.registerEquiv (p.registerEquiv.symm
      ((Equiv.piSplitAt i (fun j => SQIR.Register (p.width j))).symm
        (a, (p.splitBlock i q).2))) =
    p.registerEquiv (p.registerEquiv.symm (Function.update (p.registerEquiv q) i a))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (Equiv.piSplitAt i (fun j => SQIR.Register (p.width j))).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp [Equiv.piSplitAt]
  · funext j
    change p.registerEquiv q j = Function.update (p.registerEquiv q) i a j
    simp only [Function.update_of_ne j.property]


/-- Expand a product vector into one chosen local factor and all spectator factors. -/
theorem productVector_split {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (vectors : (j : Fin p.blocks) → SQIR.Register (p.width j) → ℂ)
    (q : SQIR.Register n) :
    p.productVector vectors q = vectors i (p.registerEquiv q i) *
      ∏ j ∈ (Finset.univ : Finset (Fin p.blocks)).erase i,
        vectors j (p.registerEquiv q j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => vectors j (p.registerEquiv q j))
    (Finset.mem_univ i)).symm

/-- A local-slice replacement changes precisely the corresponding product factor. -/
theorem productVector_slice {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (vectors : (j : Fin p.blocks) → SQIR.Register (p.width j) → ℂ)
    (a : SQIR.Register (p.width i)) (q : SQIR.Register n) :
    p.productVector vectors ((p.splitBlock i).symm (a, (p.splitBlock i q).2)) =
      vectors i a * ∏ j ∈ (Finset.univ : Finset (Fin p.blocks)).erase i,
        vectors j (p.registerEquiv q j) := by
  rw [splitBlock_symm_update, productVector_split p i]
  simp only [Equiv.apply_symm_apply, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- A padded operator acts on the chosen factor of an actual product vector. -/
theorem blockOperator_productVector {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (A : Operator (p.width i))
    (vectors : (j : Fin p.blocks) → SQIR.Register (p.width j) → ℂ)
    (q : SQIR.Register n) :
    (p.blockOperator i A).mulVec (p.productVector vectors) q =
      A.mulVec (vectors i) (p.registerEquiv q i) *
        ∏ j ∈ (Finset.univ : Finset (Fin p.blocks)).erase i,
          vectors j (p.registerEquiv q j) := by
  rw [blockOperator_mulVec]
  have hs : (fun a => p.productVector vectors
      ((p.splitBlock i).symm (a, (p.splitBlock i q).2))) =
      fun a => vectors i a * ∏ j ∈ (Finset.univ : Finset (Fin p.blocks)).erase i,
        vectors j (p.registerEquiv q j) := by
    funext a
    exact productVector_slice p i vectors a q
  rw [hs]
  change (∑ a, A (p.registerEquiv q i) a * (vectors i a * _)) = _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- A product of local satisfying vectors satisfies each padded local constraint. -/
theorem satisfies_blockOperator_productVector {n : Nat} (p : WirePartition n)
    (i : Fin p.blocks) (A : Operator (p.width i))
    (vectors : (j : Fin p.blocks) → SQIR.Register (p.width j) → ℂ)
    (h : Satisfies A (vectors i)) :
    Satisfies (p.blockOperator i A) (p.productVector vectors) := by
  funext q
  rw [blockOperator_productVector, h, productVector_split p i]

end HeisenbergLogic.WirePartition
