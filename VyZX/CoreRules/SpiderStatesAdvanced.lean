/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderStateRepeats
public import VyZX.CoreRules.SpiderStatesBasic
public import VyZX.CoreRules.SpiderGeometry
public import VyZX.CoreRules.StackedPairs
public import VyZX.CoreData.Triangle

/-! # Uniform states, triangles and repeated computational-basis copying

All repeated maps below are ordinary stacked diagrams. The matrix product formula
retains arbitrary tensor widths and includes the empty tensor product.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

namespace ZX

theorem uniformState_nStack (n : Nat) :
    Exact (repeatState (zSpider 0 1 0) n) (uniformState n) := by
  ext y x
  simp [denote_repeatState, zSpider_zero_one]

theorem uniformState_fold (n : Nat) (h₀ : n * 0 = 0) (h₁ : n * 1 = n) :
    Exact (((zSpider 0 1 0).nStack n).cast h₀ h₁) (uniformState n) :=
  uniformState_nStack n

theorem uniformState_cast {n m : Nat} (h : n = m) :
    (uniformState n).cast rfl h = uniformState m := by subst m; rfl

theorem uniformState_split (n m : Nat) :
    Exact (uniformState (n + m)) ((uniformState n).stack (uniformState m)) := by
  ext y x
  simp [tensor_apply]

/-- Every wire equivalence preserves the all-one state matrix. -/
theorem uniformState_matrix_permutation {n m : Nat} (e : Fin n ≃ Fin m) :
    wireEquivalenceMatrix e * (uniformState n).denote = (uniformState m).denote := by
  rw [wireEquivalenceMatrix_mul]
  ext y x
  simp

theorem uniformState_permutation {n m : Nat} (d : ZX n m) (e : Fin n ≃ Fin m)
    (h : d.denote = wireEquivalenceMatrix e) :
    Exact ((uniformState n).compose d) (uniformState m) := by
  rw [Exact, denote_compose, h, uniformState_matrix_permutation]

theorem uniformState_certified_permutation {n m : Nat} (d : ZX n m)
    (p : PermutationWitness d) : Exact ((uniformState n).compose d) (uniformState m) :=
  uniformState_permutation d _ p.denote

theorem uniformState_scalar (n : Nat) :
    ((uniformState n).compose (uniformState n).transpose).constValue = (2 : ℂ) ^ n := by
  simp [constValue, denote_compose, denote_transpose, Matrix.transpose_apply,
    Matrix.mul_apply, Fintype.card_fin]

/-- Every computational-basis effect evaluates the uniform state to one. -/
theorem uniformState_basis_inner {n : Nat} (b : Register n) :
    Exact ((uniformState n).compose (basisState b).transpose) empty := by
  ext y x
  simp [denote_compose, denote_transpose, Matrix.transpose_apply, Matrix.mul_apply,
    denote_basisState, Matrix.one_apply, eq_iff_true_of_subsingleton]

theorem triangle_stateBit (b : Bool) :
    Exact ((stateBit b).compose triangle)
      (if b then state1 else zSpider 0 1 0) := by
  ext y x
  rw [compose_stateBit, denote_triangle]
  cases b <;> cases hy : y 0 <;>
    simp [constant, hy, zSpider_zero_one]

theorem triangleLeft_stateBit (b : Bool) :
    Exact ((stateBit b).compose triangleLeft)
      (if b then zSpider 0 1 0 else state0) := by
  ext y x
  rw [compose_stateBit, denote_triangleLeft]
  cases b <;> cases hy : y 0 <;>
    simp [constant, hy, zSpider_zero_one]

theorem triangle_cancel :
    Exact (((zSpider 1 2 0).compose (triangleLeft.stack triangle)).compose
      (zSpider 2 1 0)) wire := by
  ext y x
  simp only [denote_compose, denote_stack, denote_zSpider, denote_wire]
  rw [zSpiderMatrix_mul]
  simp_rw [mul_zSpiderMatrix]
  simp only [tensor_apply, denote_triangle, denote_triangleLeft,
    splitAdd_fst_apply, splitAdd_snd_apply]
  have hyy : y = constant 1 (y 0) := (registerOneEquiv.left_inv y).symm
  have hxx : x = constant 1 (x 0) := (registerOneEquiv.left_inv x).symm
  rw [hyy, hxx]
  cases y 0 <;> cases x 0 <;> simp [constant, funext_iff]

theorem zSpider_stateBit_nStack (b : Bool) (n : Nat) (α : ℝ) :
    Exact ((stateBit b).compose (zSpider 1 n α))
      (scale (if b then phase α else 1) (repeatState (stateBit b) n)) :=
  (zSpider_stateBit n α b).trans ((stateBit_nStack b n).symm.scale _)

/-- The actual tensor power of the green two-to-one merge, with simplified boundaries. -/
def parallelMerge (n : Nat) : ZX (n + n) n :=
  ((zSpider 2 1 0).nStack n).cast (by omega) (Nat.mul_one n)

private theorem merge_entry (y : Register 1) (x : Register 2) :
    zSpiderMatrix 2 1 0 y x = if x 0 = y 0 ∧ x 1 = y 0 then 1 else 0 := by
  cases hy : y 0 <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [zSpiderMatrix, constant,
      funext_iff, Fin.forall_fin_succ, hy, h0, h1]

/-- Each actual repeated merge tests its own adjacent input pair independently. -/
theorem denote_parallelMerge_prod (n : Nat) (y : Register n) (x : Register (n + n)) :
    (parallelMerge n).denote y x = ∏ i : Fin n,
      if x (pairLeftIndex i) = y i ∧ x (pairRightIndex i) = y i then 1 else 0 := by
  simp only [parallelMerge, denote_cast, Matrix.submatrix_apply, denote_nStack,
    tensorPowerRect_apply_blocks, denote_zSpider, merge_entry]
  apply Finset.prod_congr rfl
  intro i hi
  congr 2 <;> congr 1 <;>
    simp [registerBlock, registerCast_apply, finProdFinEquiv,
      pairLeftIndex, pairRightIndex, Nat.add_comm]

/-- Reorder a register's two identical blocks into adjacent repeated bits. -/
def duplicateAdjacent {n : Nat} (b : Register n) : Register (n + n) :=
  wireRegister (pairInterleaveEquiv n) ((Register.splitAdd n n).symm (b, b))

theorem denote_parallelMerge (n : Nat) (y : Register n) (x : Register (n + n)) :
    (parallelMerge n).denote y x = if x = duplicateAdjacent y then 1 else 0 := by
  classical
  rw [denote_parallelMerge_prod]
  have heq : x = duplicateAdjacent y ↔
      ∀ i : Fin n, x (pairLeftIndex i) = y i ∧ x (pairRightIndex i) = y i := by
    rw [duplicateAdjacent, ← Equiv.symm_apply_eq]
    rw [← (Register.splitAdd n n).injective.eq_iff, Equiv.apply_symm_apply]
    simp only [Prod.ext_iff, funext_iff, splitAdd_fst_apply, splitAdd_snd_apply]
    change ((∀ i, x (pairInterleaveEquiv n (i.castAdd n)) = y i) ∧
      (∀ i, x (pairInterleaveEquiv n (i.natAdd n)) = y i)) ↔ _
    simp only [pairInterleave_left, pairInterleave_right, forall_and]
  by_cases h : x = duplicateAdjacent y
  · rw [ite_eq_left h]
    simp [(heq.mp h)]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp (mt heq.mpr h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A basis row after all repeated merges is the adjacent duplicated basis row. -/
theorem parallelMerge_basis_row {n : Nat} (b : Register n) :
    (basisState b).transpose.denote * (parallelMerge n).denote =
      (basisState (duplicateAdjacent b)).transpose.denote := by
  ext y x
  simp only [denote_transpose, Matrix.transpose_apply, Matrix.mul_apply,
    denote_basisState]
  simp_rw [ite_mul]
  simp only [zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul,
    denote_parallelMerge]

/-- Arbitrary input wire reorderings retain the full repeated-merge basis action. -/
theorem parallelMerge_permuted_basis_row {n : Nat} (b : Register n)
    (e : Equiv.Perm (Fin (n + n))) :
    (basisState b).transpose.denote *
      ((ofPermutation e).compose (parallelMerge n)).denote =
      (basisState ((wireRegister e).symm (duplicateAdjacent b))).transpose.denote := by
  rw [denote_compose, ← Matrix.mul_assoc, parallelMerge_basis_row, denote_ofPermutation]
  have he : wirePermutationMatrix e = wireEquivalenceMatrix e := rfl
  rw [he]
  rw [mul_wireEquivalenceMatrix]
  ext y x
  simp [denote_transpose, Matrix.transpose_apply, denote_basisState,
    Matrix.submatrix_apply, Equiv.eq_symm_apply]

/-- Interleaving the inputs yields two identical contiguous basis blocks. -/
theorem parallelMerge_interleaved_basis_row {n : Nat} (b : Register n) :
    (basisState b).transpose.denote *
      ((ofPermutation (pairInterleaveEquiv n)).compose (parallelMerge n)).denote =
      tensor (basisState b).transpose.denote (basisState b).transpose.denote := by
  rw [parallelMerge_permuted_basis_row]
  simp only [duplicateAdjacent, Equiv.symm_apply_apply]
  simp only [denote_transpose]
  rw [← tensor_transpose, ← denote_stack, basisState_stack]

end ZX
end VyZX
