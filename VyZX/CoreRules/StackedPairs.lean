/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.PairSplit

/-! # Adjacent pair amplitudes and tensor recursion

The independent product of Kronecker deltas states the source tensor-power
semantics directly on physical coordinate pairs `(0,1),(2,3),…`.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped BigOperators Matrix

def pairLeftIndex {n : Nat} (i : Fin n) : Fin (n + n) := ⟨2 * i.val, by omega⟩
def pairRightIndex {n : Nat} (i : Fin n) : Fin (n + n) := ⟨2 * i.val + 1, by omega⟩

theorem pairInterleave_left {n : Nat} (i : Fin n) :
    pairInterleaveEquiv n (i.castAdd n) = pairLeftIndex i := by
  have h : Fin.cast (show n + n = 2 * n by omega) (i.castAdd n) =
      (finProdFinEquiv ((0 : Fin 2), i) : Fin (2 * n)) := by
    apply Fin.ext
    simp [finProdFinEquiv]
  change Fin.cast (show n * 2 = n + n by omega) (finProdFinEquiv ((finProdFinEquiv.symm
    (Fin.cast (show n + n = 2 * n by omega) (i.castAdd n)) : Fin 2 × Fin n).swap)) = _
  rw [h, Equiv.symm_apply_apply]
  apply Fin.ext
  simp [pairLeftIndex, finProdFinEquiv]

theorem pairInterleave_right {n : Nat} (i : Fin n) :
    pairInterleaveEquiv n (i.natAdd n) = pairRightIndex i := by
  have h : Fin.cast (show n + n = 2 * n by omega) (i.natAdd n) =
      (finProdFinEquiv ((1 : Fin 2), i) : Fin (2 * n)) := by
    apply Fin.ext
    simp [finProdFinEquiv]
  change Fin.cast (show n * 2 = n + n by omega) (finProdFinEquiv ((finProdFinEquiv.symm
    (Fin.cast (show n + n = 2 * n by omega) (i.natAdd n)) : Fin 2 × Fin n).swap)) = _
  rw [h, Equiv.symm_apply_apply]
  apply Fin.ext
  simp [pairRightIndex, finProdFinEquiv, Nat.add_comm]

/-- All adjacent Bell-pair constraints, as an independent finite tensor product. -/
theorem ZX.denote_stackedCups_prod (n : Nat) (y : Register (n + n)) (x : Register 0) :
    (stackedCups n).denote y x =
      ∏ i : Fin n, if y (pairLeftIndex i) = y (pairRightIndex i) then 1 else 0 := by
  rw [denote_stackedCups_apply]
  simp only [funext_iff, splitAdd_fst_apply, splitAdd_snd_apply,
    pairInterleave_left, pairInterleave_right]
  by_cases h : ∀ i : Fin n, y (pairLeftIndex i) = y (pairRightIndex i)
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem ZX.denote_stackedCaps_prod (n : Nat) (y : Register 0) (x : Register (n + n)) :
    (stackedCaps n).denote y x =
      ∏ i : Fin n, if x (pairLeftIndex i) = x (pairRightIndex i) then 1 else 0 := by
  rw [stackedCaps, denote_transpose]
  exact denote_stackedCups_prod n x y

/-- Adding one adjacent Bell pair is exactly stacking the primitive cup on the left. -/
theorem ZX.stackedCups_succ (n : Nat) :
    ((ZX.cup.stack (stackedCups n)).cast (by omega) (by omega)).denote =
      (stackedCups (n + 1)).denote := by
  ext y x
  simp only [denote_cast, Matrix.submatrix_apply, denote_stack, tensor_apply,
    denote_cup, cupMatrix, denote_stackedCups_prod, Fin.prod_univ_succ,
    splitAdd_fst_apply, splitAdd_snd_apply, registerCast_apply]
  have h0 : Fin.cast (show 2 + (n + n) = (n + 1) + (n + 1) by omega)
      ((0 : Fin 2).castAdd (n + n)) = pairLeftIndex (0 : Fin (n + 1)) := by
    apply Fin.ext
    rfl
  have h1 : Fin.cast (show 2 + (n + n) = (n + 1) + (n + 1) by omega)
      ((1 : Fin 2).castAdd (n + n)) = pairRightIndex (0 : Fin (n + 1)) := by
    apply Fin.ext
    rfl
  rw [h0, h1]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hl : Fin.cast (show 2 + (n + n) = (n + 1) + (n + 1) by omega)
      ((pairLeftIndex i).natAdd 2) = pairLeftIndex i.succ := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_natAdd, pairLeftIndex, Fin.val_succ]
    omega
  have hr : Fin.cast (show 2 + (n + n) = (n + 1) + (n + 1) by omega)
      ((pairRightIndex i).natAdd 2) = pairRightIndex i.succ := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_natAdd, pairRightIndex, Fin.val_succ]
    omega
  rw [hl, hr]

theorem ZX.stackedCaps_succ (n : Nat) :
    ((ZX.cup.stack (stackedCups n)).cast (by omega) (by omega)).transpose.denote =
      (stackedCaps (n + 1)).denote := by
  rw [denote_transpose, stackedCups_succ, stackedCaps, denote_transpose]

end VyZX
