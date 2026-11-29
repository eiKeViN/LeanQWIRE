/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.CapCup
public import VyZX.CoreRules.Wires
public import VyZX.CoreData.Vectorization

/-! # Exact finite-register semantics of generalized compact pairs -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators

theorem pairExtend_left_head (n : Nat) :
    pairExtendEquiv n ((0 : Fin 2).castAdd (n + n)) =
      (0 : Fin (n + 1)).castAdd (n + 1) := by
  change pairExtendEquiv n (((0 : Fin 1).castAdd 1).castAdd (n + n)) = _
  apply Fin.ext
  simp only [pairExtendEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]

theorem pairExtend_right_head (n : Nat) :
    pairExtendEquiv n ((1 : Fin 2).castAdd (n + n)) =
      (0 : Fin (n + 1)).natAdd (n + 1) := by
  change pairExtendEquiv n (((0 : Fin 1).natAdd 1).castAdd (n + n)) = _
  apply Fin.ext
  simp only [pairExtendEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]
  omega

theorem pairExtend_left_tail (n : Nat) (i : Fin n) :
    pairExtendEquiv n ((i.castAdd n).natAdd 2) = i.succ.castAdd (n + 1) := by
  apply Fin.ext
  simp only [pairExtendEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]
  omega

theorem pairExtend_right_tail (n : Nat) (i : Fin n) :
    pairExtendEquiv n ((i.natAdd n).natAdd 2) = i.succ.natAdd (n + 1) := by
  apply Fin.ext
  simp only [pairExtendEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]
  omega

theorem pairExtend_pullback_left {n : Nat} (y : Register ((n + 1) + (n + 1))) :
    (Register.splitAdd n n ((Register.splitAdd 2 (n + n)
      ((wireRegister (pairExtendEquiv n)).symm y)).2)).1 =
      fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) y).1 q.succ := by
  funext q
  simp only [splitAdd_fst_apply, splitAdd_snd_apply]
  change y (pairExtendEquiv n ((q.castAdd n).natAdd 2)) = _
  rw [pairExtend_left_tail]

theorem pairExtend_pullback_right {n : Nat} (y : Register ((n + 1) + (n + 1))) :
    (Register.splitAdd n n ((Register.splitAdd 2 (n + n)
      ((wireRegister (pairExtendEquiv n)).symm y)).2)).2 =
      fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) y).2 q.succ := by
  funext q
  simp only [splitAdd_snd_apply]
  change y (pairExtendEquiv n ((q.natAdd n).natAdd 2)) = _
  rw [pairExtend_right_tail]

/-- Two Boolean registers agree iff their first bits and all later bits agree. -/
theorem register_eq_succ_iff {n : Nat} (x y : Register (n + 1)) :
    x = y ↔ x 0 = y 0 ∧ (fun q : Fin n => x q.succ) = (fun q => y q.succ) := by
  constructor
  · intro h
    subst y
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    funext q
    refine Fin.cases h0 (fun i => congrFun ht i) q

/-- A compact pair assigns unit amplitude precisely to equal same-order blocks. -/
theorem ZX.denote_pairState_apply (n : Nat) (y : Register (n + n)) (x : Register 0) :
    (pairState n).denote y x =
      if (Register.splitAdd n n y).1 = (Register.splitAdd n n y).2 then 1 else 0 := by
  induction n generalizing x with
  | zero =>
    have h : (Register.splitAdd 0 0 y).1 = (Register.splitAdd 0 0 y).2 := Subsingleton.elim _ _
    simp [pairState, Subsingleton.elim x y, h]
  | succ n ih =>
    rw [pairState, denote_cast]
    simp only [denote_compose, denote_ofWireEquiv, denote_stack, denote_cup, Matrix.submatrix_apply, registerCast_rfl, Equiv.refl_apply]
    change (wireEquivalenceMatrix (pairExtendEquiv n) *
      tensor cupMatrix (pairState n).denote) y (registerCast (show 0 + 0 = 0 by rfl) x) = _
    rw [wireEquivalenceMatrix_mul]
    simp only [Matrix.submatrix_apply, tensor_apply, ih,
      pairExtend_pullback_left, pairExtend_pullback_right, cupMatrix]
    change (if y (pairExtendEquiv n ((0 : Fin 2).castAdd (n + n))) =
        y (pairExtendEquiv n ((1 : Fin 2).castAdd (n + n))) then 1 else 0) *
      (if (fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) y).1 q.succ) =
        (fun q : Fin n => (Register.splitAdd (n + 1) (n + 1) y).2 q.succ) then 1 else 0) = _
    rw [pairExtend_left_head, pairExtend_right_head]
    simp only [← splitAdd_fst_apply, ← splitAdd_snd_apply, register_eq_succ_iff]
    split_ifs <;> simp_all

theorem ZX.denote_pairEffect_apply (n : Nat) (y : Register 0) (x : Register (n + n)) :
    (pairEffect n).denote y x =
      if (Register.splitAdd n n x).1 = (Register.splitAdd n n x).2 then 1 else 0 := by
  rw [pairEffect, denote_transpose]
  exact denote_pairState_apply n x y

/-- The compact pair is the column vectorization of the complete-register identity. -/
theorem ZX.denote_pairState (n : Nat) :
    (pairState n).denote = vectorize (1 : Operator n n) := by
  ext y x
  simp only [denote_pairState_apply, vectorize_apply, Matrix.one_apply]
  simp only [eq_comm]

theorem ZX.denote_pairEffect (n : Nat) :
    (pairEffect n).denote = (vectorize (1 : Operator n n))ᵀ := by
  rw [pairEffect, denote_transpose, denote_pairState]


/-- Rectangular matrix pullthrough requires no representability assumption on the map. -/
theorem pairState_matrix_pullthrough_right {n m : Nat} (A : Operator n m) :
    tensor (1 : Operator n n) A * (ZX.pairState n).denote =
      tensor Aᵀ (1 : Operator m m) * (ZX.pairState m).denote := by
  simp only [ZX.denote_pairState, tensor_mul_vectorize, Matrix.one_mul,
    Matrix.mul_one, Matrix.transpose_one, Matrix.transpose_transpose]

theorem pairState_matrix_pullthrough_left {n m : Nat} (A : Operator n m) :
    tensor A (1 : Operator n n) * (ZX.pairState n).denote =
      tensor (1 : Operator m m) Aᵀ * (ZX.pairState m).denote := by
  simp only [ZX.denote_pairState, tensor_mul_vectorize, Matrix.one_mul,
    Matrix.mul_one, Matrix.transpose_one]

theorem pairEffect_matrix_pullthrough_left {n m : Nat} (A : Operator n m) :
    (ZX.pairEffect m).denote * tensor A (1 : Operator m m) =
      (ZX.pairEffect n).denote * tensor (1 : Operator n n) Aᵀ := by
  have h := congrArg Matrix.transpose (pairState_matrix_pullthrough_left Aᵀ)
  simpa only [Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, ZX.pairEffect, ZX.denote_transpose] using h

theorem pairEffect_matrix_pullthrough_right {n m : Nat} (A : Operator n m) :
    (ZX.pairEffect m).denote * tensor (1 : Operator m m) A =
      (ZX.pairEffect n).denote * tensor Aᵀ (1 : Operator n n) := by
  have h := congrArg Matrix.transpose (pairState_matrix_pullthrough_right Aᵀ)
  simpa only [Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, ZX.pairEffect, ZX.denote_transpose] using h

/-- Bend and unbend any rectangular matrix using the actual compact state. -/
theorem compact_matrix_double_bend {n m : Nat} (A : Operator n m) :
    unvectorize (tensor (1 : Operator n n) A * (ZX.pairState n).denote) = A := by
  simp only [ZX.denote_pairState, tensor_mul_vectorize,
    Matrix.mul_one, Matrix.transpose_one, unvectorize_vectorize]

/-- Moving an arbitrary linear map across a pair state uses transpose, not adjoint. -/
theorem ZX.pairState_pullthrough_right {n m : Nat} (d : ZX n m) :
    ((pairState n).compose ((wires n).stack d)).denote =
      ((pairState m).compose (d.transpose.stack (wires m))).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_transpose, denote_pairState,
    tensor_mul_vectorize, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one,
    Matrix.transpose_transpose]

theorem ZX.pairState_pullthrough_left {n m : Nat} (d : ZX n m) :
    ((pairState n).compose (d.stack (wires n))).denote =
      ((pairState m).compose ((wires m).stack d.transpose)).denote := by
  simp only [denote_compose, denote_stack, denote_wires, denote_transpose, denote_pairState,
    tensor_mul_vectorize, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one]

/-- The corresponding effect equation follows by transposing the state equation. -/
theorem ZX.pairEffect_pullthrough_left {n m : Nat} (d : ZX n m) :
    ((d.stack (wires m)).compose (pairEffect m)).denote =
      (((wires n).stack d.transpose).compose (pairEffect n)).denote := by
  have h := congrArg Matrix.transpose (pairState_pullthrough_left d.transpose)
  simpa only [denote_compose, denote_stack, denote_wires, denote_transpose,
    Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, pairEffect, denote_transpose] using h

theorem ZX.pairEffect_pullthrough_right {n m : Nat} (d : ZX n m) :
    (((wires m).stack d).compose (pairEffect m)).denote =
      ((d.transpose.stack (wires n)).compose (pairEffect n)).denote := by
  have h := congrArg Matrix.transpose (pairState_pullthrough_right d.transpose)
  simpa only [denote_compose, denote_stack, denote_wires, denote_transpose,
    Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, pairEffect, denote_transpose] using h

/-- Complex conjugation fixes unnormalized compact pairs entrywise. -/
theorem ZX.pairState_conjugate (n : Nat) :
    (pairState n).conjugate.denote = (pairState n).denote := by
  rw [denote_conjugate]
  ext y x
  simp only [Matrix.map_apply, denote_pairState_apply]
  split_ifs <;> simp

theorem ZX.pairEffect_conjugate (n : Nat) :
    (pairEffect n).conjugate.denote = (pairEffect n).denote := by
  rw [denote_conjugate]
  ext y x
  simp only [Matrix.map_apply, denote_pairEffect_apply]
  split_ifs <;> simp

theorem ZX.pairState_adjoint (n : Nat) :
    (pairState n).adjoint.denote = (pairEffect n).denote := by
  rw [adjoint, denote_transpose, pairState_conjugate, pairEffect, denote_transpose]

theorem ZX.pairEffect_transpose (n : Nat) :
    (pairEffect n).transpose.denote = (pairState n).denote := by
  simp only [pairEffect, transpose_transpose]

/-- Exchanging spider colors leaves generalized pairs unchanged at every width. -/
theorem ZX.pairState_colorSwap (n : Nat) :
    (pairState n).colorSwap.denote = (pairState n).denote := by
  rw [denote_colorSwap, denote_pairState]
  have h0 : hadamards 0 = (1 : Operator 0 0) := by
    ext y x
    simp [hadamards, Matrix.one_apply, Subsingleton.elim y x]
  rw [h0, Matrix.mul_one, ← vectorize_hadamards]
  simp only [Matrix.mul_one, hadamards_sq]

theorem ZX.pairEffect_colorSwap (n : Nat) :
    (pairEffect n).colorSwap.denote = (pairEffect n).denote := by
  simp only [pairEffect, colorSwap_transpose, denote_transpose, pairState_colorSwap]

/-- Closing all n wire pairs produces the exact scalar dimension, rather than a quotient. -/
theorem ZX.pair_loop_apply (n : Nat) (y x : Register 0) :
    ((pairState n).compose (pairEffect n)).denote y x = (2 : ℂ) ^ n := by
  rw [denote_compose, Matrix.mul_apply, ← (Register.splitAdd n n).symm.sum_comp]
  simp only [denote_pairEffect_apply, denote_pairState_apply, Equiv.apply_symm_apply,
    Fintype.sum_prod_type]
  simp [Fintype.card_fin]

/-- Nested pairs reverse the first block and preserve the second block's order. -/
theorem ZX.denote_nestedPairState_apply (n : Nat) (y : Register (n + n)) (x : Register 0) :
    (nestedPairState n).denote y x =
      if (fun q => (Register.splitAdd n n y).1 (Fin.revPerm q)) =
        (Register.splitAdd n n y).2 then 1 else 0 := by
  rw [nestedPairState, denote_compose, denote_stack, denote_reverseWires, denote_wires,
    ← wirePermutationMatrix_one n, tensor_wirePermutationMatrix]
  change (wireEquivalenceMatrix (sumPermutation (Fin.revPerm : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n))) * (pairState n).denote) y x = _
  rw [wireEquivalenceMatrix_mul]
  simp only [Matrix.submatrix_apply, denote_pairState_apply]
  change (if (Register.splitAdd n n (fun q => y (sumPermutation Fin.revPerm 1 q))).1 =
      (Register.splitAdd n n (fun q => y (sumPermutation Fin.revPerm 1 q))).2 then 1 else 0) = _
  rw [splitAdd_pullback_sumPermutation]
  rfl

theorem ZX.denote_nestedPairEffect_apply (n : Nat) (y : Register 0) (x : Register (n + n)) :
    (nestedPairEffect n).denote y x =
      if (fun q => (Register.splitAdd n n x).1 (Fin.revPerm q)) =
        (Register.splitAdd n n x).2 then 1 else 0 := by
  rw [nestedPairEffect, denote_transpose]
  exact denote_nestedPairState_apply n x y

/-- Interleaved pairs are the explicit regrouping of same-order block pairs. -/
theorem ZX.denote_stackedCups_apply (n : Nat) (y : Register (n + n)) (x : Register 0) :
    (stackedCups n).denote y x =
      if (Register.splitAdd n n (fun q => y (pairInterleaveEquiv n q))).1 =
        (Register.splitAdd n n (fun q => y (pairInterleaveEquiv n q))).2 then 1 else 0 := by
  rw [stackedCups, denote_compose, denote_ofPermutation]
  change (wireEquivalenceMatrix (pairInterleaveEquiv n) * (pairState n).denote) y x = _
  rw [wireEquivalenceMatrix_mul]
  exact denote_pairState_apply n _ x

theorem ZX.denote_stackedCaps_apply (n : Nat) (y : Register 0) (x : Register (n + n)) :
    (stackedCaps n).denote y x =
      if (Register.splitAdd n n (fun q => x (pairInterleaveEquiv n q))).1 =
        (Register.splitAdd n n (fun q => x (pairInterleaveEquiv n q))).2 then 1 else 0 := by
  rw [stackedCaps, denote_transpose]
  exact denote_stackedCups_apply n x y

end VyZX
