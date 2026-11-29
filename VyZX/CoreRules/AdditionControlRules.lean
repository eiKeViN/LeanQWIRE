/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.AdditionControl

/-! # Exact branch semantics of controlled-state addition -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem reg_one_eq (x y : Register 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; subst y; rfl
  · intro h; funext q; fin_cases q; exact h

private theorem reg_two_eq (x y : Register 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h; subst y; exact ⟨rfl,rfl⟩
  · rintro ⟨h0,h1⟩; funext q; fin_cases q
    · exact h0
    · exact h1

private def r2 (a b : Bool) : Register 2 := ![a,b]
private def r3 (a b c : Bool) : Register 3 := ![a,b,c]
private def regTwo : Register 2 ≃ Bool × Bool where
  toFun x := (x 0,x 1)
  invFun p := r2 p.1 p.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl
private def regThree : Register 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0,x 1,x 2)
  invFun p := r3 p.1 p.2.1 p.2.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl
private theorem sum_two (f : Register 2 → ℂ) :
    ∑ x, f x = f (r2 false false)+f (r2 false true)+f (r2 true false)+f (r2 true true) := by
  rw [← regTwo.symm.sum_comp]
  change (∑ p : Bool × Bool, f (r2 p.1 p.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]
private theorem sum_three (f : Register 3 → ℂ) :
    ∑ x, f x = f (r3 false false false)+f (r3 false false true)+
      f (r3 false true false)+f (r3 false true true)+f (r3 true false false)+
      f (r3 true false true)+f (r3 true true false)+f (r3 true true true) := by
  rw [← regThree.symm.sum_comp]
  change (∑ p : Bool × Bool × Bool, f (r3 p.1 p.2.1 p.2.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

private theorem green_copy_entry (y : Register 2) (x : Register 1) :
    zSpiderMatrix 1 2 0 y x = if y 0 = x 0 ∧ y 1 = x 0 then 1 else 0 := by
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx : x 0 <;>
    simp [zSpiderMatrix, reg_two_eq, register_one_eq_constant_iff, constant, hy0, hy1, hx]

private theorem copy_input_head (n : Nat) (x : Register (n+1)) :
    (Register.splitAdd 1 n (registerCast (Nat.add_comm 1 n) x)).1 0 = x 0 := by
  simp only [splitAdd_fst_apply, registerCast_apply]
  congr 1
private theorem copy_input_tail (n : Nat) (x : Register (n+1)) :
    (Register.splitAdd 1 n (registerCast (Nat.add_comm 1 n) x)).2 =
      fun q : Fin n => x q.succ := by
  funext q
  simp only [splitAdd_snd_apply, registerCast_apply]
  congr 1
  apply Fin.ext
  simp

private theorem split_r2 (a b : Bool) :
    Register.splitAdd 1 1 (r2 a b) = (constant 1 a, constant 1 b) := by
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

namespace ZX

/-- Register copying has a single unit entry in each input column, at every width. -/
theorem denote_registerCopy_apply (n : Nat) (y : Register (n+n)) (x : Register n) :
    (registerCopy n).denote y x =
      if (Register.splitAdd n n y).1 = x ∧ (Register.splitAdd n n y).2 = x then 1 else 0 := by
  induction n with
  | zero => simp [registerCopy, Matrix.one_apply, eq_iff_true_of_subsingleton]
  | succ n ih =>
    rw [registerCopy, denote_cast]
    simp only [Matrix.submatrix_apply, registerCast_rfl, Equiv.refl_apply,
      denote_compose, denote_ofWireEquiv, denote_stack, denote_zSpider]
    rw [wireEquivalenceMatrix_mul]
    simp only [Matrix.submatrix_apply, tensor_apply, green_copy_entry, ih,
      pairExtend_pullback_left, pairExtend_pullback_right, id_eq, copy_input_head, copy_input_tail]
    change (if y (pairExtendEquiv n ((0 : Fin 2).castAdd (n+n))) = x 0 ∧
        y (pairExtendEquiv n ((1 : Fin 2).castAdd (n+n))) = x 0 then 1 else 0) *
      (if (fun q : Fin n => (Register.splitAdd (n+1) (n+1) y).1 q.succ) =
          (fun q : Fin n => x q.succ) ∧
        (fun q : Fin n => (Register.splitAdd (n+1) (n+1) y).2 q.succ) =
          (fun q : Fin n => x q.succ) then 1 else 0) = _
    rw [pairExtend_left_head, pairExtend_right_head]
    simp only [← splitAdd_fst_apply, ← splitAdd_snd_apply, register_eq_succ_iff]
    split_ifs <;> simp_all

theorem denote_registerMerge_apply (n : Nat) (y : Register n) (x : Register (n+n)) :
    (registerMerge n).denote y x =
      if (Register.splitAdd n n x).1 = y ∧ (Register.splitAdd n n x).2 = y then 1 else 0 := by
  rw [registerMerge, denote_transpose]
  exact denote_registerCopy_apply n x y

private theorem sumBranchCore_apply (y : Register 2) (x : Register 1) :
    sumBranchCore.denote y x =
      if x 0 then (if y 0 ≠ y 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0)
      else (if y 0 = false ∧ y 1 = false then (Real.sqrt 2 : ℂ)⁻¹ else 0) := by
  simp only [sumBranchCore, denote_compose, denote_stack, denote_zSpider, denote_xSpider,
    denote_triangleLeft, denote_wire]
  rw [← Matrix.mul_assoc, mul_zSpiderMatrix]
  simp only [Matrix.mul_apply, Nat.reduceAdd, sum_three, tensor_apply, Matrix.one_apply]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx : x 0 <;>
    simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, hadamard_entry,
      zSpiderMatrix, reg_one_eq, reg_two_eq,
      r3, constant, Register.splitAdd, finSumFinEquiv, Fin.castAdd, Fin.natAdd, hy0, hy1, hx]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]

/-- Zero selects the uniform product branch; one selects the two mixed branches. -/
theorem denote_sumSplitter_apply (y : Register 2) (x : Register 1) :
    sumSplitter.denote y x =
      if x 0 then (if y 0 ≠ y 1 then 1 else 0)
      else (if y 0 = false ∧ y 1 = false then 1 else 0) := by
  have hs : sumSplitter.denote = (Real.sqrt 2 : ℂ) • sumBranchCore.denote := by
    rw [sumSplitter, denote_cast, denote_stack, scalarSqrt2.denote_scalar,
      constValue_scalarSqrt2, tensor_smul_left, Matrix.submatrix_smul]
    apply congrArg (fun A : Operator 1 2 => (Real.sqrt 2 : ℂ) • A)
    simpa only [denote_cast, denote_stack, denote_empty] using stack_empty_left sumBranchCore
  rw [hs, Matrix.smul_apply, smul_eq_mul, sumBranchCore_apply]
  split_ifs <;> simp

/-- Green merging contracts two equally indexed output blocks coordinatewise. -/
theorem registerMerge_tensor_apply {n : Nat} (c₀ c₁ : ZX 1 n)
    (y : Register n) (x : Register 2) :
    ((registerMerge n).denote * tensor c₀.denote c₁.denote) y x =
      c₀.denote y (Register.splitAdd 1 1 x).1 *
      c₁.denote y (Register.splitAdd 1 1 x).2 := by
  classical
  rw [Matrix.mul_apply, ← (Register.splitAdd n n).symm.sum_comp]
  simp only [Fintype.sum_prod_type, denote_registerMerge_apply, tensor_apply,
    Equiv.apply_symm_apply]
  simp [ite_and, ite_mul]

/-- Entry formula for the actual sum-controlizer graph, before controlled-state hypotheses. -/
theorem denote_sumControlizer_apply {n : Nat} (c₀ c₁ : ZX 1 n)
    (y : Register n) (x : Register 1) :
    (sumControlizer c₀ c₁).denote y x =
      if x 0 then
        c₀.denote y (constant 1 false) * c₁.denote y (constant 1 true) +
        c₀.denote y (constant 1 true) * c₁.denote y (constant 1 false)
      else c₀.denote y (constant 1 false) * c₁.denote y (constant 1 false) := by
  rw [sumControlizer, denote_compose, denote_compose, denote_stack, ← Matrix.mul_assoc,
    Matrix.mul_apply, sum_two]
  simp only [registerMerge_tensor_apply, denote_sumSplitter_apply, split_r2]
  cases hx : x 0 <;>
    simp [r2]

/-- Controlled uniform zero columns are preserved by sum-controlization. -/
theorem sumControlizer_state_zero {n : Nat} (c₀ c₁ : ZX 1 n)
    (h₀ : Exact (state0.compose c₀) (uniformState n))
    (h₁ : Exact (state0.compose c₁) (uniformState n)) :
    Exact (state0.compose (sumControlizer c₀ c₁)) (uniformState n) := by
  ext y x
  have hc₀ : c₀.denote y (constant 1 false) = 1 := by
    simpa only [Exact, show state0 = stateBit false from rfl, compose_stateBit, denote_uniformState] using
      congrArg (fun A => A y x) h₀
  have hc₁ : c₁.denote y (constant 1 false) = 1 := by
    simpa only [Exact, show state0 = stateBit false from rfl, compose_stateBit, denote_uniformState] using
      congrArg (fun A => A y x) h₁
  rw [show state0 = stateBit false from rfl, compose_stateBit, denote_sumControlizer_apply]
  simp [constant, hc₀, hc₁]

theorem sumControlizer_state_one_apply {n : Nat} (c₀ c₁ : ZX 1 n)
    (h₀ : Exact (state0.compose c₀) (uniformState n))
    (h₁ : Exact (state0.compose c₁) (uniformState n))
    (y : Register n) (x : Register 0) :
    (state1.compose (sumControlizer c₀ c₁)).denote y x =
      (state1.compose c₀).denote y x + (state1.compose c₁).denote y x := by
  have hc₀ : c₀.denote y (constant 1 false) = 1 := by
    simpa only [Exact, show state0 = stateBit false from rfl, compose_stateBit, denote_uniformState] using
      congrArg (fun A => A y x) h₀
  have hc₁ : c₁.denote y (constant 1 false) = 1 := by
    simpa only [Exact, show state0 = stateBit false from rfl, compose_stateBit, denote_uniformState] using
      congrArg (fun A => A y x) h₁
  simp only [show state1 = stateBit true from rfl, compose_stateBit,
    denote_sumControlizer_apply, constant, ite_true, hc₀, hc₁, one_mul, mul_one]
  exact add_comm _ _

/-- The one branch is exact matrix addition for every pair of controlled states. -/
theorem sumControlizer_state_one {n : Nat} (c₀ c₁ : ZX 1 n)
    (h₀ : Exact (state0.compose c₀) (uniformState n))
    (h₁ : Exact (state0.compose c₁) (uniformState n)) :
    (state1.compose (sumControlizer c₀ c₁)).denote =
      (state1.compose c₀).denote + (state1.compose c₁).denote := by
  ext y x
  exact sumControlizer_state_one_apply c₀ c₁ h₀ h₁ y x

end ZX
end VyZX
