/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.AdditionRules

/-! # Source additive decompositions and one-leg basis contractions -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
namespace ZX
set_option backward.isDefEq.respectTransparency false

private theorem reg_two_eq (x y : Register 2) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h; subst y; exact ⟨rfl,rfl⟩
  · rintro ⟨h0,h1⟩; funext q; fin_cases q
    · exact h0
    · exact h1

private theorem join_left (a b : Register 1) :
    ((Register.splitAdd 1 1).symm (a,b)) 0 = a 0 := rfl
private theorem join_right (a b : Register 1) :
    ((Register.splitAdd 1 1).symm (a,b)) 1 = b 0 := rfl

/-- The two exact computational-basis amplitudes of an arbitrary red one-output state. -/
theorem xSpider_zero_one_add_decomposition (α : ℝ) :
    Exact (xSpider 0 1 α)
      (add (scale ((1+phase α)/(Real.sqrt 2 : ℂ)) state0)
        (scale ((1-phase α)/(Real.sqrt 2 : ℂ)) state1)) := by
  ext y x
  cases hy : y 0 <;>
    simp [denote_add, denote_scale, Matrix.smul_apply, xSpider_zero_one, hy]

theorem zSpider_zero_one_add_decomposition (α : ℝ) :
    Exact (zSpider 0 1 α) (add state0 (scale (phase α) state1)) := by
  ext y x
  cases hy : y 0 <;> simp [denote_add, denote_scale, Matrix.smul_apply, zSpider_zero_one, hy]

/-- The ordinary wire is the sum of its two rank-one computational-basis projectors. -/
theorem wire_add_decomposition :
    Exact wire (add (state0.transpose.compose state0) (state1.transpose.compose state1)) := by
  ext y x
  have heq : y = x ↔ y 0 = x 0 := registerOneEquiv.injective.eq_iff.symm
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [denote_add, denote_compose, denote_transpose, Matrix.mul_apply, Matrix.one_apply,
      heq, hy, hx]

/-- The red two-output state splits into its equal-parity and unequal-parity terms. -/
theorem xSpider_zero_two_add_decomposition (α : ℝ) :
    Exact (xSpider 0 2 α)
      (add (scale ((1+phase α)/2)
          (add (state0.stack state0) (state1.stack state1)))
        (scale ((1-phase α)/2)
          (add (state0.stack state1) (state1.stack state0)))) := by
  ext y x
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp [denote_add, denote_scale, Matrix.smul_apply, denote_stack, tensor_apply,
      Register.splitAdd, finSumFinEquiv, Fin.castAdd, Fin.natAdd,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, hadamard_entry,
      Fin.prod_univ_succ, hy0, hy1]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

/-- Inserting a basis ket into the bottom input exposes the selected matrix column. -/
theorem compose_tailState {m : Nat} (d : ZX 2 m) (b : Bool)
    (y : Register m) (x : Register 1) :
    ((wire.stack (stateBit b)).compose d).denote y x =
      d.denote y ((Register.splitAdd 1 1).symm (x, constant 1 b)) := by
  classical
  rw [denote_compose, Matrix.mul_apply, ← (Register.splitAdd 1 1).symm.sum_comp]
  simp only [Fintype.sum_prod_type, denote_stack, tensor_apply, denote_wire,
    Matrix.one_apply, denote_stateBit, Equiv.apply_symm_apply]
  have hfirst : (Register.splitAdd 1 0 x).1 = x := by funext q; rfl
  rw [hfirst]
  simp only [← register_one_eq_constant_iff]
  simp only [mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The top-input selection uses an explicit empty-boundary transport. -/
theorem compose_firstState {m : Nat} (d : ZX 2 m) (b : Bool)
    (y : Register m) (x : Register 1) :
    ((((stateBit b).stack wire).compose d).cast (Nat.zero_add 1) rfl).denote y x =
      d.denote y ((Register.splitAdd 1 1).symm (constant 1 b, x)) := by
  classical
  rw [denote_cast, Matrix.submatrix_apply, denote_compose, Matrix.mul_apply,
    ← (Register.splitAdd 1 1).symm.sum_comp]
  simp only [Fintype.sum_prod_type, denote_stack, tensor_apply, denote_wire,
    Matrix.one_apply, denote_stateBit, Equiv.apply_symm_apply,
    registerCast_rfl, Equiv.refl_apply]
  have htail : (Register.splitAdd 0 1 x).2 = x := by funext q; fin_cases q; rfl
  rw [htail]
  simp only [← register_one_eq_constant_iff]
  simp only [mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem zSpider_merge_stateBit_bottom (b : Bool) (α : ℝ) :
    Exact ((wire.stack (stateBit b)).compose (zSpider 2 1 α))
      (scale (if b then phase α else 1) ((stateBit b).transpose.compose (stateBit b))) := by
  ext y x
  rw [compose_tailState]
  cases b <;> cases hy : y 0 <;> cases hx : x 0 <;>
    simp [denote_scale, Matrix.smul_apply, denote_compose, denote_transpose, denote_stateBit,
      Matrix.mul_apply, zSpiderMatrix, register_one_eq_constant_iff, reg_two_eq, join_left, join_right,
      constant, hy, hx]

theorem zSpider_merge_stateBit_top (b : Bool) (α : ℝ) :
    Exact ((((stateBit b).stack wire).compose (zSpider 2 1 α)).cast (Nat.zero_add 1) rfl)
      (scale (if b then phase α else 1) ((stateBit b).transpose.compose (stateBit b))) := by
  ext y x
  rw [compose_firstState]
  cases b <;> cases hy : y 0 <;> cases hx : x 0 <;>
    simp [denote_scale, Matrix.smul_apply, denote_compose, denote_transpose, denote_stateBit,
      Matrix.mul_apply, zSpiderMatrix, register_one_eq_constant_iff, reg_two_eq, join_left, join_right,
      constant, hy, hx]

theorem xSpider_merge_stateBit_bottom (b : Bool) (α : ℝ) :
    Exact ((wire.stack (stateBit b)).compose (xSpider 2 1 α))
      (scale (Real.sqrt 2 : ℂ)⁻¹ (xSpider 1 1 (if b then Real.pi+α else α))) := by
  ext y x
  rw [compose_tailState]
  cases b <;> cases hy : y 0 <;> cases hx : x 0 <;>
    simp [denote_scale, Matrix.smul_apply, xSpiderMatrix_eq_dirac, xSpiderDirac,
      xBasisAmplitude, hadamard_entry, Fin.prod_univ_succ,
      join_left, join_right, constant, hy, hx, phase_add] <;> ring

theorem xSpider_merge_stateBit_top (b : Bool) (α : ℝ) :
    Exact ((((stateBit b).stack wire).compose (xSpider 2 1 α)).cast (Nat.zero_add 1) rfl)
      (scale (Real.sqrt 2 : ℂ)⁻¹ (xSpider 1 1 (if b then Real.pi+α else α))) := by
  ext y x
  rw [compose_firstState]
  cases b <;> cases hy : y 0 <;> cases hx : x 0 <;>
    simp [denote_scale, Matrix.smul_apply, xSpiderMatrix_eq_dirac, xSpiderDirac,
      xBasisAmplitude, hadamard_entry, Fin.prod_univ_succ,
      join_left, join_right, constant, hy, hx, phase_add] <;> ring

end ZX
end VyZX
