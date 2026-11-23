/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.HadamardDuality

/-! # Exact native H–CNOT–T Toffoli decomposition

The fifteen-gate list follows SQIR's source CCX construction. The proof works on an
arbitrary register: its phase-polynomial middle is controlled-controlled Z, and target
Hadamards turn that diagonal operation into controlled-controlled X.
-/

@[expose] public section
namespace SQIR

set_option backward.isDefEq.respectTransparency false

/-- Two-control NOT fixes both controls and every spectator coordinate. -/
def Register.toffoli {n : Nat} (a b t : Fin n)
    (_hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Equiv.Perm (Register n) where
  toFun x := Function.update x t (x t ^^ (x a && x b))
  invFun x := Function.update x t (x t ^^ (x a && x b))
  left_inv x := by
    funext q
    by_cases hq : q = t
    · subst q
      simp [hat, hbt]
    · simp [Function.update_apply, hq]
  right_inv x := by
    funext q
    by_cases hq : q = t
    · subst q
      simp [hat, hbt]
    · simp [Function.update_apply, hq]

def toffoliMiddle {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Circuit n :=
  [.cx b t hbt, .phase (-(1/4)) t, .cx a t hat, .phase (1/4) t,
   .cx b t hbt, .phase (-(1/4)) t, .cx a t hat,
   .cx a b hab, .phase (-(1/4)) b, .cx a b hab,
   .phase (1/4) a, .phase (1/4) b, .phase (1/4) t]

/-- The source's exact fifteen native gates, in execution order. -/
def nativeToffoli {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Circuit n :=
  [.h t] ++ toffoliMiddle a b t hab hat hbt ++ [.h t]

@[simp] theorem nativeToffoli_length {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (nativeToffoli a b t hab hat hbt).length = 15 := by rfl

private noncomputable def phaseScalar (a : ℚ) : ℂ :=
  Complex.exp ((((a : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)

private theorem phaseScalar_add (a b : ℚ) :
    phaseScalar a * phaseScalar b = phaseScalar (a + b) := by
  simp [phaseScalar, Rat.cast_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phaseScalar_zero : phaseScalar 0 = 1 := by simp [phaseScalar]
private theorem phaseScalar_one : phaseScalar 1 = -1 := by simp [phaseScalar]

private theorem phase_mul_apply {n : Nat} (angle : ℚ) (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((Gate.phase angle q).matrix.val * M) x y =
      phaseScalar (if x q then angle else 0) * M x y := by
  rw [Gate.phase_matrix_diagonal, Matrix.diagonal_mul]
  cases hq : x q <;>
    simp [qubitUnitary, finTwoEquiv, Qubit.phaseQ, Qubit.phase, phaseScalar]

private theorem middle_mul_apply {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((toffoliMiddle a b t hab hat hbt).matrix.val * M) x y =
      (if x a && x b && x t then (-1 : ℂ) else 1) * M x y := by
  simp only [toffoliMiddle, Circuit.matrix_cons, Circuit.matrix_nil,
    Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val, Matrix.one_mul,
    Matrix.mul_assoc, phase_mul_apply, cnot_mul_apply]
  cases ha : x a <;> cases hb : x b <;> cases ht : x t
  all_goals have huB := Function.update_eq_self b x
  all_goals have huT := Function.update_eq_self t x
  all_goals simp only [hb] at huB
  all_goals simp only [ht] at huT
  all_goals simp [ha, hb, ht, huB, huT, hat, hbt, hab,
    Function.update_idem, ← mul_assoc, phaseScalar_add, phaseScalar_zero]
  norm_num [phaseScalar_one]

/-- The thirteen native gates between Toffoli's Hadamards form controlled-controlled Z. -/
theorem toffoliMiddle_mul_apply {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((toffoliMiddle a b t hab hat hbt).matrix.val * M) x y =
      (if x a && x b && x t then (-1 : ℂ) else 1) * M x y :=
  middle_mul_apply a b t hab hat hbt M x y

private theorem hmiddleh_mul_apply {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((Gate.h t).matrix.val * ((toffoliMiddle a b t hab hat hbt).matrix.val *
      ((Gate.h t).matrix.val * M))) x y =
      M ((Register.toffoli a b t hab hat hbt).symm x) y := by
  simp only [hadamard_mul_apply, middle_mul_apply, Function.update_self,
    Function.update_idem, Function.update_of_ne hat, Function.update_of_ne hbt]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  cases ha : x a <;> cases hb : x b <;> cases ht : x t
  all_goals have hu := Function.update_eq_self t x
  all_goals simp only [ht] at hu
  all_goals simp [Register.toffoli, ha, hb, ht, hu]
  all_goals ring_nf
  all_goals norm_num [hs]
  all_goals ring

/-- All fifteen actual native gates implement Toffoli, preserving exact amplitude phase. -/
theorem nativeToffoli_matrix {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (nativeToffoli a b t hab hat hbt).matrix =
      Matrix.unitaryPerm (Register.toffoli a b t hab hat hbt) := by
  apply Subtype.ext
  ext x y
  have hm := hmiddleh_mul_apply a b t hab hat hbt
    (1 : Matrix (Register n) (Register n) ℂ) x y
  simpa [nativeToffoli, Circuit.matrix_append, Circuit.matrix_cons,
    Circuit.matrix_nil, Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc,
    Matrix.unitaryPerm_apply, Matrix.one_apply] using hm

/-- Every density-matrix entry is transported by the expected Toffoli permutation. -/
theorem nativeToffoli_channel_apply {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ρ : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    (nativeToffoli a b t hab hat hbt).channel ρ x y =
      ρ ((Register.toffoli a b t hab hat hbt).symm x)
        ((Register.toffoli a b t hab hat hbt).symm y) := by
  have h : (nativeToffoli a b t hab hat hbt).channel =
      MatrixMap.submatrix ℂ (Register.toffoli a b t hab hat hbt).symm := by
    ext1 σ
    simp [Circuit.channel, nativeToffoli_matrix, Matrix.unitaryPerm,
      MatrixMap.conj, MatrixMap.submatrix, σ.submatrix_eq_mul_mul]
  rw [h]
  rfl

/-- A valid native Toffoli restores every amplitude when run twice. -/
theorem nativeToffoli_twice {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (nativeToffoli a b t hab hat hbt ++ nativeToffoli a b t hab hat hbt).matrix = 1 := by
  rw [Circuit.matrix_append, nativeToffoli_matrix, ← Matrix.unitaryPerm_mul]
  have he : Register.toffoli a b t hab hat hbt * Register.toffoli a b t hab hat hbt = 1 := by
    ext x q
    change Function.update (Function.update x t (x t ^^ (x a && x b))) t
      ((Function.update x t (x t ^^ (x a && x b))) t ^^
        ((Function.update x t (x t ^^ (x a && x b))) a &&
          (Function.update x t (x t ^^ (x a && x b))) b)) q = x q
    by_cases hq : q = t
    · subst q; simp [hat, hbt]
    · simp [Function.update_apply, hq]
  rw [he, Matrix.unitaryPerm_one]

end SQIR
