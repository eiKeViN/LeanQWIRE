/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.MultiControlledSyntax

/-! # Exact semantic contracts for optimized higher controlled-gate decompositions -/

@[expose] public section
namespace SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

private noncomputable def E (r : ℚ) : ℂ :=
  Complex.exp ((((r : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)

private theorem E_add (r s : ℚ) : E r * E s = E (r+s) := by
  simp [E, Rat.cast_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem E_mul_E_mul (r s : ℚ) (z : ℂ) : E r * (E s * z) = E (r+s) * z := by
  rw [← mul_assoc,E_add]

private theorem E_zero : E 0 = 1 := by simp [E]
private theorem E_one : E 1 = -1 := by simp [E]

private theorem phase_mul_apply {n : Nat} (r : ℚ) (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((Gate.phase r q).matrix.val * M) x y = E (if x q then r else 0) * M x y := by
  rw [Gate.phase_matrix_diagonal, Matrix.diagonal_mul]
  cases x q <;> simp [qubitUnitary, finTwoEquiv, Qubit.phaseQ, Qubit.phase, E]

private def C3XMiddle {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) : Circuit n :=
  (C3XGates a b c d h).tail.dropLast

private theorem C3X_split {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    C3XGates a b c d h = [.h d] ++ C3XMiddle a b c d h ++ [.h d] := by
  unfold C3XMiddle C3XGates
  rfl

set_option maxHeartbeats 2000000 in
private theorem C3X_middle_mul {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((C3XMiddle a b c d h).matrix.val * M) x y =
      (if x a && x b && x c && x d then (-1 : ℂ) else 1) * M x y := by
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d
  all_goals have huB := Function.update_eq_self b x
  all_goals have huC := Function.update_eq_self c x
  all_goals have huD := Function.update_eq_self d x
  all_goals simp only [hb] at huB
  all_goals simp only [hc] at huC
  all_goals simp only [hd] at huD
  all_goals simp [C3XMiddle,C3XGates,List.tail,List.dropLast,Circuit.matrix_cons,
    Circuit.matrix_nil,
    Matrix.mul_assoc,phase_mul_apply,cnot_mul_apply,
    ha,hb,hc,hd,huB,huC,huD,hab,hac,had,hbc,hbd,hcd,
    Function.update_idem,E_mul_E_mul,E_zero]
  norm_num [E_one]

private theorem C3X_mul_apply {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((C3XGates a b c d h).matrix.val * M) x y = M ((c3xPerm a b c d h).symm x) y := by
  rw [C3X_split]
  simp only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,
    Matrix.UnitaryGroup.mul_val,Matrix.mul_assoc,hadamard_mul_apply,C3X_middle_mul,
    Function.update_self,Function.update_idem]
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  simp only [Function.update_of_ne had,Function.update_of_ne hbd,Function.update_of_ne hcd]
  have hs : (Real.sqrt 2 : ℂ)^2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d
  all_goals have hu := Function.update_eq_self d x
  all_goals simp only [hd] at hu
  all_goals simp [c3xPerm,ha,hb,hc,hd,hu]
  all_goals ring_nf
  all_goals norm_num [hs]
  all_goals ring

/-- The optimized thirty-one-gate list is exact three-control X on every register amplitude. -/
theorem C3X_matrix {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    (C3X a b c d h).matrix = Matrix.unitaryPerm (c3xPerm a b c d h) := by
  rw [C3X,Circuit.matrix_toNative]
  apply Subtype.ext
  ext x y
  have hm := C3X_mul_apply a b c d h (1 : Matrix (Register n) (Register n) ℂ) x y
  simpa [Matrix.unitaryPerm_apply,Matrix.one_apply] using hm

private theorem E_quarter : E (1/4) = (1 + Complex.I) / (Real.sqrt 2 : ℝ) := by
  have he := congrArg (fun U : Matrix.unitaryGroup Qubit ℂ => U.val 1 1)
    Qubit.phaseQ_quarter_eq_T
  simpa [E,Qubit.phaseQ,Qubit.phase,Qubit.T] using he

private theorem E_neg_quarter : E (-(1/4)) = (1 - Complex.I) / (Real.sqrt 2 : ℝ) := by
  have hc : E (-(1/4)) = star (E (1/4)) := by
    norm_num [E, ← Complex.exp_conj,Complex.conj_ofNat]
  rw [hc,E_quarter]
  simp [sub_eq_add_neg]

private theorem E_half : E (1/2) = Complex.I := by
  have he := congrArg (fun U : Matrix.unitaryGroup Qubit ℂ => U.val 1 1)
    Qubit.phaseQ_half_eq_S
  simpa [E,Qubit.phaseQ,Qubit.phase,Qubit.S] using he

private theorem E_three_half : E (3/2) = -Complex.I := by
  rw [show (3/2:ℚ)=1+1/2 by norm_num,← E_add,E_one,E_half]
  ring

set_option maxHeartbeats 4000000 in
private theorem RC3XGates_mul_apply {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((RC3XGates a b c d h).matrix.val * M) x y =
      E (phase_func (x a) (x b) (x c) ((c3xPerm a b c d h).symm x d)) *
        M ((c3xPerm a b c d h).symm x) y := by
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  simp only [RC3XGates,Circuit.matrix_cons,Circuit.matrix_nil,
    Matrix.UnitaryGroup.mul_val,Matrix.UnitaryGroup.one_val,Matrix.one_mul,Matrix.mul_assoc,
    phase_mul_apply,cnot_mul_apply,hadamard_mul_apply,Function.update_self,
    Function.update_idem,Function.update_of_ne had,Function.update_of_ne hbd,
    Function.update_of_ne hcd]
  have hs : (Real.sqrt 2 : ℂ)^2 = (2:ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))
  have hs4 : (Real.sqrt 2 : ℂ)^4 = 4 := by
    calc
      _ = ((Real.sqrt 2 : ℂ)^2)^2 := pow_mul _ _ _
      _ = 4 := by rw [hs]; norm_num
  have hs6 : (Real.sqrt 2 : ℂ)^6 = 8 := by
    calc
      _ = ((Real.sqrt 2 : ℂ)^2)^3 := pow_mul _ _ _
      _ = 8 := by rw [hs]; norm_num
  have hs8 : (Real.sqrt 2 : ℂ)^8 = 16 := by
    calc
      _ = ((Real.sqrt 2 : ℂ)^2)^4 := pow_mul _ _ _
      _ = 16 := by rw [hs]; norm_num
  have hs10 : (Real.sqrt 2 : ℂ)^10 = 32 := by
    calc
      _ = ((Real.sqrt 2 : ℂ)^2)^5 := pow_mul _ _ _
      _ = 32 := by rw [hs]; norm_num
  have hs12 : (Real.sqrt 2 : ℂ)^12 = 64 := by
    calc
      _ = ((Real.sqrt 2 : ℂ)^2)^6 := pow_mul _ _ _
      _ = 64 := by rw [hs]; norm_num
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d
  all_goals have hu := Function.update_eq_self d x
  all_goals simp only [hd] at hu
  all_goals simp [ha,hb,hc,hd,hu,c3xPerm,phase_func,E_zero,E_one,E_three_half]
  all_goals norm_num only
  all_goals simp only [E_quarter,E_neg_quarter,E_half]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [hs,hs4,hs6,hs8,hs10,hs12,Complex.I_sq]
  all_goals ring

/-- RC3X has the source's exact relative phase, including signs and imaginary branches. -/
theorem RC3X_matrix_apply {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (x y : Register n) :
    (RC3X a b c d h).matrix.val x y =
      Complex.exp (((phase_func (x a) (x b) (x c) ((c3xPerm a b c d h).symm x d) : ℚ) : ℝ) *
        Real.pi * Complex.I) *
        (if (c3xPerm a b c d h).symm x = y then 1 else 0) := by
  rw [RC3X,Circuit.matrix_toNative]
  have hm := RC3XGates_mul_apply a b c d h (1 : Matrix (Register n) (Register n) ℂ) x y
  simpa [E,Matrix.one_apply] using hm

/-- RC3X's exact row phase; the target bit is the output-row label. -/
def rc3xRowPhase (a b c d : Bool) : ℂ :=
  if a && b then if c then if d then -1 else 1 else if d then -Complex.I else Complex.I else 1

/-- Monomial row action of the optimized relative-phase word on an arbitrary matrix. -/
theorem RC3X_mul_apply {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((RC3X a b c d h).matrix.val * M) x y =
      rc3xRowPhase (x a) (x b) (x c) (x d) * M ((c3xPerm a b c d h).symm x) y := by
  rw [RC3X,Circuit.matrix_toNative,RC3XGates_mul_apply]
  congr 1
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d <;>
    norm_num [c3xPerm,phase_func,rc3xRowPhase,ha,hb,hc,hd,E_zero,E_one,
      E_half,E_three_half]

/-- RC3X's source phase function multiplies the complete input basis vector, not a probability. -/
theorem RC3X_basis_amplitude {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (x : Register n) :
    (RC3X a b c d h).matrix.val (c3xPerm a b c d h x) x =
      Complex.exp (((phase_func (x a) (x b) (x c) (x d) : ℚ) : ℝ) * Real.pi * Complex.I) := by
  rw [RC3X_matrix_apply]
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  simp [c3xPerm,had,hbd,hcd]

/-- Exact monomial matrix entries, with the phase retained separately from the permutation. -/
theorem RC3X_entry {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (x y : Register n) : (RC3X a b c d h).matrix.val x y =
      rc3xRowPhase (x a) (x b) (x c) (x d) *
        if (c3xPerm a b c d h).symm x = y then 1 else 0 := by
  simpa [Matrix.one_apply] using RC3X_mul_apply a b c d h
    (1 : Matrix (Register n) (Register n) ℂ) x y

/-- Relative phases multiply both indices of arbitrary density matrices, including coherences. -/
theorem RC3X_channel_apply {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (ρ : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    MatrixMap.conj (RC3X a b c d h).matrix.val ρ x y =
      rc3xRowPhase (x a) (x b) (x c) (x d) *
        star (rc3xRowPhase (y a) (y b) (y c) (y d)) *
          ρ ((c3xPerm a b c d h).symm x) ((c3xPerm a b c d h).symm y) := by
  have he (u v : Register n) : (RC3X a b c d h).matrix.val u v =
      rc3xRowPhase (u a) (u b) (u c) (u d) *
        if (c3xPerm a b c d h).symm u = v then 1 else 0 := by
    simpa [Matrix.one_apply] using RC3X_mul_apply a b c d h (1 : Matrix (Register n) (Register n) ℂ) u v
  change (((RC3X a b c d h).matrix.val * ρ) *
    (RC3X a b c d h).matrix.val.conjTranspose) x y = _
  rw [Matrix.mul_apply]
  simp only [RC3X_mul_apply,Matrix.conjTranspose_apply,he,apply_ite,star_zero,
    mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ,↓reduceIte]
  ring_nf

end SQIR.Decompositions
