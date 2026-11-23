/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.HadamardDuality
public import SQIR.UnitarySem.PhaseEquivalence

/-! # Scalar-correct primitive identities for Hadamard reduction -/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

private noncomputable def hr : ℂ := Real.sqrt (1 / 2)

private theorem hr_sq : hr ^ 2 = (1 / 2 : ℂ) := by
  unfold hr
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrt_two_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

private theorem quarter_unit : (hr * (1 + Complex.I)) * star (hr * (1 + Complex.I)) = 1 := by
  have hs : star hr = hr := by simp [hr]
  rw [star_mul,star_add,star_one,hs,show star Complex.I = -Complex.I by simp]
  ring_nf
  norm_num [hr_sq,Complex.I_sq]

private theorem neg_quarter_unit : (hr * (1 - Complex.I)) * star (hr * (1 - Complex.I)) = 1 := by
  have hs : star hr = hr := by simp [hr]
  rw [star_mul,star_sub,star_one,hs,show star Complex.I = -Complex.I by simp]
  ring_nf
  norm_num [hr_sq,Complex.I_sq]

private theorem phase_three_halves : Qubit.phaseQ (3/2) = Qubit.S⁻¹ := by
  rw [show (3/2 : ℚ) = -(1/2) + 2 by norm_num,Qubit.phaseQ_period_two,
    Qubit.phaseQ_neg_half_eq_inv_S]

private theorem s_mul {n} (q : Fin n) (M : Matrix (Register n) (Register n) ℂ) (x y) :
    ((Gate.phase (1/2) q).matrix.val * M) x y =
      (if x q then Complex.I else 1) * M x y := by
  rw [Gate.matrix,Matrix.unitaryAt_mul_apply,Qubit.phaseQ_half_eq_S]
  have hu := Function.update_eq_self q x
  cases hx : x q <;> simp only [hx] at hu ⊢ <;>
    simp [qubitUnitary,Qubit.S,finTwoEquiv,hu]

private theorem sd_mul {n} (q : Fin n) (M : Matrix (Register n) (Register n) ℂ) (x y) :
    ((Gate.phase (3/2) q).matrix.val * M) x y =
      (if x q then -Complex.I else 1) * M x y := by
  rw [Gate.matrix,Matrix.unitaryAt_mul_apply,phase_three_halves]
  have hu := Function.update_eq_self q x
  cases hx : x q <;> simp only [hx] at hu ⊢ <;>
    simp [qubitUnitary,Qubit.S,finTwoEquiv,hu,Matrix.UnitaryGroup.inv_val]

/-- H–S–H retains its nontrivial quarter-turn global scalar. -/
theorem hsh_phaseEquivalent {n} (q : Fin n) :
    Circuit.PhaseEquivalent [.h q,.phase (1/2) q,.h q]
      [.phase (3/2) q,.h q,.phase (3/2) q] := by
  refine ⟨hr * (1 + Complex.I),quarter_unit,?_⟩
  have hm (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
      ((Circuit.matrix [.h q,.phase (1/2) q,.h q]).val * M) x y =
        hr * (1 + Complex.I) * ((Circuit.matrix [.phase (3/2) q,.h q,.phase (3/2) q]).val * M) x y := by
    simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul,Matrix.UnitaryGroup.mul_val,
      Matrix.mul_assoc,hadamard_mul_apply,s_mul,sd_mul,Function.update_self,
      Function.update_idem]
    have hu := Function.update_eq_self q x
    cases hx : x q <;> simp only [hx] at hu ⊢ <;> simp [hu,hr] <;> ring_nf <;>
      norm_num [Complex.I_sq,sqrt_two_sq] <;> ring
  ext x y
  simpa only [Matrix.mul_one,Matrix.smul_apply,smul_eq_mul] using hm 1 x y

theorem hsdh_phaseEquivalent {n} (q : Fin n) :
    Circuit.PhaseEquivalent [.h q,.phase (3/2) q,.h q]
      [.phase (1/2) q,.h q,.phase (1/2) q] := by
  refine ⟨hr * (1 - Complex.I),neg_quarter_unit,?_⟩
  have hm (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
      ((Circuit.matrix [.h q,.phase (3/2) q,.h q]).val * M) x y =
        hr * (1 - Complex.I) * ((Circuit.matrix [.phase (1/2) q,.h q,.phase (1/2) q]).val * M) x y := by
    simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul,Matrix.UnitaryGroup.mul_val,
      Matrix.mul_assoc,hadamard_mul_apply,s_mul,sd_mul,Function.update_self,
      Function.update_idem]
    have hu := Function.update_eq_self q x
    cases hx : x q <;> simp only [hx] at hu ⊢ <;> simp [hu,hr] <;> ring_nf <;>
      norm_num [Complex.I_sq,sqrt_two_sq] <;> ring
  ext x y
  simpa only [Matrix.mul_one,Matrix.smul_apply,smul_eq_mul] using hm 1 x y

/-- The source five-to-three Hadamard/CNOT rule is exact, rather than only phase equivalent. -/
theorem hs_cnot_sdg_h {n} (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.h t,.phase (1/2) t,.cx c t hct,.phase (3/2) t,.h t] =
      Circuit.matrix [.phase (3/2) t,.cx c t hct,.phase (1/2) t] := by
  apply Subtype.ext
  have hm (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
      ((Circuit.matrix [.h t,.phase (1/2) t,.cx c t hct,.phase (3/2) t,.h t]).val * M) x y =
        ((Circuit.matrix [.phase (3/2) t,.cx c t hct,.phase (1/2) t]).val * M) x y := by
    simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul,Matrix.UnitaryGroup.mul_val,
      Matrix.mul_assoc,hadamard_mul_apply,s_mul,sd_mul,cnot_mul_apply,Function.update_self,
      Function.update_idem,Function.update_of_ne hct]
    have hu := Function.update_eq_self t x
    cases hc : x c <;> cases ht : x t
    all_goals simp only [ht] at hu
    all_goals simp [hu]
    all_goals ring_nf
    all_goals norm_num [sqrt_two_sq,Complex.I_sq]
    all_goals ring
  ext x y
  simpa only [Matrix.mul_one] using hm 1 x y

theorem hsdg_cnot_s_h {n} (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.h t,.phase (3/2) t,.cx c t hct,.phase (1/2) t,.h t] =
      Circuit.matrix [.phase (1/2) t,.cx c t hct,.phase (3/2) t] := by
  apply Subtype.ext
  have hm (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
      ((Circuit.matrix [.h t,.phase (3/2) t,.cx c t hct,.phase (1/2) t,.h t]).val * M) x y =
        ((Circuit.matrix [.phase (1/2) t,.cx c t hct,.phase (3/2) t]).val * M) x y := by
    simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul,Matrix.UnitaryGroup.mul_val,
      Matrix.mul_assoc,hadamard_mul_apply,s_mul,sd_mul,cnot_mul_apply,Function.update_self,
      Function.update_idem,Function.update_of_ne hct]
    have hu := Function.update_eq_self t x
    cases hc : x c <;> cases ht : x t
    all_goals simp only [ht] at hu
    all_goals simp [hu]
    all_goals ring_nf
    all_goals norm_num [sqrt_two_sq,Complex.I_sq]
    all_goals ring
  ext x y
  simpa only [Matrix.mul_one] using hm 1 x y

end VOQC
