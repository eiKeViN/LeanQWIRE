/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.MultiControlled
public import SQIR.GateDecompositions.MultiControlledRotations

/-! # Exact correctness of the source's optimized four-control X

The relative phases of RC3X cancel against its actual adjoint. The proof retains the
source 105-instruction word, using the checked three-control square-root construction.
-/

@[expose] public section
namespace SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

private theorem c3xPerm_update_other {n : Nat} (a b c d e : Fin n)
    (h : [a,b,c,d].Nodup) (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e) (hde : d ≠ e)
    (x : Register n) (v : Bool) :
    (c3xPerm a b c d h).symm (Function.update x e v) =
      Function.update ((c3xPerm a b c d h).symm x) e v := by
  funext q
  by_cases hq : q = d
  · subst q
    simp [c3xPerm,hde,hae,hbe,hce]
  · by_cases hqe : q = e
    · subst q
      simp [c3xPerm,hde.symm]
    · simp [c3xPerm,Function.update_apply,hq,hqe]

private theorem RC3X_commute_sqrt {n : Nat} (a b c d e : Fin n)
    (h4 : [a,b,c,d].Nodup) (hs : [a,b,c,e].Nodup)
    (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e) (hde : d ≠ e) :
    Commute (RC3X a b c d h4).matrix (C3SQRTX a b c e hs).matrix := by
  rcases distinct4 h4 with ⟨hab,hac,had,hbc,hbd,hcd⟩
  apply Subtype.ext
  have hm (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
      ((RC3X a b c d h4).matrix.val * ((C3SQRTX a b c e hs).matrix.val * M)) x y =
        ((C3SQRTX a b c e hs).matrix.val * ((RC3X a b c d h4).matrix.val * M)) x y := by
    simp only [RC3X_mul_apply,C3SQRTX_mul_apply,
      c3xPerm_update_other a b c d e h4 hae hbe hce hde,
      Function.update_of_ne hae,Function.update_of_ne hbe,
      Function.update_of_ne hce,Function.update_of_ne hde]
    have hpa : (c3xPerm a b c d h4).symm x a = x a := by simp [c3xPerm,had]
    have hpb : (c3xPerm a b c d h4).symm x b = x b := by simp [c3xPerm,hbd]
    have hpc : (c3xPerm a b c d h4).symm x c = x c := by simp [c3xPerm,hcd]
    have hpe : (c3xPerm a b c d h4).symm x e = x e := by simp [c3xPerm,hde.symm]
    simp only [hpa,hpb,hpc,hpe]
    cases (x a && x b && x c)
    · simp
    · simp
      ring
  ext x y
  simpa only [Matrix.UnitaryGroup.mul_val,Matrix.mul_assoc,Matrix.mul_one] using hm 1 x y

set_option maxHeartbeats 2000000 in
private theorem C4X_core_row {n : Nat} (a b c d e : Fin n)
    (h : [a,b,c,d,e].Nodup) (h4 : [a,b,c,d].Nodup) (hs : [a,b,c,e].Nodup)
    (hde : d ≠ e) (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((C3SQRTX a b c e hs).matrix.val * ((CRTX (-Real.pi/2) d e hde).matrix.val *
      ((RC3X a b c d h4).matrix.val * ((CRTX (Real.pi/2) d e hde).matrix.val * M)))) x y =
        ((RC3X a b c d h4).matrix.val * ((Matrix.unitaryPerm (c4xPerm a b c d e h)).val * M)) x y := by
  rcases distinct5 h with ⟨hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde'⟩
  have hp : phaseFactor (Real.pi/2) = Complex.I := by
    simp [phaseFactor,Complex.exp_pi_div_two_mul_I]
  have hm : phaseFactor (-Real.pi/2) = -Complex.I := by
    simp [phaseFactor,Complex.exp_neg_pi_div_two_mul_I]
  have huE2 (v : Bool) :
      Function.update (Function.update x d v) e (x e) = Function.update x d v := by
    rw [Function.update_comm hde,Function.update_eq_self]
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d <;> cases he : x e
  all_goals have huD := Function.update_eq_self d x
  all_goals have huE := Function.update_eq_self e x
  all_goals simp only [hd] at huD
  all_goals simp only [he] at huE
  all_goals simp only [he] at huE2
  all_goals simp [C3SQRTX_mul_apply,CRTX_mul_apply,RC3X_mul_apply,
    Matrix.unitaryPerm_mul_apply,c3xPerm,c4xPerm,rc3xRowPhase,
    ha,hb,hc,hd,he,huD,huE,huE2,had,hae,hbd,hbe,hcd,hce,hde,hde.symm,
    Function.update_comm hde.symm,
    rtxA,rtxB,hp,hm]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]
  all_goals ring

/-- Source C4X's 105 native instructions are exact four-control X on the entire register. -/
theorem C4X_matrix {n : Nat} (a b c d e : Fin n) (h : [a,b,c,d,e].Nodup) :
    (C4X a b c d e h).matrix = Matrix.unitaryPerm (c4xPerm a b c d e h) := by
  have h4 : [a,b,c,d].Nodup := by
    have hn := h
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn ⊢
    tauto
  have hs : [a,b,c,e].Nodup := by
    have hn := h
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn ⊢
    tauto
  have hde : d ≠ e := by intro he; simp [he] at h
  let R := (RC3X a b c d h4).matrix
  let S := (C3SQRTX a b c e hs).matrix
  let Km := (CRTX (-Real.pi/2) d e hde).matrix
  let Kp := (CRTX (Real.pi/2) d e hde).matrix
  have hc : Commute R S := RC3X_commute_sqrt a b c d e h4 hs
    (distinct5 h).2.2.2.1 (distinct5 h).2.2.2.2.2.2.1
    (distinct5 h).2.2.2.2.2.2.2.2.1 hde
  have hf : (C4X a b c d e h).matrix = S * R⁻¹ * Km * R * Kp := by
    simp only [C4X,NativeCircuit.matrix_append,Circuit.matrix_toNative,Circuit.matrix_dagger,
      RC3X,R,S,Km,Kp,mul_assoc]
  have hl : R * (C4X a b c d e h).matrix = S * Km * R * Kp := by
    rw [hf]
    calc
      _ = (R*S)*R⁻¹*Km*R*Kp := by simp only [mul_assoc]
      _ = (S*R)*R⁻¹*Km*R*Kp := by rw [hc.eq]
      _ = S*Km*R*Kp := by simp [mul_assoc]
  apply (mul_left_cancel (a := R))
  rw [hl]
  apply Subtype.ext
  ext x y
  have hm := C4X_core_row a b c d e h h4 hs hde (1 : Matrix (Register n) (Register n) ℂ) x y
  simpa only [R,S,Km,Kp,Matrix.UnitaryGroup.mul_val,Matrix.mul_assoc,Matrix.mul_one] using hm

/-- The optimized word transports both indices of every possibly correlated density matrix. -/
theorem C4X_channel_apply {n : Nat} (a b c d e : Fin n) (h : [a,b,c,d,e].Nodup)
    (ρ : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    MatrixMap.conj (C4X a b c d e h).matrix.val ρ x y =
      ρ ((c4xPerm a b c d e h).symm x) ((c4xPerm a b c d e h).symm y) := by
  have he : MatrixMap.conj (C4X a b c d e h).matrix.val =
      MatrixMap.submatrix ℂ (c4xPerm a b c d e h).symm := by
    ext1 σ
    simp [C4X_matrix,Matrix.unitaryPerm,MatrixMap.conj,MatrixMap.submatrix,
      σ.submatrix_eq_mul_mul]
  rw [he]
  rfl

end SQIR.Decompositions
