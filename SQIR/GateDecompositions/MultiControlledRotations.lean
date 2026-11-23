/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.MultiControlledSyntax
public import SQIR.GateDecompositions.RotationX

/-! # Exact semantics of the optimized three-control square-root X rotation

The actual fifty-five native instructions are reduced through a common target Hadamard
conjugation to a finite phase polynomial on the selected controls. All statements retain the
source's global phase and act on arbitrary full-register matrices.
-/

@[expose] public section

namespace SQIR.Decompositions

set_option backward.isDefEq.respectTransparency false

private noncomputable def phaseNetwork {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    NativeCircuit n := by
  let hs := distinct4 h
  let hab := hs.1
  let hac := hs.2.1
  let had := hs.2.2.1
  let hbc := hs.2.2.2.1
  let hbd := hs.2.2.2.2.1
  let hcd := hs.2.2.2.2.2
  exact CU1 (Real.pi/8) a d had ++ [.cnot a b hab] ++
    CU1 (-Real.pi/8) b d hbd ++ [.cnot a b hab] ++
    CU1 (Real.pi/8) b d hbd ++ [.cnot b c hbc] ++
    CU1 (-Real.pi/8) c d hcd ++ [.cnot a c hac] ++
    CU1 (Real.pi/8) c d hcd ++ [.cnot b c hbc] ++
    CU1 (-Real.pi/8) c d hcd ++ [.cnot a c hac] ++
    CU1 (Real.pi/8) c d hcd

private theorem native_cnot_mul_apply {n : Nat} (a b : Fin n) (hab : a ≠ b)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((NativeGate.cnot a b hab).matrix.val * M) x y =
      M (Function.update x b (x b ^^ x a)) y := SQIR.cnot_mul_apply a b hab M x y

private theorem phase_factor_mul (r s : ℝ) (z : ℂ) :
    phaseFactor r * (phaseFactor s * z) = phaseFactor (r+s) * z := by
  rw [← mul_assoc, phaseFactor_add]

set_option maxHeartbeats 2000000 in
private theorem phaseNetwork_mul_apply {n : Nat} (a b c d : Fin n)
    (h : [a,b,c,d].Nodup) (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((phaseNetwork a b c d h).matrix.val * M) x y =
      (if x a && x b && x c && x d then phaseFactor (Real.pi/2) else 1) * M x y := by
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d
  all_goals have huB := Function.update_eq_self b x
  all_goals have huC := Function.update_eq_self c x
  all_goals simp only [hb] at huB
  all_goals simp only [hc] at huC
  all_goals simp [phaseNetwork, NativeCircuit.matrix_append, NativeCircuit.matrix_cons,
    Matrix.mul_assoc, CU1_mul_apply, native_cnot_mul_apply,
    ha,hb,hc,hd,huB,huC,hab,hac,hbc,hbd.symm,hcd.symm,
    Function.update_idem,phase_factor_mul]
  all_goals ring_nf
  all_goals simp only [phaseFactor_zero, one_mul, true_or]

set_option maxHeartbeats 2000000 in
/-- Common Hadamards around the thirteen source blocks combine to one outer pair. -/
private theorem C3SQRTX_matrix_factor {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    (C3SQRTX a b c d h).matrix =
      (Gate.h d).matrix * (phaseNetwork a b c d h).matrix * (Gate.h d).matrix := by
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  let H := (Gate.h d).matrix
  have hh : H * H = 1 := Gate.matrix_mul_self (.h d) rfl
  let conjugate : Matrix.unitaryGroup (Register n) ℂ →*
      Matrix.unitaryGroup (Register n) ℂ := {
    toFun := fun U => H * U * H
    map_one' := by simpa only [mul_one] using hh
    map_mul' := by
      intro U V
      symm
      calc
        (H * U * H) * (H * V * H) = (H * U) * (H * H) * (V * H) := by simp only [mul_assoc]
        _ = (H * U) * (V * H) := by rw [hh, mul_one]
        _ = H * (U * V) * H := by simp only [mul_assoc] }
  have hrot (r : ℝ) (q : Fin n) (hqd : q ≠ d) :
      conjugate (CU1 r q d hqd).matrix = (CRTX r q d hqd).matrix :=
    (CRTX_matrix r q d hqd).symm
  have hcx (q r : Fin n) (hqr : q ≠ r) (hdq : d ≠ q) (hdr : d ≠ r) :
      conjugate (NativeGate.cnot q r hqr).matrix = (NativeGate.cnot q r hqr).matrix := by
    have hc' : Commute H (NativeGate.cnot q r hqr).matrix :=
      Gate.matrix_commute (.h d) (.cx q r hqr) (by simp [Gate.support,hdq,hdr])
    change H * (NativeGate.cnot q r hqr).matrix * H = _
    calc
      _ = (NativeGate.cnot q r hqr).matrix * (H * H) := by rw [hc'.eq]; simp only [mul_assoc]
      _ = _ := by rw [hh, mul_one]
  change (C3SQRTX a b c d h).matrix = conjugate (phaseNetwork a b c d h).matrix
  simp only [C3SQRTX, phaseNetwork, NativeCircuit.matrix_append, NativeCircuit.matrix_cons,
    NativeCircuit.matrix_nil, one_mul, map_mul, hrot,
    hcx a b hab had.symm hbd.symm, hcx b c hbc hbd.symm hcd.symm,
    hcx a c hac had.symm hcd.symm]

private noncomputable def halfRoot : ℂ := Real.sqrt (1 / 2)

private theorem halfRoot_sq : halfRoot ^ 2 = (1 / 2 : ℂ) := by
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (1 / 2 : ℝ) := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  unfold halfRoot
  rw [pow_two, ← Complex.ofReal_mul, hs]
  norm_num

private theorem h_mul_apply {n : Nat} (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((Gate.h q).matrix.val * M) x y =
      halfRoot * (M (Function.update x q false) y +
        (if x q then -1 else 1) * M (Function.update x q true) y) :=
  SQIR.hadamard_mul_apply q M x y

/-- The fifty-five native gates apply the source RTX(π/2) exactly when all three controls hold. -/
theorem C3SQRTX_mul_apply {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((C3SQRTX a b c d h).matrix.val * M) x y =
      if x a && x b && x c then
        rtxA (Real.pi / 2) * M x y +
          rtxB (Real.pi / 2) * M (Function.update x d (!(x d))) y
      else M x y := by
  rw [C3SQRTX_matrix_factor]
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, h_mul_apply,
    phaseNetwork_mul_apply, Function.update_self, Function.update_idem]
  rcases distinct4 h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  simp only [Function.update_of_ne had,Function.update_of_ne hbd,Function.update_of_ne hcd]
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d
  all_goals have hu := Function.update_eq_self d x
  all_goals simp only [hd] at hu
  all_goals simp [hu,rtxA,rtxB]
  all_goals ring_nf
  all_goals norm_num [halfRoot_sq]
  all_goals ring

end SQIR.Decompositions
