/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeCU

/-! # Native coherent-control phase and spectator regressions -/

@[expose] public section
namespace SQIRTests.NativeCU
open SQIR

/-- The false branch stays identity for arbitrary U3 parameters and an arbitrary tail register. -/
theorem false_branch_identity {n : Nat} (q : Fin n) (θ φ lam : ℝ) (x y : Register n) :
    (nativeCU 0 q.succ (Fin.succ_ne_zero q).symm θ φ lam).matrix.val
      ((Register.splitSucc n).symm (false, x))
      ((Register.splitSucc n).symm (false, y)) = (1 : Matrix (Register n) _ ℂ) x y := by
  rw [nativeCU_succ_matrix]
  simp

/-- The true branch retains every U3 phase, rather than merely its density channel. -/
theorem true_branch_exact {n : Nat} (q : Fin n) (θ φ lam : ℝ) (x y : Register n) :
    (nativeCU 0 q.succ (Fin.succ_ne_zero q).symm θ φ lam).matrix.val
      ((Register.splitSucc n).symm (true, x))
      ((Register.splitSucc n).symm (true, y)) =
        (Matrix.unitaryAt q (qubitUnitary (Qubit.U3 θ φ lam))).val x y := by
  rw [nativeCU_succ_matrix]
  simp

/-- A controlled π phase has exactly negative amplitude on |11⟩ with a spectator present. -/
theorem controlled_pi_phase :
    (nativeCU (0 : Fin 3) 2 (by decide) 0 0 Real.pi).matrix.val
      (fun _ => true) (fun _ => true) = -1 := by
  have h := true_branch_exact (1 : Fin 2) 0 0 Real.pi
    (fun _ => true) (fun _ => true)
  have hall : (Register.splitSucc 2).symm (true, (fun _ : Fin 2 => true)) =
      (fun _ : Fin 3 => true) := by
    funext q
    fin_cases q <;> rfl
  rw [hall] at h
  simpa [Matrix.unitaryAt_apply, qubitUnitary, Qubit.U3_phase, Qubit.phase,
    finTwoEquiv] using h

/-- Cross-control amplitude blocks remain zero after the actual six native gates. -/
theorem coherent_control_cross_block {n : Nat} (q : Fin n) (θ φ lam : ℝ)
    (x y : Register n) :
    (nativeCU 0 q.succ (Fin.succ_ne_zero q).symm θ φ lam).matrix.val
      ((Register.splitSucc n).symm (false, x))
      ((Register.splitSucc n).symm (true, y)) = 0 := by
  rw [nativeCU_succ_matrix]
  simp

end SQIRTests.NativeCU
