/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.Basic

/-! # Hadamard duality of indexed CNOT gates

The row-action formulas below reduce local gate identities on an arbitrary finite register
to the affected coordinates while retaining every other coordinate and arbitrary matrix input.
-/

@[expose] public section

namespace SQIR

theorem hadamard_mul_apply {n : Nat} (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Gate.h q).matrix.val * M) a b =
      (Real.sqrt (1 / 2) : ℂ) *
        (M (Function.update a q false) b +
          (if a q then -1 else 1) * M (Function.update a q true) b) := by
  rw [Gate.matrix, Matrix.unitaryAt_mul_apply]
  cases a q <;>
    simp [qubitUnitary, Qubit.H, finTwoEquiv] <;> ring

theorem cnot_mul_apply {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Gate.cx c t hct).matrix.val * M) a b =
      M (Function.update a t (a t ^^ a c)) b := by
  rw [Gate.matrix, Matrix.unitaryPerm_mul_apply]
  rfl

/-- Hadamard on the control exchanges the direction of a target-Hadamard conjugation. -/
theorem Gate.hadamard_control_duality {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (Gate.h c).matrix * (Gate.cx c t hct).matrix * (Gate.h c).matrix =
      (Gate.h t).matrix * (Gate.cx t c hct.symm).matrix * (Gate.h t).matrix := by
  let Hc := (Gate.h c).matrix
  let Ht := (Gate.h t).matrix
  let U := (Gate.cx c t hct).matrix
  let V := (Gate.cx t c hct.symm).matrix
  have hc : Hc * Hc = 1 := Gate.matrix_mul_self (.h c) rfl
  have ht : Ht * Ht = 1 := Gate.matrix_mul_self (.h t) rfl
  have hcomm : Commute Hc Ht := Gate.matrix_commute _ _ (by
    simpa [Gate.support] using hct)
  have htarget : Ht * U * Ht = Hc * V * Hc := by
    apply Subtype.ext
    rw [hch_diagonal c t hct, hch_diagonal t c hct.symm]
    congr 1
    funext a
    rw [Bool.and_comm]
  have htc : Ht * Hc * Ht = Hc := by
    rw [hcomm.eq.symm, mul_assoc, ht, mul_one]
  have hleft : (Ht * Hc) * (Ht * U * Ht) * (Hc * Ht) = Hc * U * Hc := by
    calc
      _ = (Ht * Hc * Ht) * U * (Ht * Hc * Ht) := by simp only [mul_assoc]
      _ = _ := by rw [htc]
  have hright : (Ht * Hc) * (Hc * V * Hc) * (Hc * Ht) = Ht * V * Ht := by
    calc
      _ = Ht * (Hc * Hc) * V * (Hc * Hc) * Ht := by simp only [mul_assoc]
      _ = _ := by rw [hc]; simp
  have he := congrArg (fun W => (Ht * Hc) * W * (Hc * Ht)) htarget
  exact hleft.symm.trans (he.trans hright)

/-- CNOT can cross an H–CNOT–H block with the source's noninterference condition. -/
theorem cnot_hch_commute {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Circuit.matrix [.cx a b hab, .h b, .cx b c hbc, .h b] =
      Circuit.matrix [.h b, .cx b c hbc, .h b, .cx a b hab] := by
  have hh : Commute (Gate.cx a b hab).matrix (Gate.h c).matrix :=
    Gate.matrix_commute _ _ (by simp [Gate.support, Ne.symm hac, Ne.symm hbc])
  have hcx := Gate.cnot_shared_target_commute a c b hab hbc.symm
  have hb := (hh.mul_right hcx).mul_right hh
  rw [← Gate.hadamard_control_duality b c hbc] at hb
  simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc] using hb.eq.symm

end SQIR
