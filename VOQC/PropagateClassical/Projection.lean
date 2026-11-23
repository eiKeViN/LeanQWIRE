/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.NonUnitaryListRepresentation
public import SQIR.Equivalences.GateIdentities
public import SQIR.UnitaryOps.ProjectorEquations
public import SQIR.Equivalences.PhaseConjugation

/-! # Selected-subspace equations for classical-state propagation

All equations concern arbitrary complex matrices. A known classical value means a two-sided
computational projection, rather than a claim about only the diagonal of a density matrix.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem noRef_native {n} (q : Fin n) (c : Circuit n) :
    c.toNative.Fresh q ↔ NoRef q c := by
  induction c with
  | nil => simp [Circuit.toNative,NoRef]
  | cons g t ih =>
    have hg : (nativeGateOfGate g).Fresh q ↔ q ∉ g.support := by
      cases g <;> rfl
    simpa only [Circuit.toNative,List.map_cons,NativeCircuit.fresh_cons,
      NoRef,List.mem_cons,forall_eq_or_imp] using and_congr hg ih

theorem noRef_projector_commute {n} (q : Fin n) (b : Bool) (c : Circuit n) (hc : NoRef q c) :
    Commute (Measurement.projector q b) c.matrix.val := by
  simpa only [Circuit.matrix_toNative] using
    CoreEquivalences.fresh_projector_commute q b c.toNative ((noRef_native q c).mpr hc)

theorem conj_commute {n} (A B : Matrix (Register n) (Register n) ℂ) (h : A * B = B * A) :
    (MatrixMap.conj A).comp (MatrixMap.conj B) =
      (MatrixMap.conj B).comp (MatrixMap.conj A) := by
  rw [MatrixMap.conj_comp,MatrixMap.conj_comp,h]

theorem noRef_branch_commute {n} (q : Fin n) (b : Bool) (c : Circuit n) (hc : NoRef q c) :
    (Measurement.branch q b).comp c.channel = c.channel.comp (Measurement.branch q b) :=
  conj_commute _ _ (noRef_projector_commute q b c hc).eq

theorem selected_conj_eq {n} (q : Fin n) (b : Bool)
    (A B : Matrix (Register n) (Register n) ℂ)
    (h : A * Measurement.projector q b = B * Measurement.projector q b) :
    (MatrixMap.conj A).comp (Measurement.branch q b) =
      (MatrixMap.conj B).comp (Measurement.branch q b) := by
  simp only [Measurement.branch,MatrixMap.conj_comp,h]

theorem selected_closed {n} (q : Fin n) (a b : Bool)
    (A : Matrix (Register n) (Register n) ℂ)
    (h : Measurement.projector q b * A * Measurement.projector q a =
      A * Measurement.projector q a) :
    (Measurement.branch q b).comp ((MatrixMap.conj A).comp (Measurement.branch q a)) =
      (MatrixMap.conj A).comp (Measurement.branch q a) := by
  simp only [Measurement.branch,MatrixMap.conj_comp,← Matrix.mul_assoc,h]

theorem commute_selected_closed {n} (q : Fin n) (b : Bool)
    (A : Matrix (Register n) (Register n) ℂ) (h : Commute (Measurement.projector q b) A) :
    (Measurement.branch q b).comp ((MatrixMap.conj A).comp (Measurement.branch q b)) =
      (MatrixMap.conj A).comp (Measurement.branch q b) := by
  apply selected_closed
  rw [h.eq,Matrix.mul_assoc,Measurement.projector_idempotent]

theorem projector_flip_selected {n} (q : Fin n) (b : Bool) :
    Measurement.projector q (!b) * (Gate.x q).matrix.val * Measurement.projector q b =
      (Gate.x q).matrix.val * Measurement.projector q b := by
  rw [CoreEquivalences.projector_x,Bool.not_not,Matrix.mul_assoc,Measurement.projector_idempotent]

/-- A CNOT with a selected control is exactly either target-X or identity on that subspace. -/
theorem cnot_selected {n} (c t : Fin n) (hct : c ≠ t) (b : Bool) :
    (Gate.cx c t hct).matrix.val * Measurement.projector c b =
      (if b then (Gate.x t).matrix.val else 1) * Measurement.projector c b := by
  have hx : (Gate.x t).matrix = Matrix.unitaryPerm (Measurement.flipPerm t) :=
    Measurement.flip_matrix t
  rw [hx]
  ext x y
  by_cases hy : y c = b
  · have hp : (Register.cnot c t hct) y =
        if b then (Measurement.flipPerm t) y else y := by
      funext q
      cases b <;> simp [Register.cnot,Measurement.flipPerm,hy]
    cases b <;>
      simp only [Measurement.projector,Gate.matrix,Matrix.mul_diagonal,hy,ite_true,
        Bool.false_eq_true,ite_false,Matrix.unitaryPerm_apply,Matrix.one_apply,
        Equiv.symm_apply_eq,mul_one] <;> rw [hp] <;> rfl
  · cases b <;> simp [Measurement.projector,Matrix.mul_diagonal,hy]

end VOQC
