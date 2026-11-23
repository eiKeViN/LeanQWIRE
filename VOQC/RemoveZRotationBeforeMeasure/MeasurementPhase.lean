/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.PropagateClassical.Projection
public import VOQC.UnitaryListRepresentation.Rewrite

/-! # Diagonal phases are unobservable immediately before the selected measurement

The phase may be separated from measurement by arbitrary commands that do not reference its
wire. Branches and correlated spectator coherences are retained throughout the proof.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

noncomputable def phaseChannel {n} (q : Fin n) (a : ℚ) := Circuit.channel [.phase a q]

private theorem phase_projector_commute {n} (q r : Fin n) (b : Bool) (a : ℚ) :
    Commute (Measurement.projector r b) (Gate.phase a q).matrix.val := by
  simpa only [UnitaryProgram.Rz,UnitaryProgram.U1,UnitaryProgram.matrix,
    Qubit.U3_phase,Gate.matrix,Qubit.phaseQ] using
    CoreEquivalences.projector_phase_commute r q b ((a : ℝ)*Real.pi)

theorem branch_phase_commute {n} (q r : Fin n) (b : Bool) (a : ℚ) :
    Commute (Measurement.branch r b) (phaseChannel q a) := by
  change (Measurement.branch r b).comp (phaseChannel q a) =
    (phaseChannel q a).comp (Measurement.branch r b)
  simpa only [Measurement.branch,phaseChannel,Circuit.channel,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
    using conj_commute _ _ (phase_projector_commute q r b a).eq

theorem noRef_phase_commute {n} (q : Fin n) (a : ℚ) (c : Circuit n) (hc : NoRef q c) :
    Commute c.channel (phaseChannel q a) := by
  have hm : Commute (Gate.phase a q).matrix c.matrix := by
    apply Rewrite.gate_commute_matrix
    intro g hg
    apply Gate.matrix_commute
    exact Finset.disjoint_singleton_left.mpr (hc g hg)
  change c.channel.comp (phaseChannel q a) = (phaseChannel q a).comp c.channel
  simpa only [phaseChannel,Circuit.channel,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
    using conj_commute _ _ (congrArg Subtype.val hm.eq.symm)

theorem fresh_phase_commute {n} (q : Fin n) (a : ℚ) (p : ComList n) (hp : ComList.Fresh q p) :
    Commute p.denote (phaseChannel q a) := by
  induction p with
  | nil => rfl
  | uc c t ih =>
    rcases (ComList.fresh_uc q c t).mp hp with ⟨hc,ht⟩
    rw [ComList.denote_uc]
    change Commute (t.denote * c.channel) (phaseChannel q a)
    exact (ih ht).mul_left (noRef_phase_commute q a c hc)
  | measure r t f s iht ihf ihs =>
    rcases (ComList.fresh_measure q r t f s).mp hp with ⟨hqr,ht,hf,hs⟩
    rw [ComList.denote_measure]
    change Commute (s.denote * (t.denote * Measurement.branch r true +
      f.denote * Measurement.branch r false)) (phaseChannel q a)
    exact (ihs hs).mul_left (((iht ht).mul_left (branch_phase_commute q r true a)).add_left
      ((ihf hf).mul_left (branch_phase_commute q r false a)))

private theorem conj_unit_smul {n} (z : ℂ) (hz : z * star z = 1)
    (A : Matrix (Register n) (Register n) ℂ) : MatrixMap.conj (z • A) = MatrixMap.conj A := by
  ext1 ρ
  change (z • A) * ρ * (z • A).conjTranspose = A * ρ * A.conjTranspose
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : star z * z = 1 := by simpa only [mul_comm] using hz
  rw [h,one_smul]

theorem branch_phase_absorb {n} (q : Fin n) (b : Bool) (a : ℚ) :
    (Measurement.branch q b) * phaseChannel q a = Measurement.branch q b := by
  have hp : (Gate.phase a q).matrix.val * Measurement.projector q b =
      (if b then phaseScalar a else 1) • Measurement.projector q b := by
    simpa only [UnitaryProgram.Rz,UnitaryProgram.U1,UnitaryProgram.matrix,
      Qubit.U3_phase,Gate.matrix,Qubit.phaseQ,phaseScalar,Complex.ofReal_mul] using
      CoreEquivalences.phase_projector q b ((a : ℝ)*Real.pi)
  have hz : (if b then phaseScalar a else 1) * star (if b then phaseScalar a else 1) = 1 := by
    cases b
    · simp
    · exact phaseScalar_unit a
  change (Measurement.branch q b).comp (phaseChannel q a) = _
  simp only [Measurement.branch,phaseChannel,Circuit.channel,Circuit.matrix_cons,
    Circuit.matrix_nil,one_mul,MatrixMap.conj_comp]
  rw [(phase_projector_commute q q b a).eq,hp]
  exact conj_unit_smul _ hz _

theorem measure_phase_absorb {n} (q : Fin n) (a : ℚ) (t f s : ComList n) :
    (NUList.measure q t f s).denote * phaseChannel q a = (NUList.measure q t f s).denote := by
  change (s.denote * (t.denote * Measurement.branch q true +
    f.denote * Measurement.branch q false)) * phaseChannel q a = _
  rw [mul_assoc,add_mul,mul_assoc,branch_phase_absorb,mul_assoc,branch_phase_absorb]
  rfl

/-- A successful first-measurement search certifies that this phase has no observable effect. -/
theorem nextMeasurement_phase_absorb {n} (q : Fin n) (a : ℚ) (p : ComList n)
    (m : ComList.MeasurementMatch q p) : p.denote * phaseChannel q a = p.denote := by
  have hp : p.denote = (NUList.measure q m.whenTrue m.whenFalse m.after).denote *
      m.before.denote := (congrArg NUList.denote m.reconstruct).trans
        (ComList.denote_append _ _)
  rw [hp,mul_assoc,(fresh_phase_commute q a m.before m.skipped).eq,← mul_assoc,
    measure_phase_absorb]

end VOQC
