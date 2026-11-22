/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.NondeterministicSemantics

/-! # Admissible pure branches, impossible outcomes and unnormalized weights -/

@[expose] public section

namespace SQIRTests.NondeterministicSemantics

open SQIR

def zeroBits : Register 1 := fun _ => false
def oneBits : Register 1 := fun _ => true

def ket0 : StateVector 1 := Pi.single zeroBits 1
def ket1 : StateVector 1 := Pi.single oneBits 1

private theorem bits_ne : zeroBits ≠ oneBits := by decide

private theorem ket0_ne_zero : ket0 ≠ 0 := by
  intro h
  have he := congrFun h zeroBits
  norm_num [ket0] at he

private theorem ket1_ne_zero : ket1 ≠ 0 := by
  intro h
  have he := congrFun h oneBits
  norm_num [ket1] at he

private theorem project_ket0_true : (Measurement.projector (0 : Fin 1) true).mulVec ket0 = 0 := by
  change (Measurement.projector (0 : Fin 1) true).mulVec (Pi.single zeroBits 1) = 0
  rw [Measurement.projector_basis]
  rfl

private theorem project_ket0_false : (Measurement.projector (0 : Fin 1) false).mulVec ket0 = ket0 := by
  change (Measurement.projector (0 : Fin 1) false).mulVec (Pi.single zeroBits 1) = ket0
  rw [Measurement.projector_basis]
  rfl

private theorem project_ket1_true : (Measurement.projector (0 : Fin 1) true).mulVec ket1 = ket1 := by
  change (Measurement.projector (0 : Fin 1) true).mulVec (Pi.single oneBits 1) = ket1
  rw [Measurement.projector_basis]
  rfl

private theorem project_ket1_false : (Measurement.projector (0 : Fin 1) false).mulVec ket1 = 0 := by
  change (Measurement.projector (0 : Fin 1) false).mulVec (Pi.single oneBits 1) = 0
  rw [Measurement.projector_basis]
  rfl

/-- Basis zero has only the false outcome; the true projection is exactly impossible. -/
theorem basis_zero_only (φ : StateVector 1) :
    Program.Evaluates (.observe 0) ket0 φ ↔ φ = ket0 := by
  simp only [Program.observe, Program.evaluates_measure_iff, project_ket0_true, project_ket0_false]
  simp [ket0_ne_zero]

theorem impossible_true_projection : (Measurement.projector (0 : Fin 1) true).mulVec ket0 = 0 :=
  project_ket0_true

def trueBranch : StateVector 1 := Complex.I • ket1
def falseBranch : StateVector 1 := (2 : ℂ) • ket0
def superposition : StateVector 1 := falseBranch + trueBranch

private theorem trueBranch_ne_zero : trueBranch ≠ 0 := by
  intro h
  have he := congrFun h oneBits
  norm_num [trueBranch, ket1, Complex.ext_iff] at he

private theorem falseBranch_ne_zero : falseBranch ≠ 0 := by
  intro h
  have he := congrFun h zeroBits
  norm_num [falseBranch, ket0] at he

theorem project_true : (Measurement.projector (0 : Fin 1) true).mulVec superposition =
    trueBranch := by
  simp only [superposition, trueBranch, falseBranch, Matrix.mulVec_add, Matrix.mulVec_smul,
    project_ket0_true, project_ket1_true]
  simp

theorem project_false : (Measurement.projector (0 : Fin 1) false).mulVec superposition =
    falseBranch := by
  simp only [superposition, trueBranch, falseBranch, Matrix.mulVec_add, Matrix.mulVec_smul,
    project_ket0_false, project_ket1_false]
  simp

/-- The two branch vectors retain their original complex and nonunit amplitudes. -/
theorem superposition_outcomes : (Program.observe (0 : Fin 1)).outcomes superposition =
    [trueBranch, falseBranch] := by
  simp [Program.observe, Program.outcomes, project_true, project_false,
    trueBranch_ne_zero, falseBranch_ne_zero]

theorem true_reachable : Program.Evaluates (.observe 0) superposition trueBranch := by
  rw [Program.evaluates_iff_mem_outcomes, superposition_outcomes]
  simp

theorem false_reachable : Program.Evaluates (.observe 0) superposition falseBranch := by
  rw [Program.evaluates_iff_mem_outcomes, superposition_outcomes]
  simp

/-- The amplitude two contributes weight four, rather than a normalized branch weight one. -/
theorem false_weight_four :
    (Program.observe (0 : Fin 1)).denote (Program.pureDensity superposition) zeroBits zeroBits =
      4 := by
  rw [Program.denote_pureDensity, superposition_outcomes]
  norm_num [Program.ensemble, Program.pureDensity, Matrix.vecMulVec, trueBranch, falseBranch,
    ket0, ket1, bits_ne, Ne.symm bits_ne]

/-- The imaginary amplitude retains unit weight in its separate branch. -/
theorem true_weight_one :
    (Program.observe (0 : Fin 1)).denote (Program.pureDensity superposition) oneBits oneBits =
      1 := by
  rw [Program.denote_pureDensity, superposition_outcomes]
  norm_num [Program.ensemble, Program.pureDensity, Matrix.vecMulVec, trueBranch, falseBranch,
    ket0, ket1, bits_ne, Ne.symm bits_ne]

theorem measured_coherence_zero :
    (Program.observe (0 : Fin 1)).denote (Program.pureDensity superposition) zeroBits oneBits =
      0 := by
  rw [Program.denote_pureDensity, superposition_outcomes]
  simp [Program.ensemble, Program.pureDensity, Matrix.vecMulVec, trueBranch, falseBranch,
    ket0, ket1, bits_ne, Ne.symm bits_ne]

private theorem X_on_ket1 :
    (UnitaryProgram.single (0 : Fin 1) Real.pi 0 Real.pi).matrix.val.mulVec ket1 = ket0 := by
  funext x
  have hrest : (fun j : {j : Fin 1 // j ≠ 0} => x j) =
      (fun j : {j : Fin 1 // j ≠ 0} => oneBits j) := by
    funext j
    exact (j.property (Subsingleton.elim _ _)).elim
  have hx : x = zeroBits ↔ x 0 = false := by
    constructor
    · intro h; rw [h]; rfl
    · intro h
      funext q
      have hq : q = (0 : Fin 1) := Subsingleton.elim _ _
      subst q
      exact h
  simp only [UnitaryProgram.matrix, Qubit.U3_X, ket1, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.unitaryAt_apply, hrest, ↓reduceIte, mul_one]
  cases h : x 0 <;> simp [qubitUnitary, Qubit.X, finTwoEquiv, ket0, Pi.single_apply, hx, h, oneBits]

/-- The two measurement histories of reset yield literally equal vectors, counted twice. -/
theorem reset_duplicates : (Program.reset0 (0 : Fin 1)).outcomes (ket0 + ket1) =
    [ket0, ket0] := by
  have ht : (Measurement.projector (0 : Fin 1) true).mulVec (ket0 + ket1) = ket1 := by
    rw [Matrix.mulVec_add, project_ket0_true, project_ket1_true, zero_add]
  have hf : (Measurement.projector (0 : Fin 1) false).mulVec (ket0 + ket1) = ket0 := by
    rw [Matrix.mulVec_add, project_ket0_false, project_ket1_false, add_zero]
  simp only [Program.reset0, Program.outcomes, Program.X, ht, hf,
    ket0_ne_zero, ket1_ne_zero, ↓reduceIte, X_on_ket1]
  rfl

/-- Deduplicating the equal reachable vectors would incorrectly lose half the density weight. -/
theorem reset_duplicate_weight_two :
    (Program.reset0 (0 : Fin 1)).denote (Program.pureDensity (ket0 + ket1)) zeroBits zeroBits =
      2 := by
  rw [Program.denote_pureDensity, reset_duplicates]
  norm_num [Program.ensemble, Program.pureDensity, Matrix.vecMulVec, ket0]

theorem skip_zero : Program.Evaluates (.skip : Program 1) 0 0 := .skip 0

theorem unitary_zero {n : Nat} (u : UnitaryProgram n) :
    Program.Evaluates (.unitary u) 0 0 := by simpa only [Matrix.mulVec_zero] using Program.Evaluates.unitary u 0

theorem measurement_zero_has_no_path (φ : StateVector 1) :
    ¬ Program.Evaluates (.observe 0) 0 φ := Program.not_evaluates_measure_zero _ _ _ _

end SQIRTests.NondeterministicSemantics
