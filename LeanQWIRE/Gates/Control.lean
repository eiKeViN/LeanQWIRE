/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Gates.Basic
public import ForPhyslib.QuantumInfo.States.Pure.Qubit

/-! # Phase, quantum control and classical control

Quantum control retains off-diagonal control coherences. Classical control uses dynamic lifting,
recreates the selected classical label and sums the unnormalized branch outputs.
-/

@[expose] public section

namespace LeanQWIRE.Gates

/-- Measure in the computational basis and retain the result as a qubit. -/
def measQ : Circuit .qubit .qubit :=
  .seq (.gate .measure)
    (.seq (.relabel (.symm (.unitRight .bit)))
      (.lift (.gate (.init false)) (.gate (.init true))))

theorem measQ_assertionFree : measQ.AssertionFree := by trivial

/-- Measurement followed by re-preparation is the nonselective computational-basis channel. -/
theorem measQ_denote (mode : Mode) :
    measQ.denote mode = (MatrixMap.measureBasis : MatrixMap Bool Bool ℂ) := by
  ext ρ i j
  cases i <;> cases j <;>
    simp [measQ, Circuit.denote, Gate.denote, WireIso.basis, MatrixMap.measureBasis,
      MatrixMap.submatrix]

/-- Arbitrary phase with the convention `diag(1, exp(i θ))`. -/
noncomputable def phase (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  fromQubit (Qubit.phase θ)

@[simp] theorem phase_false_false (θ : ℝ) : (phase θ).val false false = 1 := rfl
@[simp] theorem phase_false_true (θ : ℝ) : (phase θ).val false true = 0 := rfl
@[simp] theorem phase_true_false (θ : ℝ) : (phase θ).val true false = 0 := rfl
@[simp] theorem phase_true_true (θ : ℝ) :
    (phase θ).val true true = Complex.exp ((θ : ℂ) * Complex.I) := rfl

@[simp] theorem phase_zero : phase 0 = 1 := by
  rw [phase, Qubit.phase_zero, fromQubit_one]

theorem phase_add (θ φ : ℝ) : phase (θ + φ) = phase θ * phase φ := by
  rw [phase, Qubit.phase_add, fromQubit_mul]
  rfl

/-- Negating the phase angle implements the inverse unitary. -/
theorem phase_neg (θ : ℝ) : phase (-θ) = (phase θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← phase_add, neg_add_cancel, phase_zero]

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Physlib's controlled unitary, transported to the Boolean control basis. -/
def controlled (U : Matrix.unitaryGroup A ℂ) : Matrix.unitaryGroup (Bool × A) ℂ :=
  Qubit.booleanControllize U

@[simp] theorem controlled_false_false (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (controlled U).val (false, i) (false, j) = (1 : Matrix A A ℂ) i j := rfl

@[simp] theorem controlled_false_true (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (controlled U).val (false, i) (true, j) = 0 := rfl

@[simp] theorem controlled_true_false (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (controlled U).val (true, i) (false, j) = 0 := rfl

@[simp] theorem controlled_true_true (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    (controlled U).val (true, i) (true, j) = U.val i j := rfl

/-- Quantum control distributes over sequential unitary multiplication. -/
theorem controlled_mul (U V : Matrix.unitaryGroup A ℂ) :
    controlled (U * V) = controlled U * controlled V :=
  Qubit.booleanControllize_mul U V

@[simp] theorem controlled_one : controlled (1 : Matrix.unitaryGroup A ℂ) = 1 :=
  Qubit.booleanControllize_one

/-- A quantum-controlled unitary on an arbitrary purely quantum target block. -/
def controlledCircuit {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup w.Basis ℂ) : Circuit (.tensor .qubit w) (.tensor .qubit w) :=
  .gate (.unitary ⟨trivial, hw⟩ (controlled U))

theorem controlledCircuit_assertionFree {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup w.Basis ℂ) : (controlledCircuit hw U).AssertionFree := by trivial

/-- Quantum control uses unitary conjugation on the whole correlated input. -/
theorem controlledCircuit_denote {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup w.Basis ℂ) (mode : Mode) :
    (controlledCircuit hw U).denote mode = MatrixMap.conj (controlled U).val := rfl

/-- The zero-control diagonal block is retained exactly. -/
theorem controlledCircuit_denote_false_false {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup w.Basis ℂ) (mode : Mode)
    (ρ : Matrix (Bool × w.Basis) (Bool × w.Basis) ℂ) (i j : w.Basis) :
    (controlledCircuit hw U).denote mode ρ (false, i) (false, j) =
      ρ (false, i) (false, j) := by
  simp [controlledCircuit_denote, MatrixMap.conj, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply]

/-- The one-control diagonal block is conjugated by the target unitary. -/
theorem controlledCircuit_denote_true_true {w : Wire} (hw : w.IsQuantum)
    (U : Matrix.unitaryGroup w.Basis ℂ) (mode : Mode)
    (ρ : Matrix (Bool × w.Basis) (Bool × w.Basis) ℂ) (i j : w.Basis) :
    (controlledCircuit hw U).denote mode ρ (true, i) (true, j) =
      MatrixMap.conj U.val (ρ.submatrix (fun x => (true, x)) (fun x => (true, x))) i j := by
  simp [controlledCircuit_denote, MatrixMap.conj, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply]

/-- Dynamic classical control recreates the selected classical bit beside the branch result. -/
def classicalControl {a b : Wire} (zero one : Circuit a b) :
    Circuit (.tensor .bit a) (.tensor .bit b) :=
  .lift
    (.seq (.relabel (.symm (.unitLeft a))) (.par (.gate (.new false)) zero))
    (.seq (.relabel (.symm (.unitLeft a))) (.par (.gate (.new true)) one))

theorem classicalControl_assertionFree {a b : Wire} (zero one : Circuit a b)
    (hzero : zero.AssertionFree) (hone : one.AssertionFree) :
    (classicalControl zero one).AssertionFree := by
  exact ⟨⟨trivial, trivial, hzero⟩, ⟨trivial, trivial, hone⟩⟩

/-- Retained classical control selects each diagonal input block and restores its control label. -/
theorem classicalControl_denote {a b : Wire} (zero one : Circuit a b) (mode : Mode) :
    (classicalControl zero one).denote mode =
      (((MatrixMap.prepareBasis false).kron (zero.denote mode)).comp
        (MatrixMap.submatrix ℂ (fun x : Unit × a.Basis => (false, x.2)))) +
      (((MatrixMap.prepareBasis true).kron (one.denote mode)).comp
        (MatrixMap.submatrix ℂ (fun x : Unit × a.Basis => (true, x.2)))) := by
  simp only [classicalControl, Circuit.denote, Gate.denote, LinearMap.comp_assoc,
    MatrixMap.submatrix_comp]
  rfl

end LeanQWIRE.Gates
