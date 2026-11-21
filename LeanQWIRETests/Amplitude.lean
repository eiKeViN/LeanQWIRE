/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Amplitude
import Lean.Util.CollectAxioms

/-! # Rectangular amplitude regression cases -/

@[expose] public section

open scoped Matrix

namespace LeanQWIRETests

open LeanQWIRE

/-- Postselect the first of two qubits and retain the complete second-qubit matrix. -/
def postselectFirst (b : Bool) : AmplitudeCircuit (.tensor .qubit .qubit) .qubit :=
  .seq (.par (.assert b) (.id .qubit)) (.relabel (.unitLeft .qubit))

set_option maxRecDepth 1000 in
/-- Rectangular lowering retains off-diagonal entries and arbitrary input scaling. -/
theorem rectangular_postselection (b : Bool) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool) :
    (postselectFirst b).lower.denote .asserted ρ i j = ρ (b, i) (b, j) := by
  simp only [postselectFirst, AmplitudeCircuit.lower, Circuit.denote, Gate.denote]
  rw [MatrixMap.submatrix_kron_id]
  rfl

/-- A mismatched effect gives a zero amplitude operator rather than a normalized state. -/
theorem amplitude_wrong_cleanup :
    (AmplitudeCircuit.seq (.init false) (.assert true)).amplitude =
      (0 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  simp [AmplitudeCircuit.amplitude, Matrix.mul_apply, Matrix.single,
    Matrix.conjTranspose_apply]

theorem amplitude_wrong_cleanup_denote :
    (AmplitudeCircuit.seq (.init false) (.assert true)).lower.denote .asserted = 0 := by
  rw [AmplitudeCircuit.lower_denote, amplitude_wrong_cleanup]
  ext ρ i j
  simp [MatrixMap.conj]

end LeanQWIRETests

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``MatrixMap.submatrix_eq_conj,
      ``LeanQWIRE.AmplitudeCircuit.lower_denote,
      ``LeanQWIRE.AmplitudeCircuit.amplitude_dagger,
      ``LeanQWIRE.AmplitudeCircuit.dagger_lower_denote,
      ``LeanQWIRETests.rectangular_postselection,
      ``LeanQWIRETests.amplitude_wrong_cleanup_denote] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"{n}: {axioms}"
