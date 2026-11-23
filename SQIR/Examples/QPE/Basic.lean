/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.State
public import SQIR.Examples.QPE.Powers

/-! # Exact quantum phase estimation with real controlled-power instructions

Counterpart of the QPE results in `examples/examples/QPE.v` at inQWIRE/SQIR
revision `134fb942265091baa3e3972f78f72da41827351f`. The k estimator wires precede
the n target wires. Eigenphases are measured in full turns, and estimator assignments
have explicitly big-endian integer value. No normalization is needed for vector equalities.
-/

@[expose] public section
namespace SQIR.Examples.QPE
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Actual H layers, supplied controlled powers, and the inverse physical Fourier circuit. -/
noncomputable def variableCircuit {k n : Nat} (W : Fin k → UnitaryProgram n) : UnitaryProgram (k+n) :=
  .seq ((BernsteinVazirani.hadamards k).par (.skip n))
    (.seq (variablePowers W) ((QFT.inverse k).par (.skip n)))

/-- The source QPE uses literal repeated target programs for its controlled powers. -/
noncomputable def circuit {n : Nat} (k : Nat) (U : UnitaryProgram n) : UnitaryProgram (k+n) :=
  variableCircuit (powers k U)

/-- The actual controlled-power sequence produces the complete Fourier phase state. -/
theorem kickback_state {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ) :
    (variablePowers W).matrix.val.mulVec (joint (fun _ => QFT.root^k) ψ) =
      joint (phaseState k θ) ψ := by
  funext a
  obtain ⟨⟨x,y⟩,rfl⟩ := (Register.splitAdd k n).symm.surjective a
  have hj : joint (fun _ : Register k => QFT.root^k) ψ =
      productState (fun _ => QFT.root^k) ψ := rfl
  rw [hj, variablePowers_phase_action W ψ θ hW]
  simp only [joint, phaseState, Equiv.apply_symm_apply]

private theorem seq_action {n : Nat} (p q : UnitaryProgram n) (v : Register n → ℂ) :
    (p.seq q).matrix.val.mulVec v = q.matrix.val.mulVec (p.matrix.val.mulVec v) := by
  change (q.matrix.val * p.matrix.val).mulVec v = _
  rw [← Matrix.mulVec_mulVec]

/-- Exact amplitudes for any eigenphase, including those not representable with k bits. -/
theorem variable_semantics {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ) :
    (variableCircuit W).matrix.val.mulVec (joint (Pi.single (fun _ => false) 1) ψ) =
      joint ((QFT.inverse k).matrix.val.mulVec (phaseState k θ)) ψ := by
  rw [variableCircuit, seq_action, estimator_joint, hadamards_zero, seq_action,
    kickback_state W ψ θ hW, estimator_joint]

/-- Exact finite-binary QPE recovery retains the arbitrary target eigenvector unchanged. -/
theorem variable_correct_exact {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (z : Register k)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ =
      QFT.turn (((QFT.value z : ℝ) / 2^k) * 2^(k-1-q.val)) • ψ) :
    (variableCircuit W).matrix.val.mulVec (joint (Pi.single (fun _ => false) 1) ψ) =
      joint (Pi.single z 1) ψ := by
  rw [variable_semantics W ψ _ hW, inverse_phase_exact]

/-- Source's exact-eigenphase theorem for genuine powers of a single target circuit. -/
theorem correct_exact {n : Nat} (k : Nat) (U : UnitaryProgram n)
    (ψ : Register n → ℂ) (z : Register k)
    (hU : U.matrix.val.mulVec ψ = QFT.turn ((QFT.value z : ℝ) / 2^k) • ψ) :
    (circuit k U).matrix.val.mulVec (joint (Pi.single (fun _ => false) 1) ψ) =
      joint (Pi.single z 1) ψ :=
  variable_correct_exact (powers k U) ψ z (powers_eigenvector k U ψ _ hU)

/-- Replacement powers need agree only on the supplied eigenvector, as in the source. -/
theorem variable_equivalent {k n : Nat} (U : UnitaryProgram n)
    (W : Fin k → UnitaryProgram n) (ψ : Register n → ℂ) (θ : ℝ)
    (hU : U.matrix.val.mulVec ψ = QFT.turn θ • ψ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ) :
    (variableCircuit W).matrix.val.mulVec (joint (Pi.single (fun _ => false) 1) ψ) =
      (circuit k U).matrix.val.mulVec (joint (Pi.single (fun _ => false) 1) ψ) := by
  rw [variable_semantics W ψ θ hW]
  symm
  exact variable_semantics (powers k U) ψ θ (powers_eigenvector k U ψ θ hU)

/-- Correctness concerns the actual U3/CNOT list emitted after all structural operations. -/
theorem native_correct_exact {n : Nat} (k : Nat) (U : UnitaryProgram n)
    (ψ : Register n → ℂ) (z : Register k)
    (hU : U.matrix.val.mulVec ψ = QFT.turn ((QFT.value z : ℝ) / 2^k) • ψ) :
    (circuit k U).lower.matrix.val.mulVec (joint (Pi.single (fun _ => false) 1) ψ) =
      joint (Pi.single z 1) ψ := by
  rw [UnitaryProgram.lower_correct]
  exact correct_exact k U ψ z hU

/-- Probability of the estimator assignment, summing every target coordinate. -/
noncomputable def outcomeProbability {k n : Nat} (v : Register (k+n) → ℂ)
    (z : Register k) : ℝ :=
  ∑ y : Register n, Complex.normSq (v ((Register.splitAdd k n).symm (z,y)))

/-- A normalized eigenvector gives probability one of observing its exact binary phase. -/
theorem correct_probability {n : Nat} (k : Nat) (U : UnitaryProgram n)
    (ψ : Register n → ℂ) (z : Register k)
    (hU : U.matrix.val.mulVec ψ = QFT.turn ((QFT.value z : ℝ) / 2^k) • ψ)
    (hψ : ∑ y, Complex.normSq (ψ y) = 1) :
    outcomeProbability ((circuit k U).matrix.val.mulVec
      (joint (Pi.single (fun _ => false) 1) ψ)) z = 1 := by
  rw [correct_exact k U ψ z hU]
  simpa [outcomeProbability, joint] using hψ

end SQIR.Examples.QPE
