/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.Abstract

/-! # Replacing literal powers by efficient implementations on the valid orbit

Only computational-basis action on the orbit is compared. The Fourier eigenstate
agreement and coherent initial-state equality are derived, so an arithmetic
implementation need not supply a spectral decomposition or a probability oracle.
The orbit may include arbitrary clean workspace in the full physical target.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace SQIR.Shor.Orbit
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Agreement on the orbit basis extends to its proved Fourier eigenstates. -/
theorem action_eq_on_state {r n : Nat} [NeZero r]
    (orbit : ZMod r → Register n) (M L : Matrix (Register n) (Register n) ℂ)
    (h : ∀ i, M.mulVec (Pi.single (orbit i) 1) = L.mulVec (Pi.single (orbit i) 1))
    (j : ZMod r) : M.mulVec (state orbit j) = L.mulVec (state orbit j) := by
  have he : M * inclusion orbit = L * inclusion orbit := by
    ext x i
    have hi := congrFun (h i) x
    simpa [Matrix.mul_apply, inclusion, Matrix.mulVec_single_one, Matrix.col_apply] using hi
  ext x
  change (M * (inclusion orbit * fourier : Matrix (Register n) (ZMod r) ℂ) : Matrix (Register n) (ZMod r) ℂ) x j =
    (L * (inclusion orbit * fourier : Matrix (Register n) (ZMod r) ℂ) : Matrix (Register n) (ZMod r) ℂ) x j
  rw [← Matrix.mul_assoc, he, Matrix.mul_assoc]

end SQIR.Shor.Orbit

namespace SQIR.Shor.OrderFinding
open Examples
set_option backward.isDefEq.respectTransparency false
variable {r n m : Nat} [NeZero r]

/-- Compiler-facing comparison on valid computational inputs only. -/
def AgreesOnOrbitPowers (U : UnitaryProgram n) (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) : Prop :=
  ∀ q i, (W q).matrix.val.mulVec (Pi.single (orbit i) 1) =
    (QPE.powers m U q).matrix.val.mulVec (Pi.single (orbit i) 1)

/-- A direct basis-action contract for the efficient descending controlled powers. -/
def ImplementsOrbitPowers (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) : Prop :=
  ∀ q i, (W q).matrix.val.mulVec (Pi.single (orbit i) 1) =
    Pi.single (orbit (i + (2^(m-1-q.val) : Nat))) 1

omit [NeZero r] in
/-- Repeating a one-step implementation gives the corresponding wrapped orbit shift. -/
theorem repeat_orbit_action (U : UnitaryProgram n) (orbit : ZMod r → Register n)
    (hshift : ShiftsOrbit U orbit) (t : Nat) (i : ZMod r) :
    (U.repeat t).matrix.val.mulVec (Pi.single (orbit i) 1) =
      Pi.single (orbit (i + (t : Nat))) 1 := by
  induction t generalizing i with
  | zero =>
    simp only [UnitaryProgram.repeat, UnitaryProgram.matrix, Matrix.UnitaryGroup.one_val,
      Matrix.one_mulVec, Nat.cast_zero, add_zero]
  | succ t ih =>
    simp only [UnitaryProgram.repeat, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec]
    rw [hshift i, ih]
    have he : (i+1)+(t : ZMod r) = i+((t+1 : Nat) : ZMod r) := by push_cast; ring
    rw [he]

omit [NeZero r] in
/-- Direct modular-power behavior implies agreement with literal powers on the orbit. -/
theorem implementsOrbitPowers_agrees (U : UnitaryProgram n)
    (W : Fin m → UnitaryProgram n) (orbit : ZMod r → Register n)
    (hshift : ShiftsOrbit U orbit) (hW : ImplementsOrbitPowers W orbit) :
    AgreesOnOrbitPowers U W orbit := by
  intro q i
  rw [hW q i, QPE.powers, repeat_orbit_action U orbit hshift]

/-- Replacement on the valid orbit preserves the complete actual QPE output vector.
No injectivity or normalization assumption is needed for this equality. -/
theorem variable_output_eq (U : UnitaryProgram n) (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) (hshift : ShiftsOrbit U orbit)
    (hW : AgreesOnOrbitPowers U W orbit) :
    (QPE.variableCircuit W).matrix.val.mulVec (initial m orbit) =
      (QPE.circuit m U).matrix.val.mulVec (initial m orbit) := by
  have hi : initial m orbit = ZMod.fourierScale r • ∑ j : ZMod r,
      QPE.joint (Pi.single (fun _ => false) 1) (Orbit.state orbit j) := by
    ext a
    have h := congrFun (Orbit.initial_decomposition orbit) ((Register.splitAdd m n a).2)
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h
    simp only [initial, QPE.joint, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← h]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hi, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hU : U.matrix.val.mulVec (Orbit.state orbit j) =
      QFT.turn ((j.val : ℝ)/r) • Orbit.state orbit j := by
    simpa only [Orbit.eigenphase] using Orbit.eigenvector orbit U.matrix.val hshift j
  apply QPE.variable_equivalent U W (Orbit.state orbit j) ((j.val : ℝ)/r) hU
  intro q
  rw [Orbit.action_eq_on_state orbit _ _ (hW q) j]
  exact QPE.powers_eigenvector m U (Orbit.state orbit j) _ hU q

/-- The actual native instruction lists have the same complete output state. -/
theorem native_variable_output_eq (U : UnitaryProgram n) (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) (hshift : ShiftsOrbit U orbit)
    (hW : AgreesOnOrbitPowers U W orbit) :
    (QPE.variableCircuit W).lower.matrix.val.mulVec (initial m orbit) =
      (QPE.circuit m U).lower.matrix.val.mulVec (initial m orbit) := by
  simp only [UnitaryProgram.lower_correct]
  exact variable_output_eq U W orbit hshift hW

/-- Equality of the actual complete Born samplers follows from the vector equality. -/
theorem variableCircuitPMF_eq (U : UnitaryProgram n) (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) (hshift : ShiftsOrbit U orbit)
    (hW : AgreesOnOrbitPowers U W orbit) :
    circuitPMF (QPE.variableCircuit W) (initial m orbit) (initial_normalized m orbit) =
      circuitPMF (QPE.circuit m U) (initial m orbit) (initial_normalized m orbit) := by
  ext x
  simp only [circuitPMF, Born.pmf_apply, UnitaryProgram.lower_correct,
    variable_output_eq U W orbit hshift hW]

/-- Actual partial measurement of the efficient variable-power circuit. -/
def variableEstimatorSampler (W : Fin m → UnitaryProgram n) (orbit : ZMod r → Register n) :
    PMF (Register m) :=
  (circuitPMF (QPE.variableCircuit W) (initial m orbit) (initial_normalized m orbit)).map
    (fun a => ((Register.splitAdd m n) a).1)

/-- The efficient circuit's measured integer uses the same proved bit-order bridge. -/
def variableGridSampler (W : Fin m → UnitaryProgram n) (orbit : ZMod r → Register n) :
    PMF (Fin (2^m)) := (variableEstimatorSampler W orbit).map (Register.toFinBE m)

/-- Every estimator event, not just a chosen success probability, is preserved. -/
theorem variableEstimatorSampler_eq (U : UnitaryProgram n) (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) (hshift : ShiftsOrbit U orbit)
    (hW : AgreesOnOrbitPowers U W orbit) :
    variableEstimatorSampler W orbit = estimatorSampler m U orbit := by
  unfold variableEstimatorSampler estimatorSampler
  rw [variableCircuitPMF_eq U W orbit hshift hW]

/-- The entire finite integer sampler agrees with the already verified order-finding sampler. -/
theorem variableGridSampler_eq (U : UnitaryProgram n) (W : Fin m → UnitaryProgram n)
    (orbit : ZMod r → Register n) (hshift : ShiftsOrbit U orbit)
    (hW : AgreesOnOrbitPowers U W orbit) :
    variableGridSampler W orbit = gridSampler m U orbit := by
  unfold variableGridSampler gridSampler
  rw [variableEstimatorSampler_eq U W orbit hshift hW]

/-- Efficient replacement powers inherit the actual checked postprocessor's bound.
The caller supplies only weak computational-basis implementation contracts. -/
theorem variable_postprocess_default_success {a N : Nat} [NeZero N]
    (horder : r = orderOf (a : ZMod N)) (U : UnitaryProgram n)
    (W : Fin (estimatorWidth N) → UnitaryProgram n) (orbit : ZMod r → Register n)
    (hinj : Function.Injective orbit) (hshift : ShiftsOrbit U orbit)
    (hW : AgreesOnOrbitPowers U W orbit)
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even r) (hneg : a^(r/2) % N ≠ N-1) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      (((variableGridSampler W orbit).map
        (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  rw [variableGridSampler_eq U W orbit hshift hW]
  exact postprocess_default_success horder U orbit hinj hshift hapos hN ha heven hneg

end SQIR.Shor.OrderFinding
