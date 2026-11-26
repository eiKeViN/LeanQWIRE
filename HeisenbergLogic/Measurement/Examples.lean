/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Measurement.Logic

/-! # Bell measurement and classical feedforward clients

These clients use the actual measured-program semantics. Bell amplitudes are deliberately
unnormalized: projection retains their scale and impossible branches remain explicit zeros.
The reset program measures and applies X precisely on the negative-Z result.
-/

@[expose] public section

namespace HeisenbergLogic.Measurement.Examples

open Stabilizer

/-- Measure a wire and use its stored Z sign to reset it to computational value zero. -/
def reset {n : Nat} (q : Fin n) (destination : Nat) : Program n :=
  .seq (.measure q destination) (.ite (.reg destination false) [.x q] [])

/-- Measure the two Bell coordinates into two chosen classical destinations. -/
def bellMeasurements (first second : Nat) : Program 2 :=
  .seq (.measure 0 first) (.measure 1 second)

/-- Repeated measurement keeps all four paths, including the two impossible paths. -/
def repeatedMeasurement (destination : Nat) : Program 1 :=
  .seq (.measure 0 destination) (.measure 0 destination)

/-- The unnormalized Bell vector |00⟩ + |11⟩. -/
def bellVector : SQIR.Register 2 → ℂ := fun x => if x 0 = x 1 then 1 else 0

/-- A two-wire computational basis vector, with coordinate zero listed first. -/
def basisPair (a b : Bool) : SQIR.Register 2 → ℂ :=
  fun x => if x 0 = a ∧ x 1 = b then 1 else 0

/-- Bell's two exact phase-aware generator constraints. -/
def bellRows : Tableau 2 2 := ![⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩]

/-- The actual first-wire measurement drops XX and retains the correlated ZZ constraint. -/
theorem bell_update (outcome : Bool) :
    update (0 : Fin 2) outcome bellRows =
      [resultRow 0 outcome, ⟨0, ![.z, .z]⟩] := by
  cases outcome <;> apply PhasedPauli.rows_eq_of_codes_eq <;> decide +kernel

/-- The general measurement rule supplies a concrete Bell-generator Hoare judgment. -/
theorem bell_measurement_rule (destination : Nat) :
    MTriple (.measure (0 : Fin 2) destination)
      [generatorAssertion .truth bellRows]
      (measurementPost .truth 0 destination bellRows) :=
  MTriple.measure .truth 0 destination bellRows (by simp [ClassicalPred.support])

/-- Sequential actual projections preserve the Bell correlation, without normalization. -/
theorem bell_measure_vector (store : Store) (first second : Nat) (a b : Bool) :
    (((CQState.mk store bellVector).measure (0 : Fin 2) first a).measure 1 second b).vector =
      if a = b then basisPair (!a) (!b) else 0 := by
  funext x
  change (SQIR.Measurement.projector (1 : Fin 2) (!b)).mulVec
    ((SQIR.Measurement.projector 0 (!a)).mulVec bellVector) x = _
  simp only [SQIR.Measurement.projector_mulVec]
  cases a <;> cases b <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [bellVector, basisPair, h0, h1]

/-- Opposite reported signs are retained as zero vectors by actual Bell measurement. -/
theorem bell_opposite_results_zero (store : Store) (first second : Nat) (a b : Bool)
    (hab : a ≠ b) :
    (((CQState.mk store bellVector).measure (0 : Fin 2) first a).measure 1 second b).vector = 0 := by
  simp only [bell_measure_vector, hab, ↓reduceIte]

/-- The complete Bell run retains exactly four branches in true-first source order. -/
theorem bell_run (store : Store) (first second : Nat) :
    (bellMeasurements first second).runState ⟨store, bellVector⟩ =
      [((CQState.mk store bellVector).measure 0 first true).measure 1 second true,
       ((CQState.mk store bellVector).measure 0 first true).measure 1 second false,
       ((CQState.mk store bellVector).measure 0 first false).measure 1 second true,
       ((CQState.mk store bellVector).measure 0 first false).measure 1 second false] := by
  rfl

/-- The two impossible Bell branches are still present in the computed path list. -/
theorem bell_trace_branch_count (store : Store) (first second : Nat) :
    ((bellMeasurements first second).trace store).length = 4 := rfl

/-- Measurement resets the written bit even when that bit was already present. -/
theorem measurement_overwrites (store : Store) (old result : Bool) (q : Fin n)
    (destination : Nat) (ψ : SQIR.Register n → ℂ) :
    ((CQState.mk (store.write destination old) ψ).measure q destination result).store destination =
      some result := by simp

/-- The actual measured-and-controlled run has one retained branch for each source result. -/
theorem reset_run {n : Nat} (q : Fin n) (destination : Nat) (s : CQState n) :
    (reset q destination).runState s =
      [(s.measure q destination true).applyUnitary [],
       (s.measure q destination false).applyUnitary [.x q]] := by
  simp [reset, Program.runState_seq, Program.runState_measure, Program.runState_ite,
    ClassicalPred.eval, List.flatMap_cons]

/-- Every actual reset output satisfies +Z, including impossible and entangled input branches. -/
theorem reset_satisfies {n : Nat} (q : Fin n) (destination : Nat) (s t : CQState n)
    (ht : t ∈ (reset q destination).runState s) :
    Satisfies (resultRow q true).matrix t.vector := by
  rw [reset_run] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · simpa [CQState.applyUnitary, CQState.measure, project] using
      resultRow_satisfies q true s.vector
  · exact reset_zero_satisfies q s.vector

/-- A closed reset Hoare judgment discharges the measurement and classical feedback premises. -/
theorem reset_rule {n : Nat} (q : Fin n) (destination : Nat) :
    MTriple (reset q destination) [⟨.truth, []⟩]
      [⟨.truth, [(resultRow q true).matrix]⟩] := by
  intro s _ t ht
  apply (holds_singleton _ _).mpr
  refine Or.inr ⟨rfl, ?_⟩
  intro A hA
  simp only [List.mem_singleton] at hA
  subst A
  exact reset_satisfies q destination s t ht

end HeisenbergLogic.Measurement.Examples
