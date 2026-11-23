/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.NotPropagation.Basic
public import VOQC.HadamardReduction.Basic
public import VOQC.RotationMerging.Basic

/-! # The source Nam optimization schedule

The complete schedule is 0,1,3,2,3,1,2,4,3,2: NOT propagation, Hadamard reduction,
two-qubit cancellation, single-qubit cancellation, two-qubit cancellation, Hadamard reduction,
single-qubit cancellation, phase-polynomial merging, two-qubit cancellation, single-qubit
cancellation. The light schedule omits its final merging and cleanup stages, as upstream.
-/

@[expose] public section
namespace VOQC
open SQIR

inductive NamPass where
  | notPropagation | hadamard | single | two | rotations
  deriving DecidableEq,Repr

def NamPass.run {n : Nat} : NamPass → Circuit n → Circuit n
  | .notPropagation => VOQC.notPropagation
  | .hadamard => hadamardReduction
  | .single => cancelSingleQubitGates
  | .two => cancelTwoQubitGates
  | .rotations => mergeRotations

theorem NamPass.correct {n : Nat} (p : NamPass) (c : Circuit n) :
    (p.run c).PhaseEquivalent c := by
  cases p with
  | notPropagation => exact notPropagation_phaseEquivalent c
  | hadamard => exact hadamardReduction_phaseEquivalent c
  | single => exact Circuit.PhaseEquivalent.of_matrix_eq (cancelSingleQubitGates_matrix c)
  | two => exact Circuit.PhaseEquivalent.of_matrix_eq (cancelTwoQubitGates_matrix c)
  | rotations => exact Circuit.PhaseEquivalent.of_matrix_eq (mergeRotations_matrix c)

theorem NamPass.respects {n : Nat} (p : NamPass) (c : Circuit n)
    (edge : Fin n → Fin n → Prop) (h : Respects edge c) : Respects edge (p.run c) := by
  cases p with
  | notPropagation => exact notPropagation_respects edge c h
  | hadamard => exact hadamardReduction_respects edge c h
  | single => exact cancelSingleQubitGates_respects c edge h
  | two => exact cancelTwoQubitGates_respects c edge h
  | rotations => exact mergeRotations_respects c edge h

def runNam {n : Nat} : List NamPass → Circuit n → Circuit n
  | [],c => c
  | p::tail,c => runNam tail (p.run c)

theorem runNam_correct {n : Nat} (passes : List NamPass) (c : Circuit n) :
    (runNam passes c).PhaseEquivalent c := by
  induction passes generalizing c with
  | nil => exact Circuit.PhaseEquivalent.refl c
  | cons p tail ih => exact (ih (p.run c)).trans (p.correct c)

theorem runNam_respects {n : Nat} (passes : List NamPass) (c : Circuit n)
    (edge : Fin n → Fin n → Prop) (h : Respects edge c) : Respects edge (runNam passes c) := by
  induction passes generalizing c with
  | nil => exact h
  | cons p tail ih => exact ih _ (p.respects c edge h)

def namSchedule : List NamPass :=
  [.notPropagation,.hadamard,.two,.single,.two,.hadamard,.single,.rotations,.two,.single]

def namLightSchedule : List NamPass :=
  [.notPropagation,.hadamard,.two,.single,.two,.hadamard,.single]

def optimizeNam {n : Nat} (c : Circuit n) : Circuit n := runNam namSchedule c

def optimizeNamLight {n : Nat} (c : Circuit n) : Circuit n := runNam namLightSchedule c

theorem optimizeNam_phaseEquivalent {n : Nat} (c : Circuit n) :
    (optimizeNam c).PhaseEquivalent c := runNam_correct _ _

theorem optimizeNamLight_phaseEquivalent {n : Nat} (c : Circuit n) :
    (optimizeNamLight c).PhaseEquivalent c := runNam_correct _ _

theorem optimizeNam_channel {n : Nat} (c : Circuit n) : (optimizeNam c).channel = c.channel :=
  (optimizeNam_phaseEquivalent c).channel_eq

theorem optimizeNamLight_channel {n : Nat} (c : Circuit n) : (optimizeNamLight c).channel = c.channel :=
  (optimizeNamLight_phaseEquivalent c).channel_eq

theorem optimizeNam_respects {n : Nat} (c : Circuit n) (edge : Fin n → Fin n → Prop)
    (h : Respects edge c) : Respects edge (optimizeNam c) := runNam_respects _ _ _ h

theorem optimizeNamLight_respects {n : Nat} (c : Circuit n) (edge : Fin n → Fin n → Prop)
    (h : Respects edge c) : Respects edge (optimizeNamLight c) := runNam_respects _ _ _ h

/-- All raw instructions are checked before any optimizing pass runs. -/
def optimizeNamRaw (n : Nat) (c : RawCircuit) : Option RawCircuit :=
  (RawCircuit.check n c).map (fun checked => (optimizeNam checked).erase)

def optimizeNamLightRaw (n : Nat) (c : RawCircuit) : Option RawCircuit :=
  (RawCircuit.check n c).map (fun checked => (optimizeNamLight checked).erase)

theorem optimizeNamRaw_isSome_iff (n : Nat) (c : RawCircuit) :
    (optimizeNamRaw n c).isSome = true ↔ c.WellFormed n := by simp [optimizeNamRaw]

theorem optimizeNamLightRaw_isSome_iff (n : Nat) (c : RawCircuit) :
    (optimizeNamLightRaw n c).isSome = true ↔ c.WellFormed n := by simp [optimizeNamLightRaw]

@[simp] theorem optimizeNamRaw_erase {n : Nat} (c : Circuit n) :
    optimizeNamRaw n c.erase = some (optimizeNam c).erase := by simp [optimizeNamRaw]

@[simp] theorem optimizeNamLightRaw_erase {n : Nat} (c : Circuit n) :
    optimizeNamLightRaw n c.erase = some (optimizeNamLight c).erase := by simp [optimizeNamLightRaw]

end VOQC
