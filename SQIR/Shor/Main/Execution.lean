/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Main.ClassicalBody

/-! # Checked measurements at the external runner boundary

The runner supplies a base and a measured estimator integer. Bounds are checked
before invoking the same executable postprocessor as the verified sampler. An
incorrect external sampler can affect success frequency, but cannot make this
interface report a false factor. Born conformance and fresh randomness are the
external execution contract; they are not assumptions of output soundness.
-/

@[expose] public section
namespace SQIR.Shor.Execution

/-- A raw execution receipt, retaining the chosen base and measured integer. -/
structure Measurement where
  base : Nat
  sample : Nat
  deriving DecidableEq, Repr

/-- Reject out-of-range data before applying the actual gcd/continued-fraction consumer. -/
def process (N m : Nat) (r : Measurement) : Option Nat :=
  if 0 < r.base ∧ r.base < N ∧ r.sample < 2^m then
    processBase r.base N m r.sample
  else none

theorem process_of_bounds {N m : Nat} (r : Measurement)
    (ha : 0 < r.base) (haN : r.base < N) (hy : r.sample < 2^m) :
    process N m r = processBase r.base N m r.sample := by
  simp [process, ha, haN, hy]

/-- All reported factors are proper, independently of the runner's correctness. -/
theorem process_sound {N m d : Nat} {r : Measurement} (h : process N m r = some d) :
    ProperFactor N d := by
  unfold process at h
  split at h
  · rename_i hr
    exact processBase_sound hr.1 hr.2.1 h
  · cases h

/-- Consume supplied independent run receipts in order and retain the first checked factor. -/
def runMeasured (N m : Nat) : List Measurement → Option Nat
  | [] => none
  | r :: rs => (process N m r).orElse (fun _ => runMeasured N m rs)

/-- Invalid receipts and unlucky quantum outcomes never weaken the factor contract. -/
theorem runMeasured_sound {N m d : Nat} (rs : List Measurement)
    (h : runMeasured N m rs = some d) : ProperFactor N d := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    unfold runMeasured at h
    cases hp : process N m r with
    | none => simp only [hp, Option.orElse] at h; exact ih h
    | some e =>
      simp only [hp, Option.orElse] at h
      cases h
      exact process_sound hp

noncomputable section
open scoped Classical

/-- The mathematical distribution of the same raw receipts, with actual source ranges. -/
def receiptPMF {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) : PMF Measurement :=
  (baseSampler N hN).bind (fun i => (samples i).map
    (fun y => (⟨baseValue i,y.val⟩ : Measurement)))

/-- Bounds checking does not change the already verified mathematical sampler. -/
theorem receipt_process_law {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) :
    (receiptPMF hN m samples).map (process N m) = classicalBody hN m samples := by
  rw [receiptPMF, PMF.map_bind]
  unfold classicalBody sampleAndPostprocess
  congr 1
  funext i
  rw [PMF.map_comp]
  congr 1
  funext y
  exact process_of_bounds ⟨baseValue i,y.val⟩ (baseValue_pos i) (baseValue_lt i) y.isLt

/-- Fresh independent receipts give exactly the existing verified first-success law. -/
theorem receipt_retry_law {N : Nat} (hN : 1 < N) (m : Nat)
    (samples : Fin (N-1) → PMF (Fin (2^m))) (k : Nat) :
    PMF.firstSuccess ((receiptPMF hN m samples).map (process N m)) k =
      PMF.firstSuccess (classicalBody hN m samples) k := by
  rw [receipt_process_law]

end
end SQIR.Shor.Execution
