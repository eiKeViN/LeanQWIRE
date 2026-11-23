/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.DensitySem.Program

/-! # Density regressions preserving spectator coherence and branch weight -/

@[expose] public section
namespace SQIRTests.DensitySemantics
open SQIR

/-- Explicit two-position registers, independent of the evaluator. -/
def bits2 (a b : Bool) : Register 2 := fun q => if q = 0 then a else b

@[simp] theorem update_bits2_0 (a b v : Bool) :
    Function.update (bits2 a b) (0 : Fin 2) v = bits2 v b := by
  funext q
  fin_cases q <;> simp [bits2]

private theorem bits2_ne_first (a b c d : Bool) (hac : a ≠ c) : bits2 a b ≠ bits2 c d := by
  intro he
  have h := congrFun he (0 : Fin 2)
  exact hac (by simpa [bits2] using h)

/-- Measurement retains an imaginary coherence entirely within one measured-bit block. -/
theorem spectator_coherence_survives :
    (Program.observe (0 : Fin 2)).denote
      (Matrix.single (bits2 false false) (bits2 false true) Complex.I)
      (bits2 false false) (bits2 false true) = Complex.I := by
  simp [Program.denote_observe, Measurement.measure_apply, bits2]

/-- Measuring the differing spectator coordinate removes exactly that coherence. -/
theorem crossing_coherence_removed :
    (Program.observe (1 : Fin 2)).denote
      (Matrix.single (bits2 false false) (bits2 false true) Complex.I)
      (bits2 false false) (bits2 false true) = 0 := by
  simp [Program.denote_observe, Measurement.measure_apply, bits2]

/-- Reset moves both coherent matrix indices while retaining the untouched register's phase. -/
theorem reset0_keeps_spectator_coherence :
    (Program.reset0 (0 : Fin 2)).denote
      (Matrix.single (bits2 true false) (bits2 true true) Complex.I)
      (bits2 false false) (bits2 false true) = Complex.I := by
  rw [Program.denote_reset0_apply]
  have hne : bits2 true false ≠ bits2 false false := bits2_ne_first _ _ _ _ (by decide)
  simp [bits2, update_bits2_0, hne]

/-- No outcome is internally normalized: unequal branch weights are added unchanged. -/
def weighted : Matrix (Register 1) (Register 1) ℂ := fun a b =>
  if a 0 = b 0 then if a 0 then 3 else 5 else if a 0 then -Complex.I else Complex.I

/-- The source constructor's true-first ordering sends both branches to one, with total weight 8. -/
theorem true_first_branch_order :
    (Program.measure (0 : Fin 1) .skip (Program.X 0)).denote weighted
      (fun _ => true) (fun _ => true) = 8 := by
  change (Program.reset1 (0 : Fin 1)).denote weighted _ _ = _
  rw [Program.denote_reset1_apply]
  norm_num [weighted]

/-- The unnormalized mixed input's trace is preserved by the whole general program. -/
example :
    ((Program.reset0 (0 : Fin 1)).denote weighted).trace = weighted.trace :=
  Program.denote_isTracePreserving _ weighted

end SQIRTests.DensitySemantics
