/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Wiesner.Measured

/-! # Arbitrary-width encoding regressions -/
@[expose] public section
namespace SQIRTests.Wiesner
open SQIR SQIR.Examples.Wiesner

/-- Two of the three bases disagree, so recovering the entire string has probability 1/4. -/
theorem two_mismatches :
    Complex.normSq ((circuit 3 ![true,false,true] ![true,false,true] ![false,false,false]).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) ![true,false,true]) = 1/4 := by
  rw [correct_probability]
  norm_num [mismatchCount, Fin.sum_univ_succ]

/-- Equal bases restore a nonconstant data string exactly. -/
theorem matching_bases :
    (circuit 3 ![true,false,true] ![true,false,true] ![true,false,true]).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) = Pi.single ![true,false,true] 1 := same_basis _ _ _

/-- The zero-width boundary is normalized and needs no nonempty-register premise. -/
theorem empty_probability :
    Complex.normSq ((circuit 0 Fin.elim0 Fin.elim0 Fin.elim0).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) Fin.elim0) = 1 := by
  simpa [mismatchCount] using correct_probability 0 Fin.elim0 Fin.elim0 Fin.elim0

/-- The actual final measurements implement the same whole-string probability. -/
theorem measured_two_mismatches :
    (measured 3 ![true,false,true] ![true,false,true] ![false,false,false]).denote
      (Program.pureDensity (Pi.single (fun _ => false) 1)) ![true,false,true] ![true,false,true] =
        (1/4 : ℂ) := by
  rw [measured_probability]
  norm_num [mismatchCount, Fin.sum_univ_succ]

/-- Measuring the final register removes cross-outcome coherence. -/
theorem measured_off_diagonal :
    (measured 1 ![false] ![true] ![false]).denote
      (Program.pureDensity (Pi.single (fun _ => false) 1)) ![false] ![true] = 0 := by
  rw [measured_output]
  simp [funext_iff]

end SQIRTests.Wiesner
