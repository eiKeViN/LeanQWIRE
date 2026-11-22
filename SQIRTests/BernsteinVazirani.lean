/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.BernsteinVazirani

/-! # Actual oracle words, width-zero behavior and secret recovery regressions -/

namespace SQIRTests.BernsteinVazirani
open SQIR SQIR.Examples.BernsteinVazirani

def secret : Register 3 := ![true, false, true]

/-- The oracle emits only the two intended local gates. -/
example : oracle secret = [.z 0, .z 2] := by decide

example : innerExponent secret ![true, true, false] = 1 := by decide
example : innerExponent secret ![true, true, true] = 2 := by decide

/-- The actual native implementation recovers a noncontiguous three-bit secret. -/
example : (circuit (oracle secret).toProgram).lower.matrix.val.mulVec
    (Pi.single (fun _ => false) 1) = Pi.single secret 1 :=
  native_correct (oracle_spec secret)

example : Complex.normSq ((circuit (oracle secret).toProgram).matrix.val.mulVec
    (Pi.single (fun _ => false) 1) secret) = 1 :=
  correct_probability (oracle_spec secret)

/-- A wrong answer has exactly zero amplitude. -/
example : (circuit (oracle secret).toProgram).matrix.val ![false, false, false]
    (fun _ => false) = 0 := by
  rw [correct_amplitude (oracle_spec secret)]
  have hne : ![false, false, false] ≠ secret := by
    intro h
    have := congrFun h 0
    simp [secret] at this
  simp [hne]

/-- Both values of a one-bit secret are covered, including the empty oracle. -/
example (b : Bool) : (circuit (oracle (fun _ : Fin 1 => b)).toProgram).matrix.val.mulVec
    (Pi.single (fun _ => false) 1) = Pi.single (fun _ => b) 1 :=
  correct (oracle_spec _)

/-- No positive-width hypothesis is needed. -/
example : (circuit (oracle (fun q : Fin 0 => q.elim0)).toProgram).lower.matrix.val.mulVec
    (Pi.single (fun _ => false) 1) = Pi.single (fun q => q.elim0) 1 :=
  native_correct (oracle_spec _)

end SQIRTests.BernsteinVazirani
