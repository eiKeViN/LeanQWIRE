module

import LeanQWIRE.Examples.DeutschJozsa
import LeanQWIRE.Examples.Share
import LeanQWIRE.Soundness

namespace LeanQWIRETests.DeutschJozsaShare

open LeanQWIRE LeanQWIRE.Examples

def mixedLift : Circuit (.tensor (.tensor .qubit .bit) .unit) .bit :=
  Circuit.liftMany (.tensor .qubit .bit) .unit .bit (fun p => .gate (.new (p.1 ^^ p.2)))

/-- Tensor lifting measures quantum wires and consumes each classical branch label. -/
example (mode : Mode) :
    mixedLift.denote mode (Matrix.single ((true, false), ()) ((true, false), ()) 1)
      true true = 1 := by
  rw [mixedLift, Circuit.liftMany_denote]
  simp [Fintype.sum_prod_type,
    Circuit.denote, Gate.denote, MatrixMap.submatrix, Matrix.single]

example (mode : Mode) :
    mixedLift.denote mode (Matrix.single ((false, false), ()) ((true, true), ()) 1) = 0 := by
  rw [mixedLift, Circuit.liftMany_denote]
  ext i j
  cases i <;> cases j <;>
    simp [Fintype.sum_prod_type,
      Circuit.denote, Gate.denote, MatrixMap.submatrix, Matrix.single]

/-- Coherence between the two codewords survives; sharing does not measure its input. -/
example (mode : Mode) :
    (share 1).denote mode (Matrix.single false true 1) (false, false) (true, true) = 1 := by
  simpa [ghzUniform, ghzLeader, Matrix.single] using
    share_correct 1 mode (Matrix.single false true 1) (false, false) (true, true)

example (mode : Mode) :
    (share 1).denote mode (Matrix.single false true 1) (false, true) (true, true) = 0 := by
  simpa [ghzUniform, ghzLeader] using
    share_correct 1 mode (Matrix.single false true 1) (false, true) (true, true)

/-- The empty-input-register case still executes and discards the supplied oracle target. -/
example (mode : Mode) (ρ : Matrix Unit Unit ℂ) :
    (deutschJozsa 0 (.id _)).denote mode ρ () () = ρ () () := by
  have valid := Circuit.validAncilla_of_assertionFree _
    (deutschJozsa_assertionFree 0 (.id _) trivial)
  cases mode with
  | safe =>
    have h := Circuit.denote_safe_isTracePreserving (deutschJozsa 0 (.id _)) ρ
    change (∑ i : Unit, (deutschJozsa 0 (.id _)).denote .safe ρ i i) = ∑ i : Unit, ρ i i at h
    simpa only [Fintype.sum_unique] using h
  | asserted =>
    have h := valid.isTracePreserving ρ
    change (∑ i : Unit, (deutschJozsa 0 (.id _)).denote .asserted ρ i i) = ∑ i : Unit, ρ i i at h
    simpa only [Fintype.sum_unique] using h

end LeanQWIRETests.DeutschJozsaShare
