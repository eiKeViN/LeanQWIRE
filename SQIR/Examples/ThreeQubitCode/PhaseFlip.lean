/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.GateIdentities
public import SQIR.UnitaryOps.ProjectorEquations
public import SQIR.Equivalences.PhaseConjugation
public import SQIR.Examples.ThreeQubitCode.Basic

/-! # The three-qubit phase-flip code's exact change-of-basis identity

The physical H/Z/X gates below use the same five-wire register as SQIR's
`examples/error-correction/ThreeQubitCode.v` at revision
`134fb942265091baa3e3972f78f72da41827351f`.
-/

@[expose] public section
namespace SQIR.Examples.ThreeQubitCode.PhaseFlip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Change basis on the three data wires; syndrome wires 3 and 4 are untouched. -/
def basisChange : Circuit 5 := [.h 0, .h 1, .h 2]

private theorem disjoint_commute (q r : Fin 5) (h : q ≠ r)
    (g k : Gate 5) (hg : g.support = {q}) (hk : k.support = {r}) :
    Commute g.matrix k.matrix := by
  apply Gate.matrix_commute
  simp [hg, hk, h]

private theorem h_commute (q r : Fin 5) (h : q ≠ r) :
    Commute (Gate.h q).matrix (Gate.h r).matrix :=
  disjoint_commute q r h _ _ rfl rfl

private theorem hx_commute (q r : Fin 5) (h : q ≠ r) :
    Commute (Gate.h q).matrix (Gate.x r).matrix :=
  disjoint_commute q r h _ _ rfl rfl

private theorem hz_commute (q r : Fin 5) (h : q ≠ r) :
    Commute (Gate.h q).matrix (Gate.z r).matrix :=
  disjoint_commute q r h _ _ rfl rfl

private theorem hz_same (q : Fin 5) :
    (Gate.h q).matrix * (Gate.z q).matrix =
      (Gate.x q).matrix * (Gate.h q).matrix := by
  simp only [Gate.matrix, ← Matrix.unitaryAt_mul, ← qubitUnitary_mul,
    Qubit.H_mul_Z_eq_X_mul_H]

/-- All three actual Hadamards cancel when the basis is changed twice. -/
theorem basisChange_sq : basisChange.matrix * basisChange.matrix = 1 := by
  have h21 := h_commute 2 1 (by decide)
  have h20 := h_commute 2 0 (by decide)
  have h10 := h_commute 1 0 (by decide)
  have hprod := ((h20.mul_left h10).mul_pow 2)
  have hh (q : Fin 5) : (Gate.h q).matrix ^ 2 = 1 := by
    simpa only [pow_two] using Gate.matrix_mul_self (Gate.h q) rfl
  simp only [h21.mul_pow 2, hh, one_mul] at hprod
  simpa only [basisChange, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    pow_two] using hprod

/-- Conjugation by the three physical Hadamards turns each data Z into its matching X. -/
theorem basisChange_z (q : Fin 3) :
    basisChange.matrix * (Gate.z q.castSucc.castSucc).matrix * basisChange.matrix =
      (Gate.x q.castSucc.castSucc).matrix := by
  have hmove : basisChange.matrix * (Gate.z q.castSucc.castSucc).matrix =
      (Gate.x q.castSucc.castSucc).matrix * basisChange.matrix := by
    simp only [basisChange, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    fin_cases q
    · change ((Gate.h 2).matrix * (Gate.h 1).matrix * (Gate.h 0).matrix) *
        (Gate.z 0).matrix = (Gate.x 0).matrix *
          ((Gate.h 2).matrix * (Gate.h 1).matrix * (Gate.h 0).matrix)
      rw [mul_assoc, hz_same, ← mul_assoc, (hx_commute 2 0 (by decide)).mul_left
        (hx_commute 1 0 (by decide)) |>.eq]
      simp only [mul_assoc]
    · change ((Gate.h 2).matrix * (Gate.h 1).matrix * (Gate.h 0).matrix) *
        (Gate.z 1).matrix = (Gate.x 1).matrix *
          ((Gate.h 2).matrix * (Gate.h 1).matrix * (Gate.h 0).matrix)
      rw [mul_assoc, (hz_commute 0 1 (by decide)).eq, ← mul_assoc,
        mul_assoc (Gate.h 2).matrix, hz_same, ← mul_assoc,
        (hx_commute 2 1 (by decide)).eq]
      simp only [mul_assoc]
    · change ((Gate.h 2).matrix * (Gate.h 1).matrix * (Gate.h 0).matrix) *
        (Gate.z 2).matrix = (Gate.x 2).matrix *
          ((Gate.h 2).matrix * (Gate.h 1).matrix * (Gate.h 0).matrix)
      rw [mul_assoc, (hz_commute 0 2 (by decide)).eq, ← mul_assoc,
        mul_assoc (Gate.h 2).matrix, (hz_commute 1 2 (by decide)).eq,
        ← mul_assoc, hz_same]
      simp only [mul_assoc]
  rw [hmove, mul_assoc, basisChange_sq, mul_one]

/-- The source encoder applies repetition encoding, then the three data Hadamards. -/
def encode : Circuit 5 := BitFlip.encode ++ basisChange

/-- The four phase-error alternatives in the pinned source. -/
def applyError : Error → Circuit 5
  | .none => []
  | .q0 => [.z 0]
  | .q1 => [.z 1]
  | .q2 => [.z 2]

/-- Return to the computational basis before the source syndrome recovery. -/
def recover : Circuit 5 := basisChange ++ BitFlip.recover

def decode : Circuit 5 := BitFlip.decode

/-- Actual physical H/Z/CNOT/Toffoli gate lists, rather than a separately stipulated decoder. -/
def circuit (e : Error) : Circuit 5 := encode ++ applyError e ++ recover ++ decode

/-- The physical phase-error block becomes precisely the matching bit-error block. -/
theorem error_block (e : Error) :
    (basisChange ++ applyError e ++ basisChange).matrix = (BitFlip.applyError e).matrix := by
  cases e
  · simpa [applyError, BitFlip.applyError, Circuit.matrix_append] using basisChange_sq
  · simpa [applyError, BitFlip.applyError, Circuit.matrix_append, Circuit.matrix_cons]
      using basisChange_z 0
  · simpa [applyError, BitFlip.applyError, Circuit.matrix_append, Circuit.matrix_cons]
      using basisChange_z 1
  · simpa [applyError, BitFlip.applyError, Circuit.matrix_append, Circuit.matrix_cons]
      using basisChange_z 2

/-- Exact full-register matrix correspondence between both error-correction workflows. -/
theorem circuit_matrix (e : Error) : (circuit e).matrix = (BitFlip.circuit e).matrix := by
  have he := error_block e
  simp only [Circuit.matrix_append] at he
  simp only [circuit, encode, recover, decode, BitFlip.circuit, Circuit.matrix_append]
  simpa only [mul_assoc] using congrArg (fun U =>
    BitFlip.decode.matrix * (BitFlip.recover.matrix * (U * BitFlip.encode.matrix))) he

/-- Correct phase-flip recovery for each logical basis input, including the source syndrome. -/
theorem correct_basis (e : Error) (b : Bool) :
    (circuit e).matrix.val.mulVec (ket (inputBasis b)) = ket (outputBasis e b) := by
  rw [circuit_matrix, BitFlip.correct_basis]

/-- Arbitrary complex superpositions retain all relative phases under recovery. -/
theorem correct (e : Error) (α β : ℂ) :
    (circuit e).matrix.val.mulVec (α • ket (inputBasis false) + β • ket (inputBasis true)) =
      α • ket (outputBasis e false) + β • ket (outputBasis e true) := by
  rw [circuit_matrix, BitFlip.correct]

end SQIR.Examples.ThreeQubitCode.PhaseFlip
