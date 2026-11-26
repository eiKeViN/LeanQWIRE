/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Basic
public import HeisenbergLogic.Symbolic.Equality
public import SQIR.UnitaryOps.NativeToffoli

/-! # Exact additive assertions for the existing native Toffoli

The existing SQIR native circuit uses inverse quarter phases. A proved alias expansion exposes
those phases as Z/S/T for the existing symbolic gate domain, without changing its amplitude
matrix. All six source X/Z input generators have closed exact additive output proofs.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications

open SQIR Stabilizer Symbolic

/-- The source's Z/S/T realization of inverse T, with its exact scalar phase. -/
def inverseTAlias {n : Nat} (q : Fin n) : Circuit n := [.z q, Gate.S q, Gate.T q]

theorem inverseTAlias_matrix {n : Nat} (q : Fin n) :
    (inverseTAlias q).matrix = (Gate.phase (-(1/4)) q).matrix := by
  simp only [inverseTAlias, Gate.S, Gate.T, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  rw [← Gate.matrix_phase_one, ← Gate.matrix_phase_add, ← Gate.matrix_phase_add]
  have hn : Qubit.normalizePhase (-(1/4)) = ((1/4 : ℚ) + 1/2) + 1 := by decide +kernel
  simpa only [hn] using Gate.matrix_phase_normalize (-(1/4)) q

/-- Expand just the inverse-quarter aliases needed by the established native Toffoli. -/
def positivePhaseGate {n : Nat} : Gate n → Circuit n
  | .phase a q => if a = -(1/4) then inverseTAlias q else [.phase a q]
  | g => [g]

theorem positivePhaseGate_matrix {n : Nat} (g : Gate n) :
    (positivePhaseGate g).matrix = g.matrix := by
  cases g with
  | h q | x q | z q | cx c t hct => simp [positivePhaseGate]
  | phase a q =>
    by_cases h : a = -(1/4)
    · subst a
      rw [positivePhaseGate, ite_eq_left rfl]
      exact inverseTAlias_matrix q
    · rw [positivePhaseGate, ite_eq_right h]
      simp

/-- A proof-connected named-gate view, retaining circuit order and bounded operands. -/
def positivePhases {n : Nat} (c : Circuit n) : Circuit n := c.flatMap positivePhaseGate

theorem positivePhases_matrix {n : Nat} (c : Circuit n) :
    (positivePhases c).matrix = c.matrix := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [positivePhases, List.flatMap_cons, Circuit.matrix_append,
      positivePhaseGate_matrix, Circuit.matrix_cons]
    exact congrArg (fun M => M * g.matrix) ih

/-- The actual existing native Toffoli, with only its inverse-quarter aliases expanded. -/
def toffoli : Circuit 3 :=
  positivePhases (nativeToffoli 0 1 2 (by decide) (by decide) (by decide))

/-- The executable alias view exposes only the existing supported named gates. -/
theorem toffoli_eq_gates : toffoli =
    [.h 2, .cx 1 2 (by decide), .z 2, Gate.S 2, Gate.T 2,
     .cx 0 2 (by decide), Gate.T 2, .cx 1 2 (by decide), .z 2, Gate.S 2, Gate.T 2,
     .cx 0 2 (by decide), .cx 0 1 (by decide), .z 1, Gate.S 1, Gate.T 1,
     .cx 0 1 (by decide), Gate.T 0, Gate.T 1, Gate.T 2, .h 2] := by decide +kernel

/-- Both client circuits have precisely the established Toffoli permutation matrix. -/
theorem toffoli_matrix :
    toffoli.matrix =
      Matrix.unitaryPerm (Register.toffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) := by
  rw [toffoli, positivePhases_matrix, nativeToffoli_matrix]

/-- Simplified source additive images, after exact duplicate cancellation. -/
def toffoliImage (q : Fin 3) (xInput : Bool) : Assertion 3 :=
  if xInput then
    if q.val = 0 then
      [(Coeff.ofRat (1/2), ![.x,.i,.i]), (Coeff.ofRat (1/2), ![.x,.z,.i]),
       (Coeff.ofRat (1/2), ![.x,.i,.x]), (Coeff.ofRat (-(1/2)), ![.x,.z,.x])]
    else if q.val = 1 then
      [(Coeff.ofRat (1/2), ![.i,.x,.i]), (Coeff.ofRat (1/2), ![.z,.x,.i]),
       (Coeff.ofRat (1/2), ![.i,.x,.x]), (Coeff.ofRat (-(1/2)), ![.z,.x,.x])]
    else Assertion.atom q .x
  else
    if q.val = 2 then
      [(Coeff.ofRat (1/2), ![.i,.i,.z]), (Coeff.ofRat (1/2), ![.z,.i,.z]),
       (Coeff.ofRat (1/2), ![.i,.z,.z]), (Coeff.ofRat (-(1/2)), ![.z,.z,.z])]
    else Assertion.atom q .z

/-- Every X/Z source input generator passes the order-independent exact output checker. -/
theorem toffoli_checked : ∀ (q : Fin 3) (b : Bool),
    Equality.checkForward toffoli (Assertion.atom q (if b then .x else .z))
      (toffoliImage q b) = true := by
  intro q b
  fin_cases q <;> cases b <;>
    rw [toffoli_eq_gates] <;>
    simp only [Equality.checkForward, forward_eq_reference, Equality.check_eq_reference] <;>
    decide +kernel

/-- The non-Clifford images satisfy exact operator intertwining for actual SQIR Toffoli. -/
theorem toffoli_intertwines (q : Fin 3) (b : Bool) :
    Intertwines toffoli (Assertion.atom q (if b then .x else .z)).denote
      (toffoliImage q b).denote := Equality.checkForward_sound (toffoli_checked q b)

theorem toffoli_triple (q : Fin 3) (b : Bool) :
    Triple toffoli (Pauli.at q (if b then .x else .z)).val (toffoliImage q b).denote := by
  simpa only [Assertion.denote_atom] using (toffoli_intertwines q b).sound

end HeisenbergLogic.Applications
