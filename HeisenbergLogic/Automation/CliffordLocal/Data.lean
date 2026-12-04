/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Clifford

/-!
# Local Clifford row data

A Clifford primitive changes at most two Pauli positions and one finite phase. The corresponding equivalence lemmas live in the parent module.
-/

@[expose] public section

namespace HeisenbergLogic.Automation.CliffordLocal

open Stabilizer

variable {n : Nat}

/-- Local one-position action, retaining the input row's complete quarter-turn phase. -/
def unary (phase : Pauli → Fin 4) (label : Pauli → Pauli) (q : Fin n)
    (r : PhasedPauli n) : PhasedPauli n :=
  ⟨r.phase + phase (r.word q), Function.update r.word q (label (r.word q))⟩

def hPhase : Pauli → Fin 4 | .y => 2 | _ => 0
def hLabel : Pauli → Pauli | .x => .z | .z => .x | p => p

def sPhase : Pauli → Fin 4 | .y => 2 | _ => 0
def sLabel : Pauli → Pauli | .x => .y | .y => .x | p => p

def xPhase : Pauli → Fin 4 | .y | .z => 2 | _ => 0
def zPhase : Pauli → Fin 4 | .x | .y => 2 | _ => 0

/-- Exact local Hadamard action, including the negative Y image. -/
def hadamard (q : Fin n) (r : PhasedPauli n) := unary hPhase hLabel q r
/-- Exact local S action. -/
def phaseS (q : Fin n) (r : PhasedPauli n) := unary sPhase sLabel q r
/-- Exact local X conjugation. -/
def pauliX (q : Fin n) (r : PhasedPauli n) := unary xPhase id q r
/-- Exact local Z conjugation. -/
def pauliZ (q : Fin n) (r : PhasedPauli n) := unary zPhase id q r

/-- The CNOT phase is negative precisely in these two local Pauli cases. -/
def cnotPhase : Pauli → Pauli → Fin 4
  | .x, .z | .y, .y => 2
  | _, _ => 0

def cnotControl (a b : Pauli) : Pauli :=
  Pauli.product a (match b with | .y | .z => .z | _ => .i)

def cnotTarget (a b : Pauli) : Pauli :=
  Pauli.product (match a with | .x | .y => .x | _ => .i) b

/-- Exact two-position CNOT action; unchanged positions remain in the same register. -/
def cnot (c t : Fin n) (r : PhasedPauli n) : PhasedPauli n :=
  let a := r.word c
  let b := r.word t
  ⟨r.phase + cnotPhase a b,
    Function.update (Function.update r.word c (cnotControl a b)) t (cnotTarget a b)⟩

/-- The local row update; the executable gate wrapper checks its supported domain first. -/
def update (g : SQIR.Gate n) (r : PhasedPauli n) : PhasedPauli n :=
  match g with
  | .h q => hadamard q r
  | .x q => pauliX q r
  | .z q => pauliZ q r
  | .cx c t _ => cnot c t r
  | .phase a q => if a = 0 then r else if a = 1 then pauliZ q r else phaseS q r

/-- Local finite-phase gate execution with the original unsupported-gate failure behavior. -/
def forwardGate (g : SQIR.Gate n) (r : PhasedPauli n) : Option (PhasedPauli n) :=
  if Clifford.supported g then some (Tableau.rowSnapshot (update g r)) else none

/-- Local row execution in the source circuit order. -/
def forward : SQIR.Circuit n → PhasedPauli n → Option (PhasedPauli n)
  | [], r => some r
  | g :: gs, r => (forwardGate g r).bind (forward gs)

/-- Circuit concatenation composes the same exact finite-phase executions. -/
theorem forward_append (a b : SQIR.Circuit n) (r : PhasedPauli n) :
    forward (a ++ b) r = (forward a r).bind (forward b) := by
  induction a generalizing r with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, forward, ih, Option.bind_assoc]

end HeisenbergLogic.Automation.CliffordLocal
