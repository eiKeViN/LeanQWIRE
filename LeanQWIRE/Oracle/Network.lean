/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Circuit
public import Mathlib.Data.List.Basic

/-! # Finite reversible gate networks

A network retains its ordered gate sequence. Lifting embeds that sequence in an unchanged
context; inversion reverses its order and inverts each gate. The circuit realization preserves
the sequence and has a density-matrix correctness theorem.
-/

@[expose] public section

namespace LeanQWIRE.Oracle

abbrev Network (S : Type) := List (Equiv.Perm S)

def Network.run {S : Type} : Network S → Equiv.Perm S
  | [] => Equiv.refl S
  | g :: gs => g.trans (run gs)

@[simp] theorem Network.run_nil {S : Type} (s : S) : Network.run [] s = s := rfl
@[simp] theorem Network.run_cons {S : Type} (g : Equiv.Perm S) (gs : Network S) (s : S) :
    Network.run (g :: gs) s = Network.run gs (g s) := rfl

@[simp] theorem Network.run_append {S : Type} (p q : Network S) (s : S) :
    Network.run (p ++ q) s = Network.run q (Network.run p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons g gs ih => exact ih (g s)

theorem Network.run_append_perm {S : Type} (p q : Network S) :
    Network.run (p ++ q) = (Network.run p).trans (Network.run q) := by
  ext s
  exact Network.run_append p q s

def Network.inverse {S : Type} : Network S → Network S
  | [] => []
  | g :: gs => inverse gs ++ [g.symm]

@[simp] theorem Network.inverse_length {S : Type} (p : Network S) :
    (Network.inverse p).length = p.length := by
  induction p with
  | nil => rfl
  | cons g gs ih => simp [inverse, ih]

@[simp] theorem Network.run_inverse {S : Type} (p : Network S) (s : S) :
    Network.run (Network.inverse p) (Network.run p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g gs ih => simp only [inverse, run_append, run_cons, run_nil, ih, Equiv.symm_apply_apply]

theorem Network.run_inverse_eq {S : Type} (p : Network S) {s t : S}
    (h : Network.run p s = t) : Network.run (Network.inverse p) t = s := by
  rw [← h, run_inverse]

theorem Network.run_inverse_perm {S : Type} (p : Network S) :
    Network.run (Network.inverse p) = (Network.run p).symm := by
  apply Equiv.ext
  intro s
  simpa using Network.run_inverse p ((Network.run p).symm s)

/-- Embed a gate into a context, using an explicit state rearrangement. -/
def Network.liftGate {S A B : Type} (e : S ≃ A × B) (g : Equiv.Perm A) : Equiv.Perm S :=
  (e.trans (Equiv.prodCongr g (Equiv.refl B))).trans e.symm

def Network.lift {S A B : Type} (e : S ≃ A × B) (p : Network A) : Network S :=
  p.map (liftGate e)

@[simp] theorem Network.run_lift {S A B : Type} (e : S ≃ A × B) (p : Network A) (s : S) :
    Network.run (Network.lift e p) s = e.symm (Network.run p (e s).1, (e s).2) := by
  induction p generalizing s with
  | nil => simp [lift, run]
  | cons g gs ih => simpa [lift, run, liftGate] using ih (liftGate e g s)

theorem Network.run_lift_perm {S A B : Type} (e : S ≃ A × B) (p : Network A) :
    Network.run (Network.lift e p) = Network.liftGate e (Network.run p) := by
  ext s
  exact Network.run_lift e p s

/-- Conjugate a state permutation to the basis of a particular quantum wire. -/
def Network.onWire {S : Type} {w : Wire} (e : w.Basis ≃ S) (g : Equiv.Perm S) :
    Equiv.Perm w.Basis := (e.trans g).trans e.symm

/-- Each network gate becomes one reversible gate, preserving the sequence. -/
def Network.toCircuit {S : Type} {w : Wire} (hw : w.IsQuantum) (e : w.Basis ≃ S) :
    Network S → Circuit w w
  | [] => .id w
  | g :: gs => .seq (.gate (.permute hw (onWire e g))) (toCircuit hw e gs)

theorem Network.toCircuit_assertionFree {S : Type} {w : Wire} (hw : w.IsQuantum)
    (e : w.Basis ≃ S) (p : Network S) : (Network.toCircuit hw e p).AssertionFree := by
  induction p with
  | nil => trivial
  | cons g gs ih => exact ⟨trivial, ih⟩

/-- The assembled quantum circuit realizes the whole reversible network on all matrices. -/
theorem Network.toCircuit_denote {S : Type} {w : Wire} (hw : w.IsQuantum)
    (e : w.Basis ≃ S) (p : Network S) (mode : Mode) :
    (Network.toCircuit hw e p).denote mode =
      MatrixMap.submatrix ℂ (Network.onWire e (Network.run p)).symm := by
  induction p with
  | nil =>
    ext ρ i j
    simp [toCircuit, Circuit.denote, onWire, run, MatrixMap.submatrix]
  | cons g gs ih =>
    simp only [toCircuit, Circuit.denote, Gate.denote, ih, MatrixMap.submatrix_comp]
    congr 1
    funext x
    simp [onWire, run]

end LeanQWIRE.Oracle
