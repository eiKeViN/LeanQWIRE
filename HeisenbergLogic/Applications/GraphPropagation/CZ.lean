/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphParity
public import HeisenbergLogic.Applications.GraphPropagation.Control
public import HeisenbergLogic.Applications.GraphPropagation.TargetSpectator

/-!
# Local controlled-Z action on graph generators

A graph generator has one X coordinate and only I/Z elsewhere. Consequently the local
H/CNOT/H table toggles precisely the edge's incidence bit without introducing a phase.
This calculation retains every spectator coordinate and allows repeated source edges.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer Automation

variable {n : Nat}

private theorem graphGenerator_controlledZ_local_target (edges : List (Edge n)) (e : Edge n) :
    CliffordLocal.hadamard e.val.2
      (CliffordLocal.cnot e.val.1 e.val.2
        (CliffordLocal.hadamard e.val.2 (graphGenerator edges e.val.2))) =
      graphGenerator (edges ++ [e]) e.val.2 := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  have ha : (graphGenerator edges b).word a = .i ∨
      (graphGenerator edges b).word a = .z := by
    cases h : neighborParity edges b a <;> simp [graphGenerator, hab, h]
  rw [controlledZ_local_target a b hab _ ha (graphGenerator_word_self edges b)]
  apply congrArg₂ PhasedPauli.mk rfl
  funext q
  by_cases hqb : q = b
  · subst q
    simp [Ne.symm hab]
  · by_cases hqa : q = a
    · subst q
      simpa [graphGenerator, Function.update_apply, edgeIncident] using
        (graphGenerator_append_word_of_ne edges ⟨(a, b), hab⟩ b a hab).symm
    · have haq : a ≠ q := Ne.symm hqa
      have hbq : b ≠ q := Ne.symm hqb
      simpa [graphGenerator, Function.update_apply, hqa, edgeIncident, haq, hbq] using
        (graphGenerator_append_word_of_ne edges ⟨(a, b), hab⟩ b q hqb).symm

private theorem graphGenerator_controlledZ_local_spectator (edges : List (Edge n))
    (e : Edge n) (v : Fin n) (ha : v ≠ e.val.1) (hb : v ≠ e.val.2) :
    CliffordLocal.hadamard e.val.2
      (CliffordLocal.cnot e.val.1 e.val.2
        (CliffordLocal.hadamard e.val.2 (graphGenerator edges v))) =
      graphGenerator (edges ++ [e]) v := by
  have hwa : (graphGenerator edges v).word e.val.1 = .i ∨
      (graphGenerator edges v).word e.val.1 = .z := by
    cases h : neighborParity edges v e.val.1 <;> simp [graphGenerator, Ne.symm ha, h]
  have hwb : (graphGenerator edges v).word e.val.2 = .i ∨
      (graphGenerator edges v).word e.val.2 = .z := by
    cases h : neighborParity edges v e.val.2 <;> simp [graphGenerator, Ne.symm hb, h]
  rw [controlledZ_local_spectators e.val.1 e.val.2 e.property _ hwa hwb]
  apply congrArg₂ PhasedPauli.mk rfl
  funext q
  simp [neighborParity_append_singleton, edgeIncident, Ne.symm ha,
    Ne.symm hb]

/-- The exact source controlled-Z composite updates one edge of a graph generator. -/
theorem graphGenerator_controlledZ_local (edges : List (Edge n)) (e : Edge n)
    (v : Fin n) :
    CliffordLocal.hadamard e.val.2
      (CliffordLocal.cnot e.val.1 e.val.2
        (CliffordLocal.hadamard e.val.2 (graphGenerator edges v))) =
      graphGenerator (edges ++ [e]) v := by
  by_cases ha : v = e.val.1
  · subst v
    exact graphGenerator_controlledZ_local_control edges e
  · by_cases hb : v = e.val.2
    · subst v
      exact graphGenerator_controlledZ_local_target edges e
    · exact graphGenerator_controlledZ_local_spectator edges e v ha hb

end HeisenbergLogic.Applications
