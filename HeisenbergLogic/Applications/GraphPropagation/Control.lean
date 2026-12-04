/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphParity
public import HeisenbergLogic.Automation.CliffordLocal.Data

/-! # Controlled-Z propagation at the distinguished graph-generator endpoint

With X at the control and I/Z at the target, the source H/CNOT/H composite toggles the
target's Z bit and retains the complete scalar phase. Arbitrary spectator labels are kept.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer Automation

variable {n : Nat}

/-- Exact local row transport for an X control and an I/Z target. -/
theorem controlledZ_control_row (a b : Fin n) (hab : a ≠ b) (r : PhasedPauli n)
    (ha : r.word a = .x) (hb : r.word b = .i ∨ r.word b = .z) :
    CliffordLocal.hadamard b (CliffordLocal.cnot a b (CliffordLocal.hadamard b r)) =
      ⟨r.phase, Function.update r.word b (Pauli.product (r.word b) .z)⟩ := by
  rcases hb with hb | hb <;> apply congrArg₂ PhasedPauli.mk
  all_goals first
    | (solve | simp [CliffordLocal.hadamard, CliffordLocal.unary, CliffordLocal.cnot,
        CliffordLocal.hPhase, CliffordLocal.hLabel, CliffordLocal.cnotPhase,
        CliffordLocal.cnotControl, CliffordLocal.cnotTarget,
        ha, hb, hab, Pauli.product])
    | (funext q
       by_cases hqa : q = a
       · subst q
         simp [CliffordLocal.hadamard, CliffordLocal.unary, CliffordLocal.cnot,
           CliffordLocal.hPhase, CliffordLocal.hLabel, CliffordLocal.cnotPhase,
           CliffordLocal.cnotControl, CliffordLocal.cnotTarget,
           ha, hb, hab, Pauli.product]
       · by_cases hqb : q = b
         · subst q
           simp [CliffordLocal.hadamard, CliffordLocal.unary, CliffordLocal.cnot,
             CliffordLocal.hPhase, CliffordLocal.hLabel, CliffordLocal.cnotPhase,
             CliffordLocal.cnotControl, CliffordLocal.cnotTarget,
             ha, hb, hab, Pauli.product]
         · simp [CliffordLocal.hadamard, CliffordLocal.unary, CliffordLocal.cnot,
             Function.update_apply, hqa, hqb])

/-- Appending one source edge toggles its target neighbor for the control's graph generator. -/
theorem graphGenerator_controlledZ_local_control (edges : List (Edge n)) (e : Edge n) :
    CliffordLocal.hadamard e.val.2
      (CliffordLocal.cnot e.val.1 e.val.2
        (CliffordLocal.hadamard e.val.2 (graphGenerator edges e.val.1))) =
      graphGenerator (edges ++ [e]) e.val.1 := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hb : (graphGenerator edges a).word b = .i ∨
      (graphGenerator edges a).word b = .z := by
    cases h : neighborParity edges a b <;> simp [graphGenerator, Ne.symm hab, h]
  rw [controlledZ_control_row a b hab _ (graphGenerator_word_self edges a) hb]
  apply congrArg₂ PhasedPauli.mk rfl
  funext q
  by_cases hqa : q = a
  · subst q
    simp [hab]
  · have he := (graphGenerator_append_word_of_ne edges ⟨(a, b), hab⟩ a q hqa).symm
    by_cases hqb : q = b
    · subst q
      simpa [graphGenerator, Function.update_apply, edgeIncident, hab, Ne.symm hab] using he
    · have hbq : b ≠ q := Ne.symm hqb
      simpa [graphGenerator, Function.update_apply, edgeIncident, hab, Ne.symm hab, hqa, hqb, hbq] using he

end HeisenbergLogic.Applications
