/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.CliffordLocal.Data

/-! # Phase-exact local CZ rules used by graph-generator propagation -/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer Automation

variable {n : Nat}

/-- CZ preserves an arbitrary row whose two endpoint labels contain only I and Z. -/
theorem controlledZ_local_spectators (a b : Fin n) (hab : a ≠ b) (r : PhasedPauli n)
    (ha : r.word a = .i ∨ r.word a = .z) (hb : r.word b = .i ∨ r.word b = .z) :
    CliffordLocal.hadamard b (CliffordLocal.cnot a b (CliffordLocal.hadamard b r)) = r := by
  change _ = PhasedPauli.mk r.phase r.word
  rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals apply congrArg₂ PhasedPauli.mk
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
             CliffordLocal.hPhase, CliffordLocal.hLabel, CliffordLocal.cnotPhase,
             CliffordLocal.cnotControl, CliffordLocal.cnotTarget,
             ha, hb, hab, hqa, hqb, Pauli.product])

/-- A target X toggles a control Z while retaining the exact input phase. -/
theorem controlledZ_local_target (a b : Fin n) (hab : a ≠ b) (r : PhasedPauli n)
    (ha : r.word a = .i ∨ r.word a = .z) (hb : r.word b = .x) :
    CliffordLocal.hadamard b (CliffordLocal.cnot a b (CliffordLocal.hadamard b r)) =
      ⟨r.phase, Function.update r.word a (Pauli.product (r.word a) .z)⟩ := by
  rcases ha with ha | ha
  all_goals apply congrArg₂ PhasedPauli.mk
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
             ha, hb, hab, Ne.symm hab, Pauli.product]
         · simp [CliffordLocal.hadamard, CliffordLocal.unary, CliffordLocal.cnot,
             CliffordLocal.hPhase, CliffordLocal.hLabel, CliffordLocal.cnotPhase,
             CliffordLocal.cnotControl, CliffordLocal.cnotTarget,
             ha, hb, hab, hqa, hqb, Pauli.product])

end HeisenbergLogic.Applications
