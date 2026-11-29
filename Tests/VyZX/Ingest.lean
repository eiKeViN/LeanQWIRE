/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Ingest.Operands

/-! # Actual SQIR import, raw weights and checked operand boundaries -/

@[expose] public section
namespace VyZXTests
open VyZX SQIR

def nonadjacentCircuit : Circuit 3 :=
  [.h 0, .phase (1 / 3) 2, .cx 0 2 (by decide), .cx 2 0 (by decide), .cx 0 2 (by decide)]

theorem arbitrary_circuit_import {n : Nat} (c : Circuit n) :
    (ZX.ingestCircuit c).denote = c.matrix.val :=
  ZX.denote_ingestCircuit c

theorem arbitrary_raw_circuit_import {n : Nat} (c : Circuit n) :
    (ZX.ingestCircuitRaw c).denote = (Real.sqrt 2 : ℂ)⁻¹ ^ cnotCount c • c.matrix.val :=
  ZX.denote_ingestCircuitRaw c

theorem three_nonadjacent_cnots_are_counted : cnotCount nonadjacentCircuit = 3 := by decide

theorem cumulative_raw_factor :
    ZX.ProportionalBy ((Real.sqrt 2 : ℂ)⁻¹ ^ 3)
      (ZX.ingestCircuitRaw nonadjacentCircuit) (ZX.ingestCircuit nonadjacentCircuit) := by
  simpa only [three_nonadjacent_cnots_are_counted] using
    ZX.ingestCircuitRaw_proportionalBy nonadjacentCircuit

theorem empty_zero_width_import :
    ZX.Exact (ZX.ingestCircuit ([] : Circuit 0)) ZX.empty := by
  simp [ZX.Exact]

theorem empty_raw_import {n : Nat} : (ZX.ingestCircuitRaw ([] : Circuit n)).denote = 1 := by
  simp [ZX.denote_ingestCircuitRaw, cnotCount]

theorem rational_pi_gate_import {n : Nat} (a : ℚ) (q : Fin n) :
    (ZX.ingestGate (.phase a q)).denote = (Gate.phase a q).matrix.val :=
  ZX.denote_ingestGate _

theorem raw_cnot_at_arbitrary_ordered_coordinates {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    ZX.ProportionalBy (Real.sqrt 2 : ℂ)⁻¹
      (ZX.ingestGateRaw (.cx c t hct)) (ZX.ingestGate (.cx c t hct)) := by
  refine ⟨?_, inv_ne_zero sqrtTwo_ne_zero⟩
  simp only [ZX.denote_ingestGateRaw, gateCnotCount, pow_one, ZX.denote_ingestGate]

theorem successful_checked_import_preserves_external_sequence {n : Nat}
    {raw : RawCircuit} {d : ZX n n} (h : ZX.ingestChecked n raw = some d) :
    ∃ c : Circuit n, c.erase = raw ∧ d.denote = c.matrix.val :=
  ZX.ingestChecked_correct h

theorem append_preserves_execution_order {n : Nat} (c d : Circuit n) :
    ZX.Exact (ZX.ingestCircuit (c ++ d)) ((ZX.ingestCircuit c).compose (ZX.ingestCircuit d)) :=
  ZX.ingestCircuit_append c d

theorem aliasing_cnot_is_rejected : ZX.ingestChecked 3 [.cx 1 1] = none := by
  simp [ZX.ingestChecked, RawCircuit.check, RawGate.check]

theorem out_of_range_gate_is_rejected : ZX.ingestChecked 3 [.h 3] = none := by
  simp [ZX.ingestChecked, RawCircuit.check, RawGate.check]

theorem nonempty_zero_width_is_rejected : ZX.ingestChecked 0 [.phase (1 / 3) 0] = none := by
  simp [ZX.ingestChecked, RawCircuit.check, RawGate.check]

theorem extra_operands_are_rejected : ZX.ingestOperands 3 GateOpcode.cx [0, 1, 2] = none := by
  rfl

theorem missing_operands_are_rejected : ZX.ingestOperands 3 GateOpcode.cx [0] = none := by
  rfl

theorem legal_reverse_operands_are_accepted :
    (ZX.ingestOperands 3 GateOpcode.cx [2, 0]).isSome = true := by
  rw [ZX.ingestOperands_isSome_iff]
  decide

/-- Placement remains meaningful for nonunitary local graphs and preserves all spectators. -/
theorem local_placement_rejects_spectator_change {n : Nat} (q j : Fin n) (d : ZX 1 1)
    (y x : Register n) (hjq : j ≠ q) (hyx : y j ≠ x j) :
    (ZX.placeOne q d).denote y x = 0 := by
  rw [ZX.denote_placeOne_apply]
  have h : (fun k : {k : Fin n // k ≠ q} => y k) ≠
      (fun k : {k : Fin n // k ≠ q} => x k) := by
    intro he
    exact hyx (congrFun he ⟨j, hjq⟩)
  simp [h]

end VyZXTests
