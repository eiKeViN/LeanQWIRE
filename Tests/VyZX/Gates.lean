/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Gates.GateIdentities
public import Tests.VyZX.Semantics

/-! # Source gate normalization and coordinate direction -/

@[expose] public section
namespace VyZXTests
open VyZX

theorem source_hadamard_retains_phase :
    ZX.ProportionalBy (phase (Real.pi / 4)) ZX.sourceHadamard ZX.box :=
  ZX.sourceHadamard_is_box

theorem raw_cnot_retains_nonunit_factor :
    ZX.ProportionalBy (Real.sqrt 2 : ℂ)⁻¹ ZX.cnotRaw ZX.cnotNormalized :=
  ZX.cnotRaw_normalized

theorem reverse_raw_cnot_retains_nonunit_factor :
    ZX.ProportionalBy (Real.sqrt 2 : ℂ)⁻¹ ZX.cnotReverseRaw ZX.cnotReverseNormalized :=
  ZX.cnotReverseRaw_normalized

theorem raw_cnot_two_uses_are_half_identity :
    ZX.ProportionalBy (2 : ℂ)⁻¹ (ZX.cnotRRaw.compose ZX.cnotRaw) (ZX.wires 2) :=
  ZX.cnotRaw_involutive

theorem normalized_cnot_is_involutive :
    ZX.Exact (ZX.cnotNormalized.compose ZX.cnotNormalized) (ZX.wires 2) :=
  ZX.cnotNormalized_double

theorem forward_cnot_moves_ten_to_eleven :
    ZX.cnotNormalized.denote ![true, true] ![true, false] = 1 := by
  rw [ZX.denote_cnotNormalized, cnotMatrix_apply]
  simp [register_two_eq_iff]

theorem reverse_cnot_leaves_ten_unchanged :
    ZX.cnotReverseNormalized.denote ![true, false] ![true, false] = 1 := by
  rw [ZX.denote_cnotReverseNormalized, cnotReverseMatrix_apply]
  simp [register_two_eq_iff]

/-- The raw and normalized gates cannot be substituted by an exact-equality rewrite. -/
theorem raw_cnot_is_not_normalized_exactly : ¬ ZX.Exact ZX.cnotRaw ZX.cnotNormalized := by
  intro h
  have he := congrArg (fun A : Operator 2 2 => A (constant 2 false) (constant 2 false)) h
  rw [ZX.denote_cnotRaw, ZX.denote_cnotNormalized] at he
  simp [cnotMatrix_apply, register_two_eq_iff, constant, Matrix.smul_apply] at he

theorem normalized_graph_bridge_to_actual_sqir :
    ZX.cnotNormalized.denote = (SQIR.Gate.cx (0 : Fin 2) 1 (by decide)).matrix.val :=
  ZX.denote_cnotNormalized_sqir

theorem hadamards_reverse_control_without_changing_raw_factor :
    ZX.Exact ZX.cnotHadamardReverseRaw ZX.cnotReverseRaw :=
  ZX.cnotHadamardReverseRaw_is_reverse

end VyZXTests
