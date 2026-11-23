/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main
public import Tests.VOQC.RotationMerging.Basic
public import Tests.VOQC.Main.Statistics

/-! # Actual complete Nam schedule and source Full/mapping wrappers -/

@[expose] public section
namespace VOQCTests.Main
open SQIR VOQC
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem schedule_order : namSchedule =
    [.notPropagation,.hadamard,.two,.single,.two,.hadamard,.single,.rotations,.two,.single] := rfl

theorem light_schedule_order : namLightSchedule =
    [.notPropagation,.hadamard,.two,.single,.two,.hadamard,.single] := rfl

theorem nonlocal_parity_optimized_by_main : optimizeNam RotationMerging.test6 =
    [.phase (1/2) 1,.cx 0 1 (by decide),.cx 1 2 (by decide),
      .cx 1 0 (by decide),.cx 2 1 (by decide)] := by decide +kernel

theorem light_omits_phase_polynomial_merging :
    (optimizeNamLight RotationMerging.test6).length = 8 ∧
    (optimizeNam RotationMerging.test6).length = 5 := by decide +kernel

theorem nontrivial_source_network : (optimizeNam RotationMerging.test5).length = 7 := by decide +kernel

theorem not_propagation_really_runs :
    optimizeNam ([.x 0,.phase (1/4) 0,.x 0] : Circuit 2) = [.phase (7/4) 0] := by decide +kernel

theorem h_and_cnot_cleanup_runs :
    optimizeNam ([.h 0,.h 0,.cx 0 1 (by decide),.cx 0 1 (by decide)] : Circuit 2) = [] := by decide +kernel

theorem malformed_identity_rejected : optimizeNamRaw 1 [.phase 0 1] = none := by decide +kernel

theorem malformed_cnot_rejected : optimizeNamRaw 2 [.cx 0 0] = none := by decide +kernel

theorem empty_zero_width : optimizeNamRaw 0 [] = some [] := by decide +kernel

example {n : Nat} (c : Circuit n) : (optimizeNam c).PhaseEquivalent c := optimizeNam_phaseEquivalent c
example {n : Nat} (c : Circuit n) : (optimizeNam c).channel = c.channel := optimizeNam_channel c
example {n : Nat} (c : Circuit n) (edge : Fin n → Fin n → Prop) (h : Respects edge c) :
    Respects edge (optimizeNam c) := optimizeNam_respects c edge h

/-- Full real-angle optimization has an unconditional scalar/channel contract. -/
example {n : Nat} (c : Full.Circuit n) :
    (Full.toProgram (VOQC.Main.optimizeIbm c)).PhaseEquivalent (Full.toProgram c) :=
  VOQC.Main.optimizeIbm_correct c

/-- The source combined pipeline precisely states its repaired rational domain. -/
example {n : Nat} (c : Full.Circuit n) :
    (VOQC.Main.optimize c).isSome = true ↔ Full.RationalDomain c := VOQC.Main.optimize_isSome c

example {n : Nat} (c out : Full.Circuit n) (h : VOQC.Main.optimize c = some out) :
    (Full.toProgram out).channel = (Full.toProgram c).channel := VOQC.Main.optimize_channel c out h

example {n : Nat} (c : Full.Circuit n) :
    (Full.toProgram (VOQC.Main.optimizeAvailable c)).PhaseEquivalent (Full.toProgram c) :=
  VOQC.Main.optimizeAvailable_correct c

example {n : Nat} (c : Full.Circuit n) (edge : Fin n → Fin n → Prop)
    (h : VOQC.Main.FullRespects edge c) :
    VOQC.Main.FullRespects edge (VOQC.Main.optimizeIbm c) := VOQC.Main.optimizeIbm_respects edge c h

def pair02 : Operands 3 2 := ⟨[0,2],rfl,by decide,by decide⟩
def namedSwap : Full.Circuit 3 := [.app .swap pair02]
def farCnot : Full.Circuit 3 := [.app .cx pair02]

/-- Mapping preserves the named SWAP until routing/removal, rather than flattening it too early. -/
theorem named_swap_survives_mapping : VOQC.Main.toMapping namedSwap =
    [.swap 0 2 (by decide)] := rfl

theorem named_swap_removed_into_layout :
    (VOQC.Main.removeSwaps namedSwap 1).gates = [] ∧
    Layout.toList (VOQC.Main.removeSwaps namedSwap 1).layout = [2,1,0] := by decide +kernel

theorem native_cnot_reencoded : VOQC.Main.toMapping farCnot = [.cx 0 2 (by decide)] := rfl

theorem complete_raw_check_before_real_optimizer :
    VOQC.Main.optimizeIbmRaw 1 [.app Full.Gate.id [1]] = none := rfl

example {n : Nat} (c : Full.Circuit n) (lay : Layout n) :
    Full.matrix c * Layout.matrix lay =
      Layout.matrix (VOQC.Main.removeSwaps c lay).layout *
        Full.matrix (VOQC.Main.removeSwaps c lay).gates := VOQC.Main.removeSwaps_correct c lay

example {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n) (lay : Layout n)
    (out : VOQC.Main.MappedCircuit n) (h : VOQC.Main.routeAndDecompose graph c lay = some out) :
    Full.matrix out.gates * Layout.matrix lay = Layout.matrix out.layout * Full.matrix c ∧
      VOQC.Main.FullRespects (fun a b => graph.edge a b = true) out.gates :=
  VOQC.Main.routeAndDecompose_correct graph c lay out h

example {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (out : VOQC.Main.MappedCircuit n) (h : VOQC.Main.optimizeAndMap graph c = some out) :
    (∃ z : ℂ,z * star z = 1 ∧
      (Full.matrix out.gates * Layout.matrix (VOQC.Main.greedyLayout c graph)).val =
        z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      VOQC.Main.FullRespects (fun a b => graph.edge a b = true) out.gates :=
  VOQC.Main.optimizeAndMap_correct graph c out h

theorem full_routing_actual_native_output :
    (VOQC.Main.routeAndDecompose (ConnectivityGraph.line 3) farCnot 1).map
      (fun out => (VOQC.Main.count_CX out.gates,Layout.toList out.layout)) =
        some (4,[1,0,2]) := by decide +kernel

theorem full_swap_decomposition_runs :
    (VOQC.Main.decomposeSwaps (ConnectivityGraph.line 3) [.swap 0 1 (by decide)]).map
      VOQC.Main.count_CX = some 3 := by decide +kernel

theorem full_mapping_validation_observes_swap_layout :
    (VOQC.Main.checkSwapEquivalence namedSwap ([] : Full.Circuit 3) 1 (Equiv.swap 0 2)).isSome = true := by decide +kernel

theorem full_constraints_reject_nonedge :
    VOQC.Main.checkConstraints (ConnectivityGraph.line 3) farCnot = false := by decide +kernel

theorem full_route_rejects_disconnected_hardware :
    (VOQC.Main.routeAndDecompose (⟨fun _ _ => false⟩ : ConnectivityGraph 3) farCnot 1).isSome = false := by decide +kernel

/-- This workflow accepts irrational angles through the total proved IBM branch. -/
example {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (out : VOQC.Main.MappedCircuit n) (h : VOQC.Main.optimizeAndMapAvailable graph c = some out) :
    (∃ z : ℂ,z * star z = 1 ∧
      (Full.matrix out.gates * Layout.matrix (VOQC.Main.greedyLayout c graph)).val =
        z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      VOQC.Main.FullRespects (fun a b => graph.edge a b = true) out.gates :=
  VOQC.Main.optimizeAndMapAvailable_correct graph c out h

example {n : Nat} (body left center right : Full.Circuit n)
    (h : VOQC.Main.optimizeNamLcr body = some (left,center,right)) (k : Nat) :
    (((Full.toProgram left).seq ((Full.toProgram center).repeat k)).seq (Full.toProgram right)).PhaseEquivalent
      ((Full.toProgram body).repeat (k+2)) := VOQC.Main.optimizeNamLcr_correct body left center right h k

end VOQCTests.Main
