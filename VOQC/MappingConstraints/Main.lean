/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Conversions
public import VOQC.MappingConstraints.Native

/-! # Directed connectivity through the actual Full and rational translations -/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

/-- Full constraints concern the CNOTs actually emitted by its checked native decompositions. -/
def FullRespects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Full.Circuit n) : Prop :=
  NativeRespects edge (Full.lower c)

theorem rational_nativeRespects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Circuit n) :
    NativeRespects edge c.toNative ↔ Respects edge c := by
  induction c with
  | nil => simp [NativeRespects,Respects,Circuit.toNative]
  | cons g tail ih =>
    cases g <;> simp_all [NativeRespects,Respects,Circuit.toNative,nativeGateOfGate,GateAllowed]

theorem liftRzQ_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Circuit n)
    (h : Respects edge c) : FullRespects edge (liftRzQ c) :=
  nativeRespects_of_edges edge (Full.ofRzQ_edges c).symm ((rational_nativeRespects edge c).mpr h)

theorem onRzQ_respects {n : Nat} (edge : Fin n → Fin n → Prop)
    (pass : Circuit n → Circuit n) (hp : ∀ c,Respects edge c → Respects edge (pass c))
    (c out : Full.Circuit n) (hc : FullRespects edge c) (h : onRzQ pass c = some out) :
    FullRespects edge out := by
  cases hr : Full.toRzQ c with
  | none => simp [onRzQ,hr] at h
  | some r =>
    have he : liftRzQ (pass r) = out := by simpa [onRzQ,hr] using h
    rw [←he]
    apply liftRzQ_respects
    apply hp
    apply (rational_nativeRespects edge r).mp
    exact nativeRespects_of_edges edge (Full.toRzQ_edges c hr).symm hc

theorem convertToIbm_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Full.Circuit n)
    (h : FullRespects edge c) : FullRespects edge (convertToIbm c) := by
  simpa only [FullRespects,convertToIbm,Full.ofIBM_lower,Full.toIBM_lower] using h

theorem replaceRzQ_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c : Full.Circuit n)
    (h : FullRespects edge c) : FullRespects edge (replaceRzQ c) := by
  simpa only [FullRespects,replaceRzQ_lower] using h

theorem convertToRzQ_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : convertToRzQ c = some out) : FullRespects edge out :=
  onRzQ_respects edge id (fun _ h => h) c out hc h

theorem notPropagation_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : notPropagation c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.notPropagation_respects edge r hr) c out hc h

theorem hadamardReduction_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : hadamardReduction c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.hadamardReduction_respects edge r hr) c out hc h

theorem cancelSingleQubitGates_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : cancelSingleQubitGates c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.cancelSingleQubitGates_respects r edge hr) c out hc h

theorem cancelTwoQubitGates_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : cancelTwoQubitGates c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.cancelTwoQubitGates_respects r edge hr) c out hc h

theorem mergeRotations_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : mergeRotations c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.mergeRotations_respects r edge hr) c out hc h

theorem optimizeNam_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : optimizeNam c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.optimizeNam_respects r edge hr) c out hc h

theorem optimizeNamLight_respects {n : Nat} (edge : Fin n → Fin n → Prop) (c out : Full.Circuit n)
    (hc : FullRespects edge c) (h : optimizeNamLight c = some out) : FullRespects edge out :=
  onRzQ_respects edge _ (fun r hr => VOQC.optimizeNamLight_respects r edge hr) c out hc h

end VOQC.Main
