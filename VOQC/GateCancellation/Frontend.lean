/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.FullCancellation
public import SQIR.Syntax.Frontend

/-! # Checked optimization of external gate lists -/

@[expose] public section

namespace VOQC

/-- Check external operand indices, optimize, then export the surviving instructions. -/
def cancelRaw (n : Nat) (c : SQIR.RawCircuit) : Option SQIR.RawCircuit :=
  (SQIR.RawCircuit.check n c).map (fun checked => (cancel checked).erase)

/-- Bounds or aliased CNOT operands cause rejection; no malformed instruction is silently dropped. -/
theorem cancelRaw_isSome_iff (n : Nat) (c : SQIR.RawCircuit) :
    (cancelRaw n c).isSome = true ↔ c.WellFormed n := by
  simp [cancelRaw]

/-- The raw entry point runs the same proved pass on each successful checked import. -/
theorem cancelRaw_of_check {n : Nat} {c : SQIR.RawCircuit} {checked : SQIR.Circuit n}
    (h : SQIR.RawCircuit.check n c = some checked) :
    cancelRaw n c = some (cancel checked).erase := by
  simp [cancelRaw, h]

/-- Exported intrinsically valid programs optimize without an extra proof or a typing failure. -/
@[simp] theorem cancelRaw_erase {n : Nat} (c : SQIR.Circuit n) :
    cancelRaw n c.erase = some (cancel c).erase := by
  simp [cancelRaw]

/-- Successful optimization returns another well-formed external circuit at the same width. -/
theorem cancelRaw_output_wellFormed {n : Nat} {c out : SQIR.RawCircuit}
    (h : cancelRaw n c = some out) : out.WellFormed n := by
  cases hc : SQIR.RawCircuit.check n c with
  | none => simp [cancelRaw, hc] at h
  | some checked =>
    have hout : (cancel checked).erase = out := by
      simpa [cancelRaw, hc] using h
    apply (SQIR.RawCircuit.check_isSome_iff n out).mp
    rw [← hout, SQIR.Circuit.check_erase]
    rfl

/-- Every emitted raw instruction occurred in the input, in the same relative order. -/
theorem cancelRaw_sublist {n : Nat} {c out : SQIR.RawCircuit}
    (h : cancelRaw n c = some out) : out.Sublist c := by
  cases hc : SQIR.RawCircuit.check n c with
  | none => simp [cancelRaw, hc] at h
  | some checked =>
    have hout : (cancel checked).erase = out := by
      simpa [cancelRaw, hc] using h
    rw [← hout, ← SQIR.RawCircuit.erase_of_check hc]
    exact (cancel_sublist checked).map SQIR.Gate.erase

/-- Checked external entry point for the complete named source-family cancellation module. -/
def cancelGatesRaw (n : Nat) (c : SQIR.RawCircuit) : Option SQIR.RawCircuit :=
  (SQIR.RawCircuit.check n c).map (fun checked => (cancelGates checked).erase)

theorem cancelGatesRaw_isSome_iff (n : Nat) (c : SQIR.RawCircuit) :
    (cancelGatesRaw n c).isSome = true ↔ c.WellFormed n := by simp [cancelGatesRaw]

theorem cancelGatesRaw_of_check {n : Nat} {c : SQIR.RawCircuit} {checked : SQIR.Circuit n}
    (h : SQIR.RawCircuit.check n c = some checked) :
    cancelGatesRaw n c = some (cancelGates checked).erase := by simp [cancelGatesRaw, h]

@[simp] theorem cancelGatesRaw_erase {n : Nat} (c : SQIR.Circuit n) :
    cancelGatesRaw n c.erase = some (cancelGates c).erase := by simp [cancelGatesRaw]

theorem cancelGatesRaw_output_wellFormed {n : Nat} {c out : SQIR.RawCircuit}
    (h : cancelGatesRaw n c = some out) : out.WellFormed n := by
  cases hc : SQIR.RawCircuit.check n c with
  | none => simp [cancelGatesRaw, hc] at h
  | some checked =>
    have hout : (cancelGates checked).erase = out := by simpa [cancelGatesRaw, hc] using h
    apply (SQIR.RawCircuit.check_isSome_iff n out).mp
    rw [← hout, SQIR.Circuit.check_erase]
    rfl

/-- The checked external optimizer also never increases instruction count. -/
theorem cancelGatesRaw_length_le {n : Nat} {c out : SQIR.RawCircuit}
    (h : cancelGatesRaw n c = some out) : out.length ≤ c.length := by
  cases hc : SQIR.RawCircuit.check n c with
  | none => simp [cancelGatesRaw, hc] at h
  | some checked =>
    have hout : (cancelGates checked).erase = out := by
      simpa [cancelGatesRaw, hc] using h
    rw [← hout]
    simpa only [SQIR.Circuit.erase, List.length_map, SQIR.RawCircuit.length_of_check hc]
      using cancelGates_length_le checked

/-- Directed connectivity on the external natural-indexed representation. -/
def RawRespects (edge : Nat → Nat → Prop) (c : SQIR.RawCircuit) : Prop :=
  ∀ g ∈ c, match g with
    | .cx control target => edge control target
    | _ => True

theorem respects_erase {n : Nat} (edge : Nat → Nat → Prop) (c : SQIR.Circuit n) :
    Respects (fun control target => edge control.val target.val) c ↔
      RawRespects edge c.erase := by
  induction c with
  | nil => simp [Respects, RawRespects, SQIR.Circuit.erase]
  | cons g tail ih =>
    cases g <;> simp_all [Respects, RawRespects, SQIR.Circuit.erase, SQIR.Gate.erase,
      GateAllowed, or_imp, forall_and]

/-- The entire checked external workflow preserves every directed CNOT connectivity rule. -/
theorem cancelGatesRaw_respects {n : Nat} {c out : SQIR.RawCircuit}
    (h : cancelGatesRaw n c = some out) (edge : Nat → Nat → Prop)
    (allowed : RawRespects edge c) : RawRespects edge out := by
  cases hc : SQIR.RawCircuit.check n c with
  | none => simp [cancelGatesRaw, hc] at h
  | some checked =>
    have hout : (cancelGates checked).erase = out := by
      simpa [cancelGatesRaw, hc] using h
    rw [← hout]
    apply (respects_erase edge (cancelGates checked)).mp
    apply cancelGates_respects
    apply (respects_erase edge checked).mpr
    simpa only [SQIR.RawCircuit.erase_of_check hc] using allowed

end VOQC
