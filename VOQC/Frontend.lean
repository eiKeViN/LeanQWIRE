/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation
public import SQIR.Frontend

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

end VOQC
