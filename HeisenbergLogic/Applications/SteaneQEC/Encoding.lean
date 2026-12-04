/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SteaneQEC.Definitions
public import HeisenbergLogic.Automation.Checkpoints

/-!
# Shared exact Steane encoder checkpoints

The two literal snapshots are checked once against the actual encoder. Subsequent source
cases reuse these equality proofs; the snapshots contain data, not aliases for execution.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.SteaneQEC

open Measurement Stabilizer Automation

/-- Complete normalized encoder rows for the two source logical-basis inputs. -/
def encodedRows (logicalX : Bool) : List (PhasedPauli 8) :=
  if logicalX then [
  ⟨0, ![.x, .i, .i, .i, .i, .x, .x, .i]⟩,
  ⟨0, ![.i, .z, .z, .z, .z, .i, .i, .i]⟩,
  ⟨0, ![.z, .i, .z, .z, .i, .z, .i, .i]⟩,
  ⟨0, ![.z, .z, .i, .z, .i, .i, .z, .i]⟩,
  ⟨0, ![.i, .x, .i, .i, .x, .i, .x, .i]⟩,
  ⟨0, ![.i, .i, .x, .i, .x, .x, .i, .i]⟩,
  ⟨0, ![.i, .i, .i, .x, .x, .x, .x, .i]⟩,
  ⟨0, ![.i, .i, .i, .i, .i, .i, .i, .z]⟩]
  else [
  ⟨0, ![.i, .z, .i, .z, .i, .z, .i, .i]⟩,
  ⟨0, ![.z, .i, .i, .z, .z, .i, .i, .i]⟩,
  ⟨0, ![.z, .z, .z, .i, .i, .i, .i, .i]⟩,
  ⟨0, ![.z, .z, .i, .z, .i, .i, .z, .i]⟩,
  ⟨0, ![.i, .x, .x, .i, .i, .x, .x, .i]⟩,
  ⟨0, ![.x, .i, .x, .i, .x, .i, .x, .i]⟩,
  ⟨0, ![.i, .i, .i, .x, .x, .x, .x, .i]⟩,
  ⟨0, ![.i, .i, .i, .i, .i, .i, .i, .z]⟩]

/-- The encoder leaves the initially true classical condition unchanged. -/
def encoded (logicalX : Bool) : GeneratorBranch 8 := ⟨.truth, encodedRows logicalX⟩

private theorem encoding_z_codes :
    (Automation.forwardBranch (.unitary (steaneEncoder (Fin.castAddEmb 1)))
      ⟨.truth, initial false⟩).map branchCodes = some (branchCodes [encoded false]) := by
  decide +kernel

private theorem encoding_x_codes :
    (Automation.forwardBranch (.unitary (steaneEncoder (Fin.castAddEmb 1)))
      ⟨.truth, initial true⟩).map branchCodes = some (branchCodes [encoded true]) := by
  decide +kernel

/-- Both exact encoder executions are reusable at every source error case. -/
theorem encoding_checked (logicalX : Bool) :
    Automation.forwardBranch (.unitary (steaneEncoder (Fin.castAddEmb 1)))
      ⟨.truth, initial logicalX⟩ = some [encoded logicalX] := by
  cases logicalX
  · exact eq_some_of_branchCodes encoding_z_codes
  · exact eq_some_of_branchCodes encoding_x_codes

/-- The unchanged recovery executor and the outer merge from the original source program. -/
def afterEncodingCertificate (logicalX : Bool) (error : SQIR.Circuit 8) : Bool :=
  match Automation.forward (sequence (recoveryBlocks error)) [encoded logicalX] with
  | none => false
  | some actual => postCheck (merge (actual ++ [])) [⟨.truth, target logicalX⟩]

/-- Reusing an encoder checkpoint proves the exact original Boolean certificate. -/
theorem certificate_eq_afterEncoding (logicalX : Bool) (error : SQIR.Circuit 8) :
    certificate logicalX error = afterEncodingCertificate logicalX error := by
  unfold certificate Automation.finalize Automation.check program precondition
  rw [forward_singleton_seq_of_prefix (encoding_checked logicalX)]
  unfold afterEncodingCertificate Automation.forward
  cases h : mapBranches (forwardBranch (sequence (recoveryBlocks error))) [encoded logicalX] <;>
    simp only [Option.map_none, Option.map_some]

end HeisenbergLogic.Applications.SteaneQEC
