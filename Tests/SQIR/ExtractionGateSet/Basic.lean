/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Frontend
public import SQIR.ExtractionGateSet.Freshness
public import SQIR.ExtractionGateSet.Parallel
public import SQIR.ExtractionGateSet.Map
public import SQIR.ExtractionGateSet.Semantics

/-! # Complete extraction-name checking and transformation regressions -/

@[expose] public section
namespace SQIRTests.ExtractionGateSet
open SQIR SQIR.Extraction
set_option backward.isDefEq.respectTransparency false

noncomputable def allNames (theta phi lam : ℝ) : List Source :=
  [.app .x [0],.app .h [0],.app (.u1 theta) [0],.app (.u2 phi lam) [0],
   .app (.u3 theta phi lam) [0],.app .cx [0,1],.app (.cu1 theta) [0,1],
   .app .ch [0,1],.app .swap [0,1],.app .ccx [0,1,2],.app (.ccu1 theta) [0,1,2],
   .app .cswap [0,1,2],.app .c3x [0,1,2,3],.app .c4x [0,1,2,3,4]]

/-- All fourteen constructors accept arbitrary exact real parameters with valid operands. -/
theorem all_fourteen_accept (theta phi lam : ℝ) :
    ((allNames theta phi lam).map (fun s => (s.check 7).isSome)) = List.replicate 14 true := by
  rfl

/-- These are the lengths of the actual optimized native words, not promised abstract costs. -/
theorem all_fourteen_native_counts (theta phi lam : ℝ) :
    ((allNames theta phi lam).map (fun s => (s.check 7).map (fun c => c.lower.length))) =
      [some 1,some 1,some 1,some 1,some 1,some 1,some 5,some 3,some 3,some 15,
        some 17,some 17,some 31,some 105] := by
  rfl

theorem malformed_arity : ((Source.app .c4x [0,1,2,3]).check 7).isSome = false := by
  decide +kernel

theorem wrong_arity_wf : ¬(Source.app .cx [0]).WellFormed := by decide +kernel

/-- Arity correctness alone does not certify register bounds or distinct operands. -/
theorem alias_has_arity : (Source.app .cx [1,1]).WellFormed := rfl

theorem alias_is_rejected : ((Source.app .cx [1,1]).check 7).isSome = false := by decide +kernel

theorem out_of_bounds_is_rejected : ((Source.app (.u1 0) [7]).check 7).isSome = false := by
  decide +kernel

theorem zero_width_identity : Source.check 0 .skip = some .skip := rfl

theorem map_alias_rejected :
    (((Source.app .cx [0,1]).mapQubits (fun _ => 0)).check 7).isSome = false := by decide +kernel

noncomputable def phaseBody (angle : ℝ) : Checked 3 :=
  .app (.u1 angle) ⟨[0],rfl,by simp,by simp⟩

noncomputable def controlBody (angle : ℝ) : Checked 3 :=
  .seq (.app .h ⟨[0],rfl,by simp,by simp⟩)
    (.app (.u1 angle) ⟨[1],rfl,by simp,by simp⟩)

theorem controlBody_fresh (angle : ℝ) : (controlBody angle).Fresh (2 : Fin 3) := by
  rw [Checked.fresh_erase_iff]
  simp [controlBody,Checked.erase,Source.Fresh]

/-- Fuel zero and too-small positive fuel fail explicitly even though the body is well typed. -/
theorem fuel_zero (angle : ℝ) :
    Checked.controlFuel 0 2 (controlBody angle) (controlBody_fresh angle) = none := rfl

theorem fuel_too_small (angle : ℝ) :
    Checked.controlFuel 1 2 (controlBody angle) (controlBody_fresh angle) = none := rfl

/-- Computed fuel succeeds without a caller-supplied fuel assumption. -/
theorem default_control_succeeds (angle : ℝ) :
    ((controlBody angle).erase.control 3 2).isSome = true :=
  Source.control_guaranteed 2 (controlBody angle) (controlBody_fresh angle)

theorem control_actual_native_twelve (angle : ℝ) :
    ((controlBody angle).control 2 (controlBody_fresh angle)).lower.length = 12 := by
  rw [Checked.control_lower,NativeCircuit.controlAt_length]
  rfl

theorem touched_control_rejected :
    ((Source.app .h [0]).control 3 0).isSome = false := by decide +kernel

theorem control_out_of_range :
    ((Source.app .h [0]).control 3 3).isSome = false := by decide +kernel

/-- A π/2 phase is not an involution: inversion changes its true-basis amplitude from i to -i. -/
theorem phase_body_entry :
    (phaseBody (Real.pi/2)).matrix.val (fun _ => true) (fun _ => true) = Complex.I := by
  simp [phaseBody,Checked.matrix,Checked.lower,lowerApp,NativeCircuit.matrix_cons,
    NativeCircuit.matrix_nil,NativeGate.matrix,Matrix.unitaryAt_apply,qubitUnitary,
    Qubit.U3_phase,Qubit.phase,finTwoEquiv,Complex.ofReal_div,Complex.exp_pi_div_two_mul_I]

theorem inverse_phase_body_entry :
    (phaseBody (Real.pi/2)).invert.matrix.val (fun _ => true) (fun _ => true) = -Complex.I := by
  rw [Checked.invert_matrix]
  change star ((phaseBody (Real.pi/2)).matrix.val (fun _ => true) (fun _ => true)) = _
  rw [phase_body_entry]
  simp

theorem inverse_not_same_matrix :
    (phaseBody (Real.pi/2)).invert.matrix ≠ (phaseBody (Real.pi/2)).matrix := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 3) ℂ =>
    U.val (fun _ => true) (fun _ => true)) h
  rw [inverse_phase_body_entry,phase_body_entry] at he
  have hi := congrArg Complex.im he
  norm_num at hi

/-- Both selective VOQC preparation passes preserve the actual emitted native program. -/
theorem decomposition_pipeline_native (c : Checked 7) :
    c.decomposeToVOQC.lower = c.lower := by
  simp only [Checked.decomposeToVOQC,Checked.lower_decomposeToVOQC2,Checked.lower_decomposeToVOQC1]

theorem raw_freshness_exact (c : Checked 7) (q : Fin 7) :
    c.Fresh q ↔ c.erase.Fresh q.val := Checked.fresh_erase_iff q c

/-- npar checks and denotes an actual list containing one H at each of four bounded positions. -/
theorem four_hadamards :
    Source.denote 4 (nparSource 4 .h) =
      some (NativeCircuit.matrix [.single 0 (Real.pi/2) 0 Real.pi,
        .single 1 (Real.pi/2) 0 Real.pi,.single 2 (Real.pi/2) 0 Real.pi,
        .single 3 (Real.pi/2) 0 Real.pi]) := by
  exact nparSource_denote 4 .h

def swapEmbedding : Fin 7 ↪ Fin 7 := (Equiv.swap 0 6).toEmbedding

/-- The public raw map retains the compact C4X name and changes its ordered operands literally. -/
theorem raw_map_keeps_named_constructor :
    (Source.app .c4x [0,1,2,3,4]).mapQubits (natMap swapEmbedding) =
      Source.app .c4x [6,1,2,3,4] := rfl

theorem all_fourteen_mapped_accept (theta phi lam : ℝ) :
    (((allNames theta phi lam).map (Source.mapQubits (natMap swapEmbedding))).map
      (fun s => (s.check 7).isSome)) = List.replicate 14 true := rfl

/-- Raw symbolic mapping is checked and compiled to the actual changed native operand list. -/
theorem mapped_actual_native (theta phi lam : ℝ) :
    (((Source.seq (.app (.u3 theta phi lam) [0]) (.app .cx [0,1])).mapQubits
      (natMap swapEmbedding)).check 7).map Checked.lower =
        some [.single 6 theta phi lam,.cnot 6 1 (by decide)] := rfl

/-- Every accepted source tree is also connected to an independently composed intended matrix. -/
theorem intended_reference (c : Checked 7) : c.lower.matrix.val = c.intendedMatrix :=
  Checked.lower_correct c

end SQIRTests.ExtractionGateSet
