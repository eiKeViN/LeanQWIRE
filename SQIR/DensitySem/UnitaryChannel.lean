/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Program

/-! # The CP/TP density-channel bridge for unitary programs
-/

@[expose] public section
namespace SQIR
/-- Density semantics acts on all matrices, with no normalization or separability restriction. -/
noncomputable def UnitaryProgram.channel {n : Nat} (p : UnitaryProgram n) :
    MatrixMap (Register n) (Register n) ℂ := MatrixMap.conj p.matrix.val

/-- The unitary-program channel is completely positive. -/
theorem UnitaryProgram.channel_isCompletelyPositive {n : Nat} (p : UnitaryProgram n) :
    p.channel.IsCompletelyPositive := MatrixMap.congruence_CP p.matrix.val

/-- The unitary-program channel is trace preserving. -/
theorem UnitaryProgram.channel_isTracePreserving {n : Nat} (p : UnitaryProgram n) :
    p.channel.IsTracePreserving := by
  intro ρ
  change Matrix.trace (p.matrix.val * ρ * p.matrix.val.conjTranspose) = ρ.trace
  rw [Matrix.trace_mul_cycle]
  have hU : p.matrix.val.conjTranspose * p.matrix.val = 1 := p.matrix.2.1
  rw [hU, Matrix.one_mul]

end SQIR
