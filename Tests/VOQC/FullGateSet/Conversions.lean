/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.FullGateSet.RotationBasis

/-! # Named basis conversion, lossless checking and exact rational-domain regressions -/

@[expose] public section
namespace VOQCTests.GateSets
open SQIR VOQC

def wire (q : Fin 5) : VOQC.Operands 5 1 := Extraction.Operands.singleton q

def nonadjacentCCX : VOQC.RawApplication Full.Gate := .app .ccx [4,1,3]

theorem accepts_three_distinct_operands : (nonadjacentCCX.check 5).isSome = true := by decide

theorem rejects_wrong_arity :
    ((.app Full.Gate.ccx [4,1] : VOQC.RawApplication Full.Gate).check 5).isSome = false := by decide

theorem rejects_alias :
    ((.app Full.Gate.swap [4,4] : VOQC.RawApplication Full.Gate).check 5).isSome = false := by decide

theorem rejects_out_of_range :
    ((.app Full.Gate.cx [5,1] : VOQC.RawApplication Full.Gate).check 5).isSome = false := by decide

/-- The Full→IBM→Full bridge holds for every real-parameter program, without rationalization. -/
theorem all_real_roundtrip (c : Full.Circuit 5) :
    Full.matrix (Full.ofIBM (Full.toIBM c)) = Full.matrix c := Full.ofIBM_toIBM_matrix c

/-- Source Y retains its negative imaginary off-diagonal amplitude at a nonadjacent position. -/
theorem source_Y_phase :
    (Full.lowerApp .y (wire 4)).matrix.val
      (fun _ => false) (Function.update (fun _ => false) 4 true) = -Complex.I := by
  rw [Full.lowerApp_correct]
  simp [Full.intendedAppMatrix,Full.singleMatrix,wire,Extraction.Operands.singleton,
    Extraction.Operands.at,Matrix.unitaryAt_apply,qubitUnitary,Qubit.Y,finTwoEquiv]
  funext j
  simp [j.property]

noncomputable def rationalPhase : Full.Circuit 5 := [.app (.rzq (1/3)) (wire 4)]

theorem rationalPhase_accepted : (Full.toRzQ rationalPhase).isSome = true := by
  rw [Full.toRzQ_isSome]
  intro g hg
  have he : g = PhaseGate.phase (((1/3 : ℚ) : ℝ)*Real.pi) 4 := by
    simpa [rationalPhase,Full.toPhase,Full.toPhaseApp,wire,Extraction.Operands.singleton,
      Extraction.Operands.at] using hg
  subst g
  exact ⟨1/3,rfl⟩

noncomputable def irrationalPhase : Full.Circuit 5 := [.app (.rz (Real.sqrt 2*Real.pi)) (wire 4)]

/-- An irrational source angle is explicitly refused; it is never silently rounded. -/
theorem irrationalPhase_rejected : Full.toRzQ irrationalPhase = none := by
  classical
  have hn : ¬ Full.RationalDomain irrationalPhase := by
    intro h
    apply sqrt_two_pi_not_rationalPiAngle
    exact h (.phase (Real.sqrt 2*Real.pi) 4) (by simp [irrationalPhase,Full.toPhase,
      Full.toPhaseApp,wire,Extraction.Operands.singleton,Extraction.Operands.at])
  simp [Full.toRzQ,hn]

/-- Successful conversion retains the complete arbitrary-input density channel. -/
theorem rational_conversion_channel (c : Full.Circuit 5) (out : SQIR.Circuit 5)
    (h : Full.toRzQ c = some out) :
    (Full.toProgram c).channel = out.toProgram.channel := (Full.toRzQ_correct c h).channel_eq

theorem rational_reverse_keeps_all_CNOTs (c : SQIR.Circuit 5) :
    nativeCnotEdges (Full.lower (Full.ofRzQ c)) = nativeCnotEdges c.toNative := Full.ofRzQ_edges c

end VOQCTests.GateSets
