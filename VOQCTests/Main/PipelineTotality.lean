/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import VOQC.Main.PipelineTotality

@[expose] public section
namespace VOQCTests.MainPipelineTotality
open VOQC

example {n} (g : ConnectivityGraph n) (hg : g.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    (Main.optimizeAndMapAvailable g c).isSome = true := Main.optimizeAndMapAvailable_isSome g hg c

example {n} (g : ConnectivityGraph n) (hg : g.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    (Main.optimizeAndMap g c).isSome = true ↔ Full.RationalDomain c := Main.optimizeAndMap_isSome g hg c

private noncomputable def irrationalPhase : Full.Circuit 1 :=
  [.app (.rz (Real.sqrt 2*Real.pi)) (SQIR.Extraction.Operands.singleton 0)]

private theorem irrationalPhase_outside_domain : ¬ Full.RationalDomain irrationalPhase := by
  intro h
  apply sqrt_two_pi_not_rationalPiAngle
  exact h (.phase (Real.sqrt 2*Real.pi) 0) (by simp [irrationalPhase,Full.toPhase,
    Full.toPhaseApp,SQIR.Extraction.Operands.singleton,SQIR.Extraction.Operands.at])

private theorem connected : (ConnectivityGraph.line 1).toSimpleGraph.Preconnected := by
  rw [ConnectivityGraph.line_toSimpleGraph]
  exact SimpleGraph.preconnected_pathGraph 1

/-- An actual irrational input is accepted by the proved fallback workflow. -/
example : (Main.optimizeAndMapAvailable (ConnectivityGraph.line 1) irrationalPhase).isSome = true :=
  Main.optimizeAndMapAvailable_isSome _ connected _

/-- The strict workflow rejects that same input rather than rounding its angle. -/
example : Main.optimizeAndMap (ConnectivityGraph.line 1) irrationalPhase = none := by
  have hn : (Main.optimizeAndMap (ConnectivityGraph.line 1) irrationalPhase).isSome ≠ true := by
    intro h
    exact irrationalPhase_outside_domain ((Main.optimizeAndMap_isSome _ connected _).mp h)
  cases h : Main.optimizeAndMap (ConnectivityGraph.line 1) irrationalPhase with
  | none => rfl
  | some out => simp [h] at hn

example {n} (g : ConnectivityGraph n) (hg : g.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    ∃ out, Main.optimizeAndMapAvailable g c = some out ∧
      (∃ z : ℂ,z * star z = 1 ∧
        (Full.matrix out.gates * Layout.matrix (Main.greedyLayout c g)).val =
          z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      Main.FullRespects (fun a b => g.edge a b = true) out.gates :=
  Main.optimizeAndMapAvailable_total g hg c

end VOQCTests.MainPipelineTotality
