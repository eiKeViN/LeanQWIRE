/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VOQC.Main.Embedding

/-! # Smaller logical circuits on larger physical registers -/

namespace VOQCTests.MainEmbedding
open SQIR VOQC

def sample (theta phi lam : ℝ) : Full.Circuit 2 :=
  [.app .cx ⟨[1,0],rfl,by simp,by decide⟩,
    .app (.u3 theta phi lam) (Extraction.Operands.singleton 0)]

def operands {n : Nat} (c : Full.Circuit n) : List (List Nat) :=
  c.map (fun a => match a with | .app _ qs => qs.values)

-- Right padding preserves literal source operands; left padding shifts both CNOT endpoints.
example (theta phi lam : ℝ) :
    (Main.cast (sample theta phi lam) 5).map operands = some [[1,0],[0]] := by
  rw [Main.cast_add (sample theta phi lam) 3]
  rfl

example (theta phi lam : ℝ) :
    operands (GateList.mapQubits (Fin.natAddEmb 3) (sample theta phi lam)) = [[4,3],[3]] := rfl

example (theta phi lam : ℝ) : (Main.cast (sample theta phi lam) 1).isNone = true := by
  rfl

example (theta phi lam : ℝ) : (Main.cast (sample theta phi lam) 5).isSome = true :=
  Main.cast_isSome_of_le _ (by decide)

-- Every exact real parameter survives the actual checker, not a re-synthesized approximation.
example (theta phi lam : ℝ) (out : Full.Circuit 5)
    (h : Main.cast (sample theta phi lam) 5 = some out) :
    eraseList out = eraseList (sample theta phi lam) := Main.cast_lossless _ h

example {m : Nat} (c : Full.Circuit m) (k : Nat) (out : Full.Circuit (m+k))
    (h : Main.cast c (m+k) = some out) (x y : Register (m+k)) :
    (Full.matrix out).val x y =
      (Full.matrix c).val ((Register.splitAdd m k x).1) ((Register.splitAdd m k y).1) *
        (if (Register.splitAdd m k x).2 = (Register.splitAdd m k y).2 then 1 else 0) := by
  rw [Main.cast_add_matrix c k h]
  simp only [Matrix.unitaryTransport_apply,Matrix.unitaryTensor_apply,
    Matrix.UnitaryGroup.one_val,Matrix.one_apply]

-- Empty width also embeds into the identity on an arbitrary spectator register.
example (k : Nat) (out : Full.Circuit k) (h : Main.cast ([] : Full.Circuit 0) k = some out) :
    Full.matrix out = 1 := by
  have hl := Main.cast_length ([] : Full.Circuit 0) h
  have hz : out = [] := List.eq_nil_of_length_eq_zero hl
  rw [hz]
  rfl

-- The smaller-register frontend is linked all the way to real physical output,
-- with no caller-supplied routing success assumption.
example (theta phi lam : ℝ) (graph : ConnectivityGraph 5)
    (hg : graph.toSimpleGraph.Preconnected) (lay : Layout 5) :
    ∃ out : Main.MappedCircuit 5,
      Main.routeAndDecomposeWiden 3 graph (sample theta phi lam) lay = some out ∧
      Full.matrix out.gates * Layout.matrix lay = Layout.matrix out.layout *
        Matrix.unitaryTransport (Register.splitAdd 2 3)
          (Matrix.unitaryTensor (Full.matrix (sample theta phi lam)) 1) ∧
      Main.FullRespects (fun a b => graph.edge a b = true) out.gates :=
  Main.routeAndDecomposeWiden_total 3 graph hg (sample theta phi lam) lay

end VOQCTests.MainEmbedding
