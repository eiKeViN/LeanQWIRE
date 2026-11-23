/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.SwapRoute.Checked
public import VOQC.SwapRoute.Cleanup
public import VOQC.SwapRoute.Decomposition

/-! # Checked routing, SWAP/CNOT cleanup, and directed native decomposition -/

@[expose] public section
namespace VOQC
open SQIR
variable {U : Type}

/-- Clean up source mapping instructions before decomposing SWAPs and reverse CNOTs. -/
def decomposeSwapsAndCnots {n : Nat} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) : Option (MapCircuit U n) :=
  decomposeMapping graph hadamard (cancelCnotsWithSwaps input)

theorem decomposeSwapsAndCnots_sound (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = qubitUnitary Qubit.H) {n : Nat} (graph : ConnectivityGraph n)
    (input out : MapCircuit U n) (h : decomposeSwapsAndCnots graph hadamard input = some out) :
    out.matrix eval = input.matrix eval ∧ RespectsDirected graph out := by
  have hs := decomposeMapping_sound eval hadamard hH graph (cancelCnotsWithSwaps input) out h
  exact ⟨hs.1.trans (cancelCnotsWithSwaps_sound eval input),hs.2⟩

/-- The full physical mapping pipeline, retaining the final logical-to-physical layout. -/
def routeAndDecompose {n : Nat} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (lay : Layout n) : Option (Mapped U n) := do
  let routed ← swapRoute graph input lay
  let native ← decomposeSwapsAndCnots graph hadamard routed.gates
  pure ⟨native,routed.layout⟩

/-- Accepted output has exact framed semantics and satisfies every directed hardware edge. -/
theorem routeAndDecompose_sound (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = qubitUnitary Qubit.H) {n : Nat} (graph : ConnectivityGraph n)
    (input : MapCircuit U n) (lay : Layout n) (out : Mapped U n)
    (h : routeAndDecompose graph hadamard input lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout * input.matrix eval ∧
      RespectsDirected graph out.gates := by
  unfold routeAndDecompose at h
  cases hr : swapRoute graph input lay with
  | none => simp [hr,Option.bind_eq_bind] at h
  | some routed =>
    simp only [hr,Option.bind_eq_bind,Option.bind_some] at h
    cases hn : decomposeSwapsAndCnots graph hadamard routed.gates with
    | none => simp [hn] at h
    | some native =>
      simp only [hn,Option.bind_some,Option.pure_def,Option.some.injEq] at h
      subst out
      have hs := swapRoute_sound eval graph input lay routed hr
      have hd := decomposeSwapsAndCnots_sound eval hadamard hH graph routed.gates native hn
      exact ⟨by simpa only [hd.1] using hs.1,hd.2⟩

end VOQC
