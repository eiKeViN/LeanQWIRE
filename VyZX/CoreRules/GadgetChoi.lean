/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ChoiJamiolkowski
public import VyZX.CoreRules.GadgetRules

/-! # Scalar gadgets commute with process/state bending

These cross-component bridges preserve zero scalars and every complex phase.
-/
@[expose] public section
namespace VyZX.ZX

theorem scale_procToState {n m : Nat} (c : ℂ) (d : ZX n m) :
    Exact (scale c d).procToState (scale c d.procToState) := by
  simp only [Exact, denote_procToState, denote_scale, vectorize_smul]

theorem scale_stateToProc {n m : Nat} (c : ℂ) (s : ZX 0 (n + m)) :
    Exact (scale c s).stateToProc (scale c s.stateToProc) := by
  simp only [Exact, denote_stateToProc, denote_scale, unvectorize_smul]

end VyZX.ZX
