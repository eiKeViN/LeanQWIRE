/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.Basic

/-! # Source phase-based X-axis rotations and controlled rotations

RTX uses H;U1(r);H with its exact retained global phase. It is not substituted with the
SU(2)-normalized Rx convention. CRTX uses the pinned five-gate CU1 decomposition internally.
-/

@[expose] public section
namespace SQIR.Decompositions

noncomputable def RTX {n : Nat} (r : ℝ) (q : Fin n) : NativeCircuit n :=
  [.single q (Real.pi / 2) 0 Real.pi, .single q 0 0 r,
    .single q (Real.pi / 2) 0 Real.pi]

noncomputable def CRTX {n : Nat} (r : ℝ) (c t : Fin n) (hct : c ≠ t) : NativeCircuit n :=
  [.single t (Real.pi / 2) 0 Real.pi] ++ CU1 r c t hct ++
    [.single t (Real.pi / 2) 0 Real.pi]

@[simp] theorem RTX_length {n} (r : ℝ) (q : Fin n) : (RTX r q).length = 3 := rfl
@[simp] theorem CRTX_length {n} (r : ℝ) (c t : Fin n) (hct : c ≠ t) :
    (CRTX r c t hct).length = 7 := by simp [CRTX]

@[simp] theorem RTX_fresh {n} (r : ℝ) (q w : Fin n) :
    (RTX r q).Fresh w ↔ w ≠ q := by
  simp [RTX, NativeCircuit.fresh_cons, native_single_fresh]

@[simp] theorem CRTX_fresh {n} (r : ℝ) (c t w : Fin n) (hct : c ≠ t) :
    (CRTX r c t hct).Fresh w ↔ w ≠ c ∧ w ≠ t := by
  simp [CRTX, NativeCircuit.fresh_append, NativeCircuit.fresh_cons, native_single_fresh]

end SQIR.Decompositions
