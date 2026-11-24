/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.QFTSoundness

/-! # Explicit Hadamard on the symbolic normal-state domain

A general equatorial Phi value has no Boolean symbolic Hadamard inverse.
The positive-precision normal-input bridge below preserves every local scalar
phase and arbitrary product-state spectators.
-/

@[expose] public section
namespace VQO.OQASM
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

theorem Val.hadamard_nor_transition {k : Nat} (bit : Bool) (phase : Phase k) (hk : 0 < k) :
    (qubitUnitary Qubit.H).val.mulVec (Val.nor bit phase).amplitude =
      (State.hadamard (Val.nor bit phase)).amplitude := by
  have he : (Val.nor bit phase).amplitude = Phase.factor phase • Pi.single bit (1 : ℂ) := by
    funext out
    simp [Val.amplitude, Pi.single_apply, mul_ite]
  rw [he, Matrix.mulVec_smul]
  funext out
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] using
    hadamard_nor_entry bit out phase hk

/-- H also acts exactly on the symbolic images of normal inputs (the ± basis). -/
theorem Val.hadamard_image_transition {k : Nat} (bit : Bool) (phase : Phase k) (hk : 0 < k) :
    (qubitUnitary Qubit.H).val.mulVec (State.hadamard (.nor bit phase)).amplitude =
      (Val.nor bit phase).amplitude := by
  rw [← Val.hadamard_nor_transition bit phase hk, Matrix.mulVec_mulVec,
    ← Matrix.UnitaryGroup.mul_val, ← qubitUnitary_mul, Qubit.H_sq,
    qubitUnitary_one, Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]

/-- Actual native U3(π/2,0,π), with the complete source value and spectators. -/
theorem compile_hadamard_correct {k r : Nat} {sizes : Fin r → Nat}
    (layout : Layout sizes) (p : Pos sizes) (s : State k sizes)
    (bit : Bool) (phase : Phase k) (hs : s p = .nor bit phase) (hk : 0 < k) :
    ((SymbolicNative.Circuit.realize
      [SymbolicNative.Gate.single (layout p) (1/2) 0 1]).matrix).val.mulVec
        (State.denote layout s) =
      State.denote layout (Function.update s p (State.hadamard (s p))) := by
  have h := State.local_transition layout s p (State.hadamard (.nor bit phase))
    (qubitUnitary Qubit.H) (by rw [hs]; exact Val.hadamard_nor_transition bit phase hk)
  have hhalf : (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 := by ring
  simpa [SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
    SymbolicNative.angle, NativeCircuit.matrix, NativeGate.matrix, hhalf, Qubit.U3_H, hs] using h

theorem compile_hadamard_image_correct {k r : Nat} {sizes : Fin r → Nat}
    (layout : Layout sizes) (p : Pos sizes) (s : State k sizes)
    (bit : Bool) (phase : Phase k) (hs : s p = State.hadamard (.nor bit phase)) (hk : 0 < k) :
    ((SymbolicNative.Circuit.realize
      [SymbolicNative.Gate.single (layout p) (1/2) 0 1]).matrix).val.mulVec
        (State.denote layout s) =
      State.denote layout (Function.update s p (State.hadamard (s p))) := by
  have h := State.local_transition layout s p (.nor bit phase)
    (qubitUnitary Qubit.H) (by rw [hs]; exact Val.hadamard_image_transition bit phase hk)
  have hhalf : (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 := by ring
  simpa [SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
    SymbolicNative.angle, NativeCircuit.matrix, NativeGate.matrix, hhalf, Qubit.U3_H, hs,
    State.hadamard_nor_inverse hk bit phase] using h

end VQO.OQASM
