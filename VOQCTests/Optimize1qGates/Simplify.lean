/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Optimize1qGates.Simplify

/-! # Source one-qubit simplification branch regressions

The actual output words exercise every source branch, including nonprincipal polar angles whose
matrix scalar cannot be dropped under exact amplitude equality. Generic contracts cover all
register widths and real parameters, and directed CNOT order is checked on a mixed example.
-/

@[expose] public section
namespace VOQCTests.Simplify1qGates
open SQIR VOQC
set_option backward.isDefEq.respectTransparency false

 theorem phase_identity : simplifyNativeGate (.single (0 : Fin 3) 0 0 (2*Real.pi))=[] := by
  simp [simplifyNativeGate]

 theorem u3_to_phase : simplifyNativeGate (.single (1 : Fin 3) (2*Real.pi) 0 Real.pi)=
    [.single 1 0 0 Real.pi] := by norm_num [simplifyNativeGate]

 theorem u3_to_identity : simplifyNativeGate (.single (1 : Fin 3) (2*Real.pi) 0 0)=[] := by
  simp [simplifyNativeGate]

 theorem positive_sine : simplifyNativeGate (.single (2 : Fin 3) (Real.pi/2) 1 2)=
    [.single 2 (Real.pi/2) 1 2] := by simp [simplifyNativeGate]

 theorem negative_sine : simplifyNativeGate (.single (2 : Fin 3) (-(Real.pi/2)) 1 2)=
    [.single 2 (Real.pi/2) (1+Real.pi) (2-Real.pi)] := by norm_num [simplifyNativeGate]

 theorem nonprincipal_sine : simplifyNativeGate (.single (2 : Fin 3) (2*Real.pi+Real.pi/2) 1 2)=
    [.single 2 (Real.pi/2) 1 2] := by
  simp [simplifyNativeGate,Real.sin_add,Real.cos_add]

 theorem ordinary_u3 : simplifyNativeGate (.single (0 : Fin 3) Real.pi 1 2)=
    [.single 0 Real.pi 1 2] := by norm_num [simplifyNativeGate]

 theorem ordinary_phase : simplifyNativeGate (.single (0 : Fin 3) 0 0 Real.pi)=
    [.single 0 0 0 Real.pi] := by norm_num [simplifyNativeGate]

/-- A polar angle of two pi is minus identity; its scalar is required in the soundness contract. -/
theorem nonprincipal_scalar : (Qubit.U3 (2*Real.pi) 0 0).val 0 0=(-1 : ℂ) := by
  rw [Qubit.U3_zero_zero,show 2*Real.pi/2=Real.pi by ring,Real.cos_pi]
  norm_num

 theorem nonprincipal_not_exact_identity : Qubit.U3 (2*Real.pi) 0 0≠1 := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup Qubit ℂ => U.val 0 0) h
  rw [nonprincipal_scalar] at he
  norm_num at he

 noncomputable def mixed : NativeCircuit 3 :=
  [.single 0 0 0 (2*Real.pi),.cnot 0 1 (by decide),
   .single 1 (2*Real.pi) 0 Real.pi,.cnot 1 2 (by decide),
   .single 2 (-(Real.pi/2)) 1 2,.cnot 2 0 (by decide)]

 theorem mixed_output : simplifyNative1q mixed =
    [.cnot 0 1 (by decide),.single 1 0 0 Real.pi,.cnot 1 2 (by decide),
      .single 2 (Real.pi/2) (1+Real.pi) (2-Real.pi),.cnot 2 0 (by decide)] := by
  norm_num [simplifyNative1q,mixed,simplifyNativeGate]

 theorem mixed_edges : nativeCnotEdges (simplifyNative1q mixed)=[(0,1),(1,2),(2,0)] := by
  rw [simplifyNative1q_cnotEdges]
  rfl

 theorem mixed_shrinks : (simplifyNative1q mixed).length=5 := by rw [mixed_output]; rfl

 theorem arbitrary_width_and_angles {n} (input : NativeCircuit n) :
    NativePhaseEquivalent (simplifyNative1q input) input := simplifyNative1q_correct input

 theorem exact_density_channel {n} (input : NativeCircuit n) :
    (NativeCircuit.toProgram (simplifyNative1q input)).channel=
      (NativeCircuit.toProgram input).channel := simplifyNative1q_channel input

 theorem mapping_preservation {n} (input : NativeCircuit n) (edge : Fin n → Fin n → Prop)
    (h : NativeRespects edge input) : NativeRespects edge (simplifyNative1q input) :=
  simplifyNative1q_respects input edge h

 theorem empty_result : simplifyNative1q ([] : NativeCircuit 0)=[] := rfl

end VOQCTests.Simplify1qGates
