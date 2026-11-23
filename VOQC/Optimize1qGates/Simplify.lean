/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Optimize1qGates.NativePhaseEquivalence
public import VOQC.MappingConstraints.Native
public import ForPhyslib.QuantumInfo.States.Pure.RotationSimplification

/-! # Source trigonometric one-qubit simplification

Each branch emits actual U1/U2/U3 parameters in native U3/CNOT syntax. Equality tests on exact
reals are mathematical and noncomputable; no floating-point approximation is claimed. The
half-angle global scalar is witnessed explicitly, and all directed CNOTs remain in their order.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

/-- Source U1 elimination and U3-to-U1/U2 specialization, expressed as actual native leaves. -/
noncomputable def simplifyNativeGate {n} : NativeGate n → NativeCircuit n
  | .cnot c t hct => [.cnot c t hct]
  | .single q θ φ lam => by
    classical
    exact if Real.cos θ=1 then
      if Real.cos (φ+lam)=1 then [] else [.single q 0 0 (φ+lam)]
    else if Real.sin θ=1 then [.single q (Real.pi/2) φ lam]
    else if Real.sin θ= -1 then [.single q (Real.pi/2) (φ+Real.pi) (lam-Real.pi)]
    else [.single q θ φ lam]

noncomputable def simplifyNative1q {n} (c : NativeCircuit n) : NativeCircuit n :=
  c.flatMap simplifyNativeGate

/-- A local scalar equality lifts to any physical wire in an arbitrary-width register. -/
theorem nativeSingle_scalar {n} (q : Fin n) (θ φ lam θ' φ' lam' : ℝ)
    (z : ℂ) (hz : z*star z=1)
    (he : (Qubit.U3 θ φ lam).val=z • (Qubit.U3 θ' φ' lam').val) :
    NativePhaseEquivalent [.single q θ φ lam] [.single q θ' φ' lam'] := by
  refine ⟨z,hz,?_⟩
  simp only [NativeCircuit.toProgram_matrix,NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,
    one_mul,NativeGate.matrix]
  have hb : (qubitUnitary (Qubit.U3 θ φ lam)).val=
      z • (qubitUnitary (Qubit.U3 θ' φ' lam')).val := by
    ext i j
    exact congrArg (fun M => M (finTwoEquiv.symm i) (finTwoEquiv.symm j)) he
  ext x y
  simp only [Matrix.unitaryAt_apply,hb,Matrix.smul_apply,smul_eq_mul]
  ring

 theorem nativePhase_cos_eq_one {n} (q : Fin n) (a : ℝ) (ha : Real.cos a=1) :
    NativePhaseEquivalent [.single q 0 0 a] [] := by
  apply NativePhaseEquivalent.of_matrix_eq
  simp only [NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,one_mul,NativeGate.matrix,
    Qubit.U3_phase,Qubit.phase_eq_one_of_cos_eq_one a ha,qubitUnitary_one,Matrix.unitaryAt_one]

 theorem nativeU3_cos_eq_one {n} (q : Fin n) (θ φ lam : ℝ) (hc : Real.cos θ=1) :
    NativePhaseEquivalent [.single q θ φ lam] [.single q 0 0 (φ+lam)] := by
  apply nativeSingle_scalar q θ φ lam 0 0 (φ+lam) (Real.cos (θ/2) : ℂ)
    (Qubit.cos_half_unit_of_cos_eq_one θ hc)
  simpa only [Qubit.U3_phase] using Qubit.U3_cos_eq_one_val θ φ lam hc

 theorem nativeU3_sin_eq_one {n} (q : Fin n) (θ φ lam : ℝ) (hs : Real.sin θ=1) :
    NativePhaseEquivalent [.single q θ φ lam] [.single q (Real.pi/2) φ lam] :=
  nativeSingle_scalar q θ φ lam (Real.pi/2) φ lam _
    (Qubit.sqrt_two_half_unit θ (Qubit.half_angles_of_sin_eq_one θ hs).2)
    (Qubit.U3_sin_eq_one_val θ φ lam hs)

 theorem nativeU3_sin_eq_neg_one {n} (q : Fin n) (θ φ lam : ℝ) (hs : Real.sin θ= -1) :
    NativePhaseEquivalent [.single q θ φ lam]
      [.single q (Real.pi/2) (φ+Real.pi) (lam-Real.pi)] :=
  nativeSingle_scalar q θ φ lam (Real.pi/2) (φ+Real.pi) (lam-Real.pi) _
    (Qubit.sqrt_two_half_unit θ (Qubit.half_angles_of_sin_eq_neg_one θ hs).2)
    (Qubit.U3_sin_eq_neg_one_val θ φ lam hs)

 theorem simplifyNativeGate_correct {n} (g : NativeGate n) :
    NativePhaseEquivalent (simplifyNativeGate g) [g] := by
  classical
  cases g with
  | cnot c t hct => exact NativePhaseEquivalent.refl _
  | single q θ φ lam =>
    simp only [simplifyNativeGate]
    split_ifs with hc hsum hp hn
    · exact ((nativeU3_cos_eq_one q θ φ lam hc).trans
        (nativePhase_cos_eq_one q (φ+lam) hsum)).symm
    · exact (nativeU3_cos_eq_one q θ φ lam hc).symm
    · exact (nativeU3_sin_eq_one q θ φ lam hp).symm
    · exact (nativeU3_sin_eq_neg_one q θ φ lam hn).symm
    · exact NativePhaseEquivalent.refl _

/-- Every input list has a witnessed unit scalar relating its actual emitted native matrix. -/
theorem simplifyNative1q_correct {n} (c : NativeCircuit n) :
    NativePhaseEquivalent (simplifyNative1q c) c := by
  induction c with
  | nil => exact NativePhaseEquivalent.refl _
  | cons g tail ih =>
    exact (simplifyNativeGate_correct g).append ih

 theorem simplifyNativeGate_length_le {n} (g : NativeGate n) : (simplifyNativeGate g).length ≤ 1 := by
  classical
  cases g with
  | cnot => rfl
  | single => simp only [simplifyNativeGate]; split_ifs <;> simp

 theorem simplifyNative1q_length_le {n} (c : NativeCircuit n) :
    (simplifyNative1q c).length ≤ c.length := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    simp only [simplifyNative1q,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    have h := simplifyNativeGate_length_le g
    omega

 theorem simplifyNativeGate_cnotEdges {n} (g : NativeGate n) :
    nativeCnotEdges (simplifyNativeGate g)=nativeCnotEdges [g] := by
  classical
  cases g with
  | cnot => rfl
  | single => simp only [simplifyNativeGate]; split_ifs <;> rfl

/-- All directed CNOT edges, their orientation, multiplicity and order are preserved exactly. -/
theorem simplifyNative1q_cnotEdges {n} (c : NativeCircuit n) :
    nativeCnotEdges (simplifyNative1q c)=nativeCnotEdges c := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    change nativeCnotEdges (simplifyNativeGate g ++ simplifyNative1q tail)=_
    rw [nativeCnotEdges_append,simplifyNativeGate_cnotEdges,ih]
    cases g <;> rfl

 theorem simplifyNative1q_respects {n} (c : NativeCircuit n) (edge : Fin n → Fin n → Prop)
    (hc : NativeRespects edge c) : NativeRespects edge (simplifyNative1q c) :=
  nativeRespects_of_edges edge (simplifyNative1q_cnotEdges c).symm hc

 theorem simplifyNative1q_channel {n} (c : NativeCircuit n) :
    (NativeCircuit.toProgram (simplifyNative1q c)).channel=(NativeCircuit.toProgram c).channel :=
  UnitaryProgram.PhaseEquivalent.channel_eq (simplifyNative1q_correct c)

end VOQC
