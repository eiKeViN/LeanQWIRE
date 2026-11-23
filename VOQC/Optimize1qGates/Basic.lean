/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.FullGateSet.RotationBasis
public import VOQC.Optimize1qGates.NativePhaseEquivalence
public import ForPhyslib.QuantumInfo.States.Pure.EulerAngles
public import VOQC.MappingConstraints.Native
public import VOQC.Optimize1qGates.Simplify

/-! # General real-angle one-qubit gate composition

The pass follows the next instruction on a selected wire across untouched gates. It merges two
genuine U3 leaves using deterministic Euler synthesis and stops at a CNOT using that wire.
Correctness retains an explicit unit global scalar, so the resulting density channel is exact.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem native_single_commute_fresh_gate {n} (q : Fin n) (U : Matrix.unitaryGroup Bool ℂ)
    (g : NativeGate n) (hg : g.Fresh q) : Commute (Matrix.unitaryAt q U) g.matrix := by
  cases g with
  | single r theta phi lam =>
    have hqr : q ≠ r := by simpa [NativeGate.Fresh,NativeGate.support] using hg
    exact Matrix.unitaryAt_commute hqr U _
  | cnot c t hct =>
    have hs : q ≠ c ∧ q ≠ t := by simpa [NativeGate.Fresh,NativeGate.support] using hg
    apply Matrix.unitaryAt_permutation_commute q U (Register.cnot c t hct)
    · intro x; simp [Register.cnot,hs.2]
    · intro x b
      funext r
      by_cases hr : r = t
      · subst r; simp [Register.cnot,hs.1.symm,hs.2.symm]
      · simp [Register.cnot,Function.update_apply,hr]

theorem native_single_commute_fresh {n} (q : Fin n) (U : Matrix.unitaryGroup Bool ℂ)
    (c : NativeCircuit n) (hc : c.Fresh q) : Commute (Matrix.unitaryAt q U) c.matrix := by
  induction c with
  | nil => exact Commute.one_right _
  | cons g tail ih =>
    have hs := (NativeCircuit.fresh_cons q g tail).mp hc
    exact (ih hs.2).mul_right (native_single_commute_fresh_gate q U g hs.1)

structure NextNativeSingle {n} (q : Fin n) (input : NativeCircuit n) where
  before : NativeCircuit n
  theta : ℝ
  phi : ℝ
  lam : ℝ
  rest : NativeCircuit n
  reconstruct : input = before ++ .single q theta phi lam :: rest
  fresh : before.Fresh q

def pushNativeSingle {n} (q : Fin n) (g : NativeGate n) (tail : NativeCircuit n)
    (hg : g.Fresh q) (m : NextNativeSingle q tail) : NextNativeSingle q (g::tail) where
  before := g::m.before
  theta := m.theta
  phi := m.phi
  lam := m.lam
  rest := m.rest
  reconstruct := congrArg (List.cons g) m.reconstruct
  fresh := (NativeCircuit.fresh_cons q g m.before).mpr ⟨hg,m.fresh⟩

/-- First-reference search: a CNOT touching the selected position is a true barrier. -/
def nextNativeSingle {n} (q : Fin n) : (input : NativeCircuit n) → Option (NextNativeSingle q input)
  | [] => none
  | .single r theta phi lam :: tail =>
    if hr : r = q then by
      subst r
      exact some ⟨[],theta,phi,lam,tail,rfl,by simp⟩
    else (nextNativeSingle q tail).map (pushNativeSingle q (.single r theta phi lam) tail
      (by simpa [NativeGate.Fresh,NativeGate.support] using Ne.symm hr))
  | .cnot c t hct :: tail =>
    if hq : q = c ∨ q = t then none
    else (nextNativeSingle q tail).map (pushNativeSingle q (.cnot c t hct) tail
      (by simpa [NativeGate.Fresh,NativeGate.support,not_or] using hq))

private theorem mergeNativeSingle {n} (q : Fin n) (a b c d e f : ℝ) :
    NativePhaseEquivalent [.single q a b c,.single q d e f]
      [.single q (Qubit.composeU3 a b c d e f).theta (Qubit.composeU3 a b c d e f).phi
        (Qubit.composeU3 a b c d e f).lam] := by
  let p := Qubit.composeU3 a b c d e f
  refine ⟨UnitaryProgram.phaseScalar p.phase,UnitaryProgram.phaseScalar_unit _,?_⟩
  simp only [NativeCircuit.toProgram_matrix,NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,
    one_mul,NativeGate.matrix,←Matrix.unitaryAt_mul,←qubitUnitary_mul]
  have he := Qubit.composeU3_val a b c d e f
  have hb : (qubitUnitary (Qubit.U3 d e f * Qubit.U3 a b c)).val =
      UnitaryProgram.phaseScalar p.phase • (qubitUnitary (Qubit.U3 p.theta p.phi p.lam)).val := by
    ext i j
    exact congrArg (fun M => M (finTwoEquiv.symm i) (finTwoEquiv.symm j)) he
  ext x y
  simp only [Matrix.unitaryAt_apply,hb,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Fuel bounds the number of visits; the default supplies the original native instruction count. -/
noncomputable def optimizeNative1qFuel {n} : Nat → NativeCircuit n → NativeCircuit n
  | 0,c => c
  | _+1,[] => []
  | fuel+1,.single q a b c :: tail =>
    match nextNativeSingle q tail with
    | none => .single q a b c :: optimizeNative1qFuel fuel tail
    | some m =>
      let p := Qubit.composeU3 a b c m.theta m.phi m.lam
      optimizeNative1qFuel fuel (.single q p.theta p.phi p.lam :: m.before ++ m.rest)
  | fuel+1,.cnot c t hct :: tail => .cnot c t hct :: optimizeNative1qFuel fuel tail

theorem nextNativeSingle_pull {n} (q : Fin n) (a b c : ℝ) (tail : NativeCircuit n)
    (m : NextNativeSingle q tail) :
    NativeCircuit.matrix (.single q a b c :: tail) =
      NativeCircuit.matrix ([.single q a b c,.single q m.theta m.phi m.lam] ++ m.before ++ m.rest) := by
  conv_lhs => rw [m.reconstruct]
  simp only [NativeCircuit.matrix_cons,NativeCircuit.matrix_append,NativeCircuit.matrix_nil,
    one_mul,mul_assoc]
  have hc := native_single_commute_fresh q (qubitUnitary (Qubit.U3 m.theta m.phi m.lam))
    m.before m.fresh
  exact congrArg (fun U => m.rest.matrix * U) (hc.left_comm _)

theorem optimizeNative1qFuel_correct {n} (fuel : Nat) (c : NativeCircuit n) :
    NativePhaseEquivalent (optimizeNative1qFuel fuel c) c := by
  induction fuel generalizing c with
  | zero => exact NativePhaseEquivalent.refl _
  | succ fuel ih =>
    cases c with
    | nil => exact NativePhaseEquivalent.refl _
    | cons g tail =>
      cases g with
      | cnot a b hab =>
        exact (NativePhaseEquivalent.refl [.cnot a b hab]).append (ih tail)
      | single q a b c =>
        cases hm : nextNativeSingle q tail with
        | none =>
          simpa only [optimizeNative1qFuel,hm,List.singleton_append] using
            (NativePhaseEquivalent.refl [.single q a b c]).append (ih tail)
        | some m =>
          let p := Qubit.composeU3 a b c m.theta m.phi m.lam
          simp only [optimizeNative1qFuel,hm]
          change NativePhaseEquivalent
            (optimizeNative1qFuel fuel (.single q p.theta p.phi p.lam :: m.before ++ m.rest)) _
          apply (ih _).trans
          have he := (mergeNativeSingle q a b c m.theta m.phi m.lam).symm.append
            (NativePhaseEquivalent.refl (m.before ++ m.rest))
          apply he.trans
          exact NativePhaseEquivalent.of_matrix_eq (nextNativeSingle_pull q a b c tail m).symm

theorem optimizeNative1qFuel_length_le {n} (fuel : Nat) (c : NativeCircuit n) :
    (optimizeNative1qFuel fuel c).length ≤ c.length := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    cases c with
    | nil => rfl
    | cons g tail =>
      cases g with
      | cnot a b hab => simpa [optimizeNative1qFuel] using Nat.succ_le_succ (ih tail)
      | single q a b c =>
        cases hm : nextNativeSingle q tail with
        | none => simpa [optimizeNative1qFuel,hm] using Nat.succ_le_succ (ih tail)
        | some m =>
          have hl := congrArg List.length m.reconstruct
          simp only [List.length_append,List.length_cons] at hl
          simpa only [optimizeNative1qFuel,hm] using
            (ih (.single q (Qubit.composeU3 a b c m.theta m.phi m.lam).theta
              (Qubit.composeU3 a b c m.theta m.phi m.lam).phi
              (Qubit.composeU3 a b c m.theta m.phi m.lam).lam :: m.before ++ m.rest)).trans
              (by simp only [List.length_cons,List.length_append]; omega)

theorem optimizeNative1qFuel_edges {n} (fuel : Nat) (c : NativeCircuit n) :
    nativeCnotEdges (optimizeNative1qFuel fuel c) = nativeCnotEdges c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    cases c with
    | nil => rfl
    | cons g tail =>
      cases g with
      | cnot a b hab =>
        simpa [optimizeNative1qFuel,nativeCnotEdges] using
          (congrArg (List.cons (a,b)) (ih tail))
      | single q a b c =>
        cases hm : nextNativeSingle q tail with
        | none => simpa [optimizeNative1qFuel,hm,nativeCnotEdges] using ih tail
        | some m =>
          simp only [optimizeNative1qFuel,hm,ih]
          conv_rhs => rw [show .single q a b c :: tail =
            .single q a b c :: m.before ++ .single q m.theta m.phi m.lam :: m.rest from
              congrArg (List.cons (.single q a b c)) m.reconstruct]
          simp [nativeCnotEdges,List.filterMap_append]

noncomputable def optimizeNative1q {n} (c : NativeCircuit n) : NativeCircuit n :=
  simplifyNative1q (optimizeNative1qFuel c.length c)

theorem optimizeNative1q_correct {n} (c : NativeCircuit n) :
    NativePhaseEquivalent (optimizeNative1q c) c :=
  (simplifyNative1q_correct _).trans (optimizeNative1qFuel_correct _ _)

theorem optimizeNative1q_length_le {n} (c : NativeCircuit n) :
    (optimizeNative1q c).length ≤ c.length :=
  (simplifyNative1q_length_le _).trans (optimizeNative1qFuel_length_le _ _)

theorem optimizeNative1q_edges {n} (c : NativeCircuit n) :
    nativeCnotEdges (optimizeNative1q c) = nativeCnotEdges c := by
  rw [optimizeNative1q,simplifyNative1q_cnotEdges,optimizeNative1qFuel_edges]

noncomputable def IBM.optimize1q {n} (c : IBM.Circuit n) : IBM.Circuit n :=
  IBM.ofNative (optimizeNative1q (IBM.lower c))

theorem IBM.optimize1q_phaseEquivalent {n} (c : IBM.Circuit n) :
    NativePhaseEquivalent (IBM.lower (IBM.optimize1q c)) (IBM.lower c) := by
  simp only [optimize1q,IBM.lower_ofNative]
  exact optimizeNative1q_correct _

theorem IBM.optimize1q_length_le {n} (c : IBM.Circuit n) :
    (IBM.lower (IBM.optimize1q c)).length ≤ (IBM.lower c).length := by
  simp only [optimize1q,IBM.lower_ofNative]
  exact optimizeNative1q_length_le _

theorem IBM.optimize1q_edges {n} (c : IBM.Circuit n) :
    nativeCnotEdges (IBM.lower (IBM.optimize1q c)) = nativeCnotEdges (IBM.lower c) := by
  simp only [optimize1q,IBM.lower_ofNative]
  exact optimizeNative1q_edges _

theorem IBM.optimize1q_respects {n} (edge : Fin n → Fin n → Prop) (c : IBM.Circuit n)
    (h : NativeRespects edge (IBM.lower c)) : NativeRespects edge (IBM.lower (IBM.optimize1q c)) := by
  simpa only [nativeRespects_iff_edges,IBM.optimize1q_edges] using h

end VOQC
