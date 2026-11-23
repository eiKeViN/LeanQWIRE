/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RzQGateSet
public import ForPhyslib.QuantumInfo.States.Pure.RotationBasis
public import SQIR.UnitarySem.ProgramPhaseEquivalence
public import VOQC.MappingConstraints.Native

/-! # Source phase/H basis conversion with an explicit rational domain

First the full basis compiles to H/X/real-phase/CNOT words. Rationalization then accepts exactly
those emitted phase angles with a rational multiple-of-π witness. It never rounds real angles.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

inductive PhaseGate (n : Nat) where
  | h (q : Fin n)
  | x (q : Fin n)
  | phase (angle : ℝ) (q : Fin n)
  | cx (c t : Fin n) (distinct : c ≠ t)

abbrev PhaseCircuit (n : Nat) := List (PhaseGate n)

noncomputable def PhaseGate.toNative {n} : PhaseGate n → NativeGate n
  | .h q => .single q (Real.pi/2) 0 Real.pi
  | .x q => .single q Real.pi 0 Real.pi
  | .phase a q => .single q 0 0 a
  | .cx c t hct => .cnot c t hct

noncomputable def PhaseCircuit.toNative {n} (c : PhaseCircuit n) : NativeCircuit n :=
  List.map PhaseGate.toNative c

@[simp] theorem PhaseCircuit.toNative_append {n} (a b : PhaseCircuit n) :
    toNative (a ++ b) = toNative a ++ toNative b := List.map_append

noncomputable def PhaseCircuit.matrix {n} (c : PhaseCircuit n) := (toNative c).matrix
noncomputable def PhaseCircuit.toProgram {n} (c : PhaseCircuit n) := NativeCircuit.toProgram (toNative c)

@[simp] theorem PhaseCircuit.toProgram_matrix {n} (c : PhaseCircuit n) :
    (toProgram c).matrix = matrix c := NativeCircuit.toProgram_matrix _

noncomputable def PhaseGate.ofSQIR {n} : SQIR.Gate n → PhaseGate n
  | .h q => .h q
  | .x q => .x q
  | .z q => .phase Real.pi q
  | .phase a q => .phase ((a : ℝ)*Real.pi) q
  | .cx c t hct => .cx c t hct

noncomputable def PhaseCircuit.ofSQIR {n} (c : SQIR.Circuit n) : PhaseCircuit n := List.map PhaseGate.ofSQIR c

@[simp] theorem PhaseGate.ofSQIR_toNative {n} (g : SQIR.Gate n) :
    (ofSQIR g).toNative = nativeGateOfGate g := by cases g <;> rfl

@[simp] theorem PhaseCircuit.ofSQIR_toNative {n} (c : SQIR.Circuit n) :
    (ofSQIR c).toNative = c.toNative := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    change (PhaseGate.ofSQIR g).toNative :: (ofSQIR tail).toNative =
      nativeGateOfGate g :: SQIR.Circuit.toNative tail
    rw [PhaseGate.ofSQIR_toNative,ih]

noncomputable def Full.toPhaseApp {n : Nat} : {k : Nat} → Full.Gate k → Operands n k → PhaseCircuit n
  | _, .id,_ => []
  | _, .x,qs => [.x (qs.at 0)]
  | _, .y,qs => [.phase (-(Real.pi/2)) (qs.at 0),.x (qs.at 0),.phase (Real.pi/2) (qs.at 0)]
  | _, .z,qs => [.phase Real.pi (qs.at 0)]
  | _, .h,qs => [.h (qs.at 0)]
  | _, .s,qs => [.phase (Real.pi/2) (qs.at 0)]
  | _, .t,qs => [.phase (Real.pi/4) (qs.at 0)]
  | _, .sdg,qs => [.phase (-(Real.pi/2)) (qs.at 0)]
  | _, .tdg,qs => [.phase (-(Real.pi/4)) (qs.at 0)]
  | _, .rx a,qs => [.h (qs.at 0),.phase a (qs.at 0),.h (qs.at 0)]
  | _, .ry a,qs => [.phase (-(Real.pi/2)) (qs.at 0),.h (qs.at 0),
      .phase a (qs.at 0),.h (qs.at 0),.phase (Real.pi/2) (qs.at 0)]
  | _, .rz a,qs => [.phase a (qs.at 0)]
  | _, .rzq a,qs => [.phase ((a : ℝ)*Real.pi) (qs.at 0)]
  | _, .u1 a,qs => [.phase a (qs.at 0)]
  | _, .u2 phi lam,qs => [.phase (lam-Real.pi) (qs.at 0),.h (qs.at 0),.phase phi (qs.at 0)]
  | _, .u3 theta phi lam,qs => [.phase (lam-Real.pi/2) (qs.at 0),.h (qs.at 0),
      .phase theta (qs.at 0),.h (qs.at 0),.phase (phi+Real.pi/2) (qs.at 0)]
  | _, .cx,qs => [.cx (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]
  | _, .cz,qs => [.h (qs.at 1),.cx (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide)),.h (qs.at 1)]
  | _, .swap,qs => [.cx (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide)),
      .cx (qs.at 1) (qs.at 0) (qs.ne 1 0 (by decide)),
      .cx (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]
  | _, .ccx,qs => PhaseCircuit.ofSQIR (nativeToffoli (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))
  | _, .ccz,qs => PhaseCircuit.ofSQIR (toffoliMiddle (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))

noncomputable def Full.phaseCorrection {k} : Full.Gate k → ℝ
  | .rx a | .ry a | .u3 a _ _ => -a/2
  | _ => 0

noncomputable def Full.toPhase {n} (c : Full.Circuit n) : PhaseCircuit n :=
  c.flatMap (fun | .app g qs => Full.toPhaseApp g qs)

def PhaseGate.Rational {n} : PhaseGate n → Prop
  | .phase a _ => RationalPiAngle a
  | _ => True

noncomputable def PhaseGate.toRzQ {n} : (g : PhaseGate n) → g.Rational → SQIR.Gate n
  | .h q,_ => .h q
  | .x q,_ => .x q
  | .phase _ q,ha => .phase (Classical.choose ha) q
  | .cx c t hct,_ => .cx c t hct

theorem PhaseGate.toRzQ_matrix {n} (g : PhaseGate n) (h : g.Rational) :
    (g.toRzQ h).matrix = g.toNative.matrix := by
  cases g with
  | h q | x q | cx c t hct => simp [toRzQ,toNative,SQIR.Gate.matrix,NativeGate.matrix]
  | phase a q =>
    have he := Classical.choose_spec h
    simp only [toRzQ,toNative,SQIR.Gate.matrix,NativeGate.matrix,Qubit.U3_phase,Qubit.phaseQ]
    rw [he]

def PhaseCircuit.Rational {n} (c : PhaseCircuit n) : Prop := ∀ g ∈ c,g.Rational

private theorem at_scalar {n} (q : Fin n) (U V : Matrix.unitaryGroup Qubit ℂ)
    (z : ℂ) (h : U.val = z • V.val) :
    (Matrix.unitaryAt q (qubitUnitary U)).val =
      z • (Matrix.unitaryAt q (qubitUnitary V)).val := by
  have hb : (qubitUnitary U).val = z • (qubitUnitary V).val := by
    ext i j
    exact congrArg (fun M => M (finTwoEquiv.symm i) (finTwoEquiv.symm j)) h
  ext x y
  simp only [Matrix.unitaryAt_apply,hb,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem U3_phase_H_val {n} (q : Fin n) (theta phi lam : ℝ) :
    (Matrix.unitaryAt q (qubitUnitary (Qubit.U3 theta phi lam))).val =
      UnitaryProgram.phaseScalar (-theta/2) •
        (PhaseCircuit.matrix [.phase (lam-Real.pi/2) q,.h q,.phase theta q,.h q,
          .phase (phi+Real.pi/2) q]).val := by
  have he : (Qubit.U3 theta phi lam).val = UnitaryProgram.phaseScalar (-theta/2) •
      (Qubit.phase (phi+Real.pi/2) * Qubit.H * Qubit.phase theta * Qubit.H *
        Qubit.phase (lam-Real.pi/2)).val := by
    rw [Qubit.U3_phase_H,Matrix.UnitaryGroup.mul_val,Qubit.globalPhase_val,
      Matrix.smul_mul,Matrix.one_mul]
    rfl
  rw [at_scalar q _ _ _ he]
  congr 1
  simp only [PhaseCircuit.matrix,PhaseCircuit.toNative,List.map_cons,List.map_nil,
    PhaseGate.toNative,NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,one_mul,
    NativeGate.matrix,Qubit.U3_H,Qubit.U3_phase,qubitUnitary_mul,Matrix.unitaryAt_mul]

private theorem U2_phase_H (phi lam : ℝ) :
    Qubit.U3 (Real.pi/2) phi lam = Qubit.phase phi * Qubit.H * Qubit.phase (lam-Real.pi) := by
  rw [← Qubit.U3_H]
  simp only [Qubit.U3,Qubit.phase_zero,one_mul,mul_assoc,←Qubit.phase_add,
    show Real.pi+(lam-Real.pi)=lam by ring]

private theorem Y_phase_X : Qubit.Y = Qubit.phase (Real.pi/2) * Qubit.X *
    Qubit.phase (-(Real.pi/2)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qubit.Y,Qubit.X,Qubit.phase,Matrix.mul_apply,Fin.sum_univ_two,Complex.exp_neg]

/-- Every source basis-change word retains an explicit global scalar, before rationalization. -/
theorem Full.toPhaseApp_correct {n k} (g : Full.Gate k) (qs : Operands n k) :
    (Full.lowerApp g qs).matrix.val = UnitaryProgram.phaseScalar (Full.phaseCorrection g) •
      (PhaseCircuit.matrix (Full.toPhaseApp g qs)).val := by
  have hz : Qubit.phase Real.pi = Qubit.Z := by
    simpa [Qubit.phaseQ] using Qubit.phaseQ_one_eq_Z
  rw [Full.lowerApp,UnitaryProgram.lower_correct]
  cases g with
  | u3 theta phi lam => exact U3_phase_H_val (qs.at 0) theta phi lam
  | rx a =>
    have he := U3_phase_H_val (qs.at 0) a (-(Real.pi/2)) (Real.pi/2)
    simpa [Full.toProgramApp,UnitaryProgram.Rx,UnitaryProgram.matrix,
      Full.phaseCorrection,Full.toPhaseApp,PhaseCircuit.matrix,PhaseCircuit.toNative,
      PhaseGate.toNative,NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,
      NativeGate.matrix] using he
  | ry a =>
    have he := U3_phase_H_val (qs.at 0) a 0 0
    simpa [Full.toProgramApp,UnitaryProgram.Ry,UnitaryProgram.matrix,
      Full.phaseCorrection,Full.toPhaseApp,zero_sub,PhaseCircuit.matrix,
      PhaseCircuit.toNative,PhaseGate.toNative] using he
  | ccx =>
    simp only [Full.toProgramApp,Full.toPhaseApp,Full.phaseCorrection,
      UnitaryProgram.CCX,Circuit.toProgram_matrix,UnitaryProgram.phaseScalar,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,PhaseCircuit.matrix,
      PhaseCircuit.ofSQIR_toNative,Circuit.matrix_toNative]
  | ccz =>
    simp only [Full.toProgramApp,Full.toPhaseApp,Full.phaseCorrection,
      NativeCircuit.toProgram_matrix,UnitaryProgram.phaseScalar,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,PhaseCircuit.matrix,
      PhaseCircuit.ofSQIR_toNative,Decompositions.CCZ,Circuit.matrix_toNative]
  | _ =>
    simp [Full.toProgramApp,Full.toPhaseApp,Full.phaseCorrection,PhaseCircuit.matrix,
      PhaseCircuit.toNative,
      UnitaryProgram.X,UnitaryProgram.Y,UnitaryProgram.Z,UnitaryProgram.H,
      UnitaryProgram.S,UnitaryProgram.T,UnitaryProgram.Rz,UnitaryProgram.U1,
      UnitaryProgram.U2,UnitaryProgram.CZ,UnitaryProgram.SWAP,
      UnitaryProgram.matrix,UnitaryProgram.phaseScalar,PhaseGate.toNative,
      NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,NativeGate.matrix,
      Qubit.U3_X,Qubit.U3_Y,Qubit.U3_phase,hz,
      Circuit.toProgram_matrix,Circuit.matrix_cons,Circuit.matrix_nil,Gate.matrix,
      ←Matrix.unitaryAt_mul,←qubitUnitary_mul,Y_phase_X,U2_phase_H]

noncomputable def PhaseCircuit.rationalize {n} : (c : PhaseCircuit n) → c.Rational → SQIR.Circuit n
  | [],_ => []
  | g::tail,h => g.toRzQ (h g (List.mem_cons_self)) ::
      rationalize tail (fun a ha => h a (List.mem_cons_of_mem g ha))

theorem PhaseCircuit.rationalize_matrix {n} (c : PhaseCircuit n) (h : c.Rational) :
    (c.rationalize h).matrix = c.matrix := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    change (rationalize tail _).matrix * (g.toRzQ _).matrix =
      (toNative tail).matrix * g.toNative.matrix
    rw [ih,PhaseGate.toRzQ_matrix]
    rfl

private theorem phaseScalar_add (a b : ℝ) :
    UnitaryProgram.phaseScalar (a+b) =
      UnitaryProgram.phaseScalar a * UnitaryProgram.phaseScalar b := by
  simp [UnitaryProgram.phaseScalar,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem Full.toPhase_scalar {n} (c : Full.Circuit n) : ∃ delta : ℝ,
    (Full.matrix c).val = UnitaryProgram.phaseScalar delta • (PhaseCircuit.matrix (Full.toPhase c)).val := by
  induction c with
  | nil => exact ⟨0,by simp [Full.matrix,Full.lower,Full.toPhase,PhaseCircuit.matrix,
      PhaseCircuit.toNative,UnitaryProgram.phaseScalar]⟩
  | cons a tail ih =>
    cases a with
    | app g qs =>
      obtain ⟨delta,hd⟩ := ih
      refine ⟨delta+Full.phaseCorrection g,?_⟩
      change (NativeCircuit.matrix (Full.lowerApp g qs ++ Full.lower tail)).val = _
      rw [NativeCircuit.matrix_append,Matrix.UnitaryGroup.mul_val]
      change (Full.matrix tail).val * (Full.lowerApp g qs).matrix.val = _
      rw [hd,Full.toPhaseApp_correct]
      simp only [Full.toPhase,List.flatMap_cons,PhaseCircuit.matrix,PhaseCircuit.toNative,
        List.map_append,NativeCircuit.matrix_append,Matrix.UnitaryGroup.mul_val,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,phaseScalar_add]
      rw [mul_comm (UnitaryProgram.phaseScalar (Full.phaseCorrection g))]

theorem Full.toPhase_phaseEquivalent {n} (c : Full.Circuit n) :
    (Full.toProgram c).PhaseEquivalent (PhaseCircuit.toProgram (Full.toPhase c)) := by
  obtain ⟨delta,hd⟩ := Full.toPhase_scalar c
  refine ⟨UnitaryProgram.phaseScalar delta,UnitaryProgram.phaseScalar_unit delta,?_⟩
  simpa only [Full.toProgram_matrix,PhaseCircuit.toProgram_matrix] using hd

/-- The repaired full-to-rational domain is exactly the phase angles of its emitted source word. -/
def Full.RationalDomain {n} (c : Full.Circuit n) : Prop := (Full.toPhase c).Rational

noncomputable def Full.toRzQ {n} (c : Full.Circuit n) : Option (SQIR.Circuit n) := by
  classical
  exact if h : Full.RationalDomain c then some ((Full.toPhase c).rationalize h) else none

theorem Full.toRzQ_isSome {n} (c : Full.Circuit n) :
    (Full.toRzQ c).isSome = true ↔ Full.RationalDomain c := by
  classical
  simp [toRzQ]

/-- Successful exact rational compilation preserves the complete channel, through a global phase. -/
theorem Full.toRzQ_correct {n} (c : Full.Circuit n) {out : SQIR.Circuit n}
    (ho : Full.toRzQ c = some out) :
    (Full.toProgram c).PhaseEquivalent out.toProgram := by
  classical
  unfold Full.toRzQ at ho
  split at ho
  next hd =>
    simp only [Option.some.injEq] at ho
    subst out
    apply (Full.toPhase_phaseEquivalent c).trans
    apply UnitaryProgram.PhaseEquivalent.of_matrix_eq
    rw [PhaseCircuit.toProgram_matrix,Circuit.toProgram_matrix,PhaseCircuit.rationalize_matrix]
  next => cases ho

theorem Full.toPhaseApp_edges {n k} (g : Full.Gate k) (qs : Operands n k) :
    nativeCnotEdges (PhaseCircuit.toNative (Full.toPhaseApp g qs)) =
      nativeCnotEdges (Full.lowerApp g qs) := by
  cases g <;> simp [Full.toPhaseApp,Full.lowerApp,Full.toProgramApp,
    PhaseCircuit.toNative,PhaseCircuit.ofSQIR,PhaseGate.ofSQIR,PhaseGate.toNative,
    UnitaryProgram.lower,UnitaryProgram.X,UnitaryProgram.Y,UnitaryProgram.Z,
    UnitaryProgram.H,UnitaryProgram.S,UnitaryProgram.T,UnitaryProgram.Rx,
    UnitaryProgram.Ry,UnitaryProgram.Rz,UnitaryProgram.U1,UnitaryProgram.U2,
    UnitaryProgram.U3,UnitaryProgram.CZ,UnitaryProgram.SWAP,UnitaryProgram.CCX,
    Circuit.toProgram,Circuit.toNative,nativeGateOfGate,nativeToffoli,toffoliMiddle,
    Decompositions.CCZ,NativeCircuit.toProgram,NativeGate.toProgram,nativeCnotEdges]

theorem Full.toPhase_edges {n} (c : Full.Circuit n) :
    nativeCnotEdges (PhaseCircuit.toNative (Full.toPhase c)) = nativeCnotEdges (Full.lower c) := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | app g qs =>
      change nativeCnotEdges (PhaseCircuit.toNative (Full.toPhaseApp g qs ++ Full.toPhase tail)) =
        nativeCnotEdges (Full.lowerApp g qs ++ Full.lower tail)
      simp only [PhaseCircuit.toNative_append,nativeCnotEdges_append,
        Full.toPhaseApp_edges,ih]

theorem PhaseCircuit.rationalize_edges {n} (c : PhaseCircuit n) (h : c.Rational) :
    nativeCnotEdges (Circuit.toNative (c.rationalize h)) = nativeCnotEdges c.toNative := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    change nativeCnotEdges (nativeGateOfGate (g.toRzQ _) :: Circuit.toNative (rationalize tail _)) =
      nativeCnotEdges (g.toNative :: PhaseCircuit.toNative tail)
    cases g with
    | cx a b hab => exact congrArg (List.cons (a,b)) (ih _)
    | _ => exact ih _

theorem Full.toRzQ_edges {n} (c : Full.Circuit n) {out : SQIR.Circuit n}
    (ho : Full.toRzQ c = some out) :
    nativeCnotEdges (Circuit.toNative out) = nativeCnotEdges (Full.lower c) := by
  classical
  unfold Full.toRzQ at ho
  split at ho
  next hd =>
    simp only [Option.some.injEq] at ho
    subst out
    rw [PhaseCircuit.rationalize_edges,Full.toPhase_edges]
  next => cases ho

theorem RzQ.ofSQIR_edges {n} (c : SQIR.Circuit n) :
    nativeCnotEdges (Circuit.toNative (RzQ.lower (RzQ.ofSQIR c))) =
      nativeCnotEdges (Circuit.toNative c) := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    cases g with
    | cx a b hab => exact congrArg (List.cons (a,b)) ih
    | _ => exact ih

def Full.ofRzQ {n} (c : SQIR.Circuit n) : Full.Circuit n := RzQ.toFull (RzQ.ofSQIR c)

theorem Full.ofRzQ_matrix {n} (c : SQIR.Circuit n) : Full.matrix (Full.ofRzQ c) = c.matrix := by
  rw [ofRzQ,RzQ.toFull_matrix,RzQ.lower_ofSQIR_matrix]

theorem Full.ofRzQ_edges {n} (c : SQIR.Circuit n) :
    nativeCnotEdges (Full.lower (Full.ofRzQ c)) = nativeCnotEdges (Circuit.toNative c) := by
  rw [Full.ofRzQ,RzQ.toFull_lower,RzQ.ofSQIR_edges]

end VOQC
