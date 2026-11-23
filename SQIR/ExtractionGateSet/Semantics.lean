/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Lowering
public import SQIR.GateDecompositions.MultiControlled
public import SQIR.GateDecompositions.FourControlled
public import SQIR.Syntax.ProgramGates

/-! # Independent intended matrices for all named extraction constructors

The specification uses elementary local operators, controlled operators, diagonals and basis
permutations. It is separate from the actual native instruction expansion in lowerApp.
-/

@[expose] public section
namespace SQIR.Extraction
set_option backward.isDefEq.respectTransparency false

theorem Operands.nodup4 {n : Nat} (qs : Operands n 4) :
    [qs.at 0,qs.at 1,qs.at 2,qs.at 3].Nodup := by
  simpa using (List.Nodup.map qs.at_injective (by decide :
    ([0,1,2,3] : List (Fin 4)).Nodup))

theorem Operands.nodup5 {n : Nat} (qs : Operands n 5) :
    [qs.at 0,qs.at 1,qs.at 2,qs.at 3,qs.at 4].Nodup := by
  simpa using (List.Nodup.map qs.at_injective (by decide :
    ([0,1,2,3,4] : List (Fin 5)).Nodup))

/-- The elementary, independently specified quantum action of every named source gate. -/
noncomputable def intendedAppMatrix {n : Nat} : {k : Nat} → Gate k → Operands n k →
    Matrix (Register n) (Register n) ℂ
  | _, .x,qs => (Matrix.unitaryAt (qs.at 0) (qubitUnitary Qubit.X)).val
  | _, .h,qs => (Matrix.unitaryAt (qs.at 0) (qubitUnitary Qubit.H)).val
  | _, .u1 a,qs => (Matrix.unitaryAt (qs.at 0) (qubitUnitary (Qubit.phase a))).val
  | _, .u2 phi lam,qs =>
      (Matrix.unitaryAt (qs.at 0) (qubitUnitary (Qubit.U3 (Real.pi/2) phi lam))).val
  | _, .u3 theta phi lam,qs =>
      (Matrix.unitaryAt (qs.at 0) (qubitUnitary (Qubit.U3 theta phi lam))).val
  | _, .cx,qs => (Matrix.unitaryPerm (Register.cnot (qs.at 0) (qs.at 1)
      (qs.ne 0 1 (by decide)))).val
  | _, .cu1 a,qs =>
      (Register.unitaryPair (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
        (Qubit.booleanControllize (qubitUnitary (Qubit.phase a)))).val
  | _, .ch,qs =>
      (Register.unitaryPair (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
        (Qubit.booleanControllize (qubitUnitary Qubit.H))).val
  | _, .swap,qs => (Matrix.unitaryPerm (Register.relabel (Equiv.swap (qs.at 0) (qs.at 1)))).val
  | _, .ccx,qs => (Matrix.unitaryPerm (Register.toffoli (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))).val
  | _, .ccu1 a,qs => Matrix.diagonal (fun x : Register n =>
      if x (qs.at 0) && x (qs.at 1) && x (qs.at 2) then
        Complex.exp ((a : ℂ)*Complex.I) else 1)
  | _, .cswap,qs => (Matrix.unitaryPerm (Decompositions.controlledSwapPerm
      (qs.at 0) (qs.at 1) (qs.at 2) (qs.ne 0 1 (by decide))
        (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))).val
  | _, .c3x,qs => (Matrix.unitaryPerm (Decompositions.c3xPerm
      (qs.at 0) (qs.at 1) (qs.at 2) (qs.at 3) qs.nodup4)).val
  | _, .c4x,qs => (Matrix.unitaryPerm (Decompositions.c4xPerm
      (qs.at 0) (qs.at 1) (qs.at 2) (qs.at 3) (qs.at 4) qs.nodup5)).val

/-- All fourteen actual native expansions realize their independently intended gate matrices. -/
theorem lowerApp_correct {n k : Nat} (g : Gate k) (qs : Operands n k) :
    (lowerApp g qs).matrix.val = intendedAppMatrix g qs := by
  cases g with
  | x | h | u1 a | u2 phi lam | u3 theta phi lam | cx =>
    simp only [lowerApp,intendedAppMatrix,NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,
      one_mul,NativeGate.matrix,Qubit.U3_X,Qubit.U3_H,Qubit.U3_phase]
  | cu1 a => exact congrArg Subtype.val (Decompositions.CU1_matrix a _ _ _)
  | ch => exact congrArg Subtype.val (Decompositions.CH_matrix _ _ _)
  | swap =>
    have h := congrArg Subtype.val (UnitaryProgram.SWAP_matrix (qs.at 0) (qs.at 1)
      (qs.ne 0 1 (by decide)))
    simpa only [lowerApp,intendedAppMatrix,UnitaryProgram.SWAP,Circuit.toProgram_matrix,
      NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,Circuit.matrix_cons,Circuit.matrix_nil,
      one_mul,NativeGate.matrix,SQIR.Gate.matrix] using h
  | ccx =>
    simpa only [lowerApp,Circuit.matrix_toNative,intendedAppMatrix] using
      congrArg Subtype.val (nativeToffoli_matrix (qs.at 0) (qs.at 1) (qs.at 2)
        (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))
  | ccu1 a => exact Decompositions.CCU1_diagonal a _ _ _ _ _ _
  | cswap => exact congrArg Subtype.val (Decompositions.CSWAP_matrix _ _ _ _ _ _)
  | c3x => exact congrArg Subtype.val (Decompositions.C3X_matrix _ _ _ _ _)
  | c4x => exact congrArg Subtype.val (Decompositions.C4X_matrix _ _ _ _ _ _)

/-- Reference evaluation composes intended application matrices in execution order. -/
noncomputable def Checked.intendedMatrix {n : Nat} : Checked n → Matrix (Register n) (Register n) ℂ
  | .skip => 1
  | .seq a b => b.intendedMatrix * a.intendedMatrix
  | .app gate qs => intendedAppMatrix gate qs

/-- Whole checked-source semantics is linked to the independent named-gate specification. -/
theorem Checked.lower_correct {n : Nat} (c : Checked n) :
    c.lower.matrix.val = c.intendedMatrix := by
  induction c with
  | skip => rfl
  | seq a b ih jh =>
    simp only [lower,NativeCircuit.matrix_append,Matrix.UnitaryGroup.mul_val,intendedMatrix,ih,jh]
  | app gate qs => exact lowerApp_correct gate qs

end SQIR.Extraction
