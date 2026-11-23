/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.IBMGateSet
public import SQIR.Syntax.ProgramGates
public import SQIR.GateDecompositions.Basic

/-! # All twenty-one source FullGateSet constructors

The full basis retains named source gates and exact parameters. Compilation expands every
application into actual bounded one-qubit U3/CNOT instructions. The IBM conversion is total.
-/

@[expose] public section
namespace VOQC.Full
open SQIR
set_option backward.isDefEq.respectTransparency false

inductive Gate : Nat → Type where
  | id : Gate 1
  | x : Gate 1
  | y : Gate 1
  | z : Gate 1
  | h : Gate 1
  | s : Gate 1
  | t : Gate 1
  | sdg : Gate 1
  | tdg : Gate 1
  | rx (angle : ℝ) : Gate 1
  | ry (angle : ℝ) : Gate 1
  | rz (angle : ℝ) : Gate 1
  | rzq (angle : ℚ) : Gate 1
  | u1 (angle : ℝ) : Gate 1
  | u2 (phi lam : ℝ) : Gate 1
  | u3 (theta phi lam : ℝ) : Gate 1
  | cx : Gate 2
  | cz : Gate 2
  | swap : Gate 2
  | ccx : Gate 3
  | ccz : Gate 3

abbrev App (n : Nat) := VOQC.Application Gate n
abbrev Circuit (n : Nat) := VOQC.GateList Gate n

/-- The named one-qubit operator; source Rz is diag(1, exp(i angle)). -/
noncomputable def singleMatrix : Gate 1 → Matrix.unitaryGroup Bool ℂ
  | .id => qubitUnitary (Qubit.U3 0 0 0)
  | .x => qubitUnitary Qubit.X
  | .y => qubitUnitary Qubit.Y
  | .z => qubitUnitary Qubit.Z
  | .h => qubitUnitary Qubit.H
  | .s => qubitUnitary (Qubit.phase (Real.pi/2))
  | .t => qubitUnitary (Qubit.phase (Real.pi/4))
  | .sdg => qubitUnitary (Qubit.phase (-(Real.pi/2)))
  | .tdg => qubitUnitary (Qubit.phase (-(Real.pi/4)))
  | .rx a => qubitUnitary (Qubit.U3 a (-(Real.pi/2)) (Real.pi/2))
  | .ry a => qubitUnitary (Qubit.U3 a 0 0)
  | .rz a | .u1 a => qubitUnitary (Qubit.phase a)
  | .rzq a => qubitUnitary (Qubit.phaseQ a)
  | .u2 phi lam => qubitUnitary (Qubit.U3 (Real.pi/2) phi lam)
  | .u3 theta phi lam => qubitUnitary (Qubit.U3 theta phi lam)

noncomputable def toProgramApp {n : Nat} : {k : Nat} → Gate k → Operands n k → UnitaryProgram n
  | _, .id,qs => .single (qs.at 0) 0 0 0
  | _, .x,qs => .X (qs.at 0)
  | _, .y,qs => .Y (qs.at 0)
  | _, .z,qs => .Z (qs.at 0)
  | _, .h,qs => .H (qs.at 0)
  | _, .s,qs => .S (qs.at 0)
  | _, .t,qs => .T (qs.at 0)
  | _, .sdg,qs => .U1 (qs.at 0) (-(Real.pi/2))
  | _, .tdg,qs => .U1 (qs.at 0) (-(Real.pi/4))
  | _, .rx a,qs => .Rx (qs.at 0) a
  | _, .ry a,qs => .Ry (qs.at 0) a
  | _, .rz a,qs => .Rz (qs.at 0) a
  | _, .rzq a,qs => .Rz (qs.at 0) ((a : ℝ)*Real.pi)
  | _, .u1 a,qs => .U1 (qs.at 0) a
  | _, .u2 phi lam,qs => .U2 (qs.at 0) phi lam
  | _, .u3 theta phi lam,qs => .U3 (qs.at 0) theta phi lam
  | _, .cx,qs => .cnot (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
  | _, .cz,qs => .CZ (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
  | _, .swap,qs => .SWAP (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
  | _, .ccx,qs => .CCX (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide))
  | _, .ccz,qs => NativeCircuit.toProgram (Decompositions.CCZ (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))

noncomputable def lowerApp {n k} (g : Gate k) (qs : Operands n k) : NativeCircuit n :=
  (toProgramApp g qs).lower

/-- Independent full-gate specification, including exact computational-basis permutations. -/
noncomputable def intendedAppMatrix {n : Nat} : {k : Nat} → Gate k → Operands n k →
    Matrix (Register n) (Register n) ℂ
  | 1,g,qs => (Matrix.unitaryAt (qs.at 0) (singleMatrix g)).val
  | 2,.cx,qs => (Matrix.unitaryPerm (Register.cnot (qs.at 0) (qs.at 1)
      (qs.ne 0 1 (by decide)))).val
  | 2,.cz,qs => Matrix.diagonal (fun x => if x (qs.at 0) && x (qs.at 1) then -1 else 1)
  | 2,.swap,qs => (Matrix.unitaryPerm (Register.relabel (Equiv.swap (qs.at 0) (qs.at 1)))).val
  | 3,.ccx,qs => (Matrix.unitaryPerm (Register.toffoli (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))).val
  | 3,.ccz,qs => Matrix.diagonal (fun x =>
      if x (qs.at 0) && x (qs.at 1) && x (qs.at 2) then -1 else 1)

theorem lowerApp_correct {n k} (g : Gate k) (qs : Operands n k) :
    (lowerApp g qs).matrix.val = intendedAppMatrix g qs := by
  have hz : Qubit.phase Real.pi = Qubit.Z := by
    simpa [Qubit.phaseQ] using Qubit.phaseQ_one_eq_Z
  rw [lowerApp,UnitaryProgram.lower_correct]
  cases g with
  | cz => exact UnitaryProgram.CZ_matrix _ _ _
  | swap => exact congrArg Subtype.val (UnitaryProgram.SWAP_matrix _ _ _)
  | ccx => exact congrArg Subtype.val (UnitaryProgram.CCX_matrix _ _ _ _ _ _)
  | ccz =>
    simpa only [toProgramApp,NativeCircuit.toProgram_matrix,intendedAppMatrix] using
      (Decompositions.CCZ_diagonal (qs.at 0) (qs.at 1) (qs.at 2)
        (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide)))
  | _ => simp [toProgramApp,intendedAppMatrix,singleMatrix,UnitaryProgram.X,
      UnitaryProgram.H,UnitaryProgram.Y,UnitaryProgram.Z,UnitaryProgram.S,UnitaryProgram.T,
      UnitaryProgram.Rx,UnitaryProgram.Ry,UnitaryProgram.Rz,UnitaryProgram.U1,
      UnitaryProgram.U2,UnitaryProgram.U3,UnitaryProgram.matrix,Qubit.U3_Y,
      Qubit.U3_H,Qubit.U3_X,Qubit.U3_phase,Qubit.phaseQ,hz]

theorem lowerApp_onlyUses {n k} (g : Gate k) (qs : Operands n k) (q : Fin n)
    (h : q.val ∉ qs.values) : (lowerApp g qs).Fresh q := by
  have hu := (qs.unused_iff q).mpr h
  cases g <;>
    simp_all [lowerApp,toProgramApp,UnitaryProgram.lower,UnitaryProgram.X,
      UnitaryProgram.Y,UnitaryProgram.Z,UnitaryProgram.H,UnitaryProgram.S,UnitaryProgram.T,
      UnitaryProgram.Rx,UnitaryProgram.Ry,UnitaryProgram.Rz,UnitaryProgram.U1,
      UnitaryProgram.U2,UnitaryProgram.U3,UnitaryProgram.CZ,UnitaryProgram.SWAP,
      UnitaryProgram.CCX,Circuit.toProgram,
      NativeCircuit.toProgram,NativeGate.toProgram,Circuit.toNative,nativeGateOfGate,
      nativeToffoli,toffoliMiddle,Decompositions.CCZ,NativeCircuit.Fresh,
      NativeGate.Fresh,NativeGate.support,Fin.forall_fin_succ]

theorem lowerApp_map {m n k} (f : Fin m ↪ Fin n) (g : Gate k) (qs : Operands m k) :
    NativeCircuit.map f (lowerApp g qs) = lowerApp g (VOQC.Operands.map f qs) := by
  cases g <;>
    simp [lowerApp,toProgramApp,VOQC.Operands.map_at,UnitaryProgram.lower,
      UnitaryProgram.X,UnitaryProgram.Y,UnitaryProgram.Z,UnitaryProgram.H,
      UnitaryProgram.S,UnitaryProgram.T,UnitaryProgram.Rx,UnitaryProgram.Ry,
      UnitaryProgram.Rz,UnitaryProgram.U1,UnitaryProgram.U2,UnitaryProgram.U3,
      UnitaryProgram.CZ,UnitaryProgram.SWAP,UnitaryProgram.CCX,Circuit.toProgram,
      Circuit.toNative,nativeGateOfGate,
      NativeCircuit.toProgram,NativeGate.toProgram,NativeCircuit.map,NativeGate.map,
      nativeToffoli,toffoliMiddle,Decompositions.CCZ]

noncomputable def matchGate {k} (g other : Gate k) : Bool := by
  classical
  exact decide (g = other)

@[simp] theorem matchGate_refl {k} (g : Gate k) : matchGate g g = true := by
  classical
  simp [matchGate]

theorem matchGate_eq {k} {g other : Gate k} : matchGate g other = true ↔ g = other := by
  classical
  simp [matchGate]

noncomputable def gateSet : VOQC.GateSet Gate where
  lower := lowerApp
  onlyUses := lowerApp_onlyUses
  lower_map := lowerApp_map
  matchGate := matchGate
  matchGate_refl := matchGate_refl
  matchGate_sound := by intro n k g other qs he; rw [matchGate_eq.mp he]

theorem singleMatrix_match {g other : Gate 1} (he : matchGate g other = true) :
    singleMatrix g = singleMatrix other := by rw [matchGate_eq.mp he]

noncomputable def toIBMApp {n : Nat} : {k : Nat} → Gate k → Operands n k → IBM.Circuit n
  | _, .id,qs => [.app (.u1 0) qs]
  | _, .x,qs => [.app (.u3 Real.pi 0 Real.pi) qs]
  | _, .y,qs => [.app (.u3 Real.pi (Real.pi/2) (Real.pi/2)) qs]
  | _, .z,qs => [.app (.u1 Real.pi) qs]
  | _, .h,qs => [.app (.u2 0 Real.pi) qs]
  | _, .s,qs => [.app (.u1 (Real.pi/2)) qs]
  | _, .t,qs => [.app (.u1 (Real.pi/4)) qs]
  | _, .sdg,qs => [.app (.u1 (-(Real.pi/2))) qs]
  | _, .tdg,qs => [.app (.u1 (-(Real.pi/4))) qs]
  | _, .rx a,qs => [.app (.u3 a (-(Real.pi/2)) (Real.pi/2)) qs]
  | _, .ry a,qs => [.app (.u3 a 0 0) qs]
  | _, .rz a,qs => [.app (.u1 a) qs]
  | _, .rzq a,qs => [.app (.u1 ((a : ℝ)*Real.pi)) qs]
  | _, .u1 a,qs => [.app (.u1 a) qs]
  | _, .u2 phi lam,qs => [.app (.u2 phi lam) qs]
  | _, .u3 theta phi lam,qs => [.app (.u3 theta phi lam) qs]
  | _, .cx,qs => [.app .cx qs]
  | _, g,qs => IBM.ofNative (lowerApp g qs)

theorem toIBMApp_lower {n k} (g : Gate k) (qs : Operands n k) :
    IBM.lower (toIBMApp g qs) = lowerApp g qs := by
  cases g <;> first | exact IBM.lower_ofNative _ | rfl

noncomputable def lower {n} (c : Circuit n) : NativeCircuit n :=
  c.flatMap (fun | .app g qs => lowerApp g qs)
noncomputable def matrix {n} (c : Circuit n) := (lower c).matrix
noncomputable def toProgram {n} (c : Circuit n) : UnitaryProgram n := NativeCircuit.toProgram (lower c)

@[simp] theorem toProgram_matrix {n} (c : Circuit n) : (toProgram c).matrix = matrix c :=
  NativeCircuit.toProgram_matrix _

noncomputable def toIBM {n} (c : Circuit n) : IBM.Circuit n :=
  c.flatMap (fun | .app g qs => toIBMApp g qs)

theorem toIBM_lower {n} (c : Circuit n) : IBM.lower (toIBM c) = lower c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | app g qs =>
      change IBM.gateSet.lowerList (toIBMApp g qs ++ toIBM tail) =
        lowerApp g qs ++ lower tail
      rw [VOQC.GateSet.lowerList_append]
      exact congrArg₂ List.append (toIBMApp_lower g qs) ih

theorem toIBM_matrix {n} (c : Circuit n) : IBM.matrix (toIBM c) = matrix c := by
  simp only [IBM.matrix,matrix,toIBM_lower]

def ofIBMApp {n} : IBM.App n → App n
  | .app (.u1 a) qs => .app (.u1 a) qs
  | .app (.u2 phi lam) qs => .app (.u2 phi lam) qs
  | .app (.u3 theta phi lam) qs => .app (.u3 theta phi lam) qs
  | .app .cx qs => .app .cx qs

def ofIBM {n} (c : IBM.Circuit n) : Circuit n := List.map ofIBMApp c

theorem ofIBMApp_lower {n} (a : IBM.App n) :
    (match ofIBMApp a with | .app g qs => lowerApp g qs) = IBM.gateSet.lowerApp a := by
  cases a with | app g qs => cases g <;> rfl

theorem ofIBM_lower {n} (c : IBM.Circuit n) : lower (ofIBM c) = IBM.lower c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    change (match ofIBMApp a with | .app g qs => lowerApp g qs) ++ lower (ofIBM tail) =
      IBM.gateSet.lowerApp a ++ IBM.lower tail
    rw [ofIBMApp_lower,ih]

theorem ofIBM_matrix {n} (c : IBM.Circuit n) : matrix (ofIBM c) = IBM.matrix c := by
  simp only [matrix,IBM.matrix,ofIBM_lower]

theorem ofIBM_toIBM_matrix {n} (c : Circuit n) : matrix (ofIBM (toIBM c)) = matrix c := by
  rw [ofIBM_matrix,toIBM_matrix]

end VOQC.Full
