/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateSet.Basic
public import SQIR.ExtractionGateSet.Freshness
public import SQIR.ExtractionGateSet.Parallel

/-! # The IBM U1/U2/U3/CNOT gate basis

Angles are exact real mathematical values. Constructor matching uses classical real equality;
it is not advertised as a floating-point comparison routine.
-/

@[expose] public section
namespace VOQC.IBM
open SQIR

inductive Gate : Nat → Type where
  | u1 (angle : ℝ) : Gate 1
  | u2 (phi lam : ℝ) : Gate 1
  | u3 (theta phi lam : ℝ) : Gate 1
  | cx : Gate 2

abbrev App (n : Nat) := VOQC.Application Gate n
abbrev Circuit (n : Nat) := VOQC.GateList Gate n

noncomputable def lowerApp {n : Nat} : {k : Nat} → Gate k → Operands n k → NativeCircuit n
  | _, .u1 a,qs => [.single (qs.at 0) 0 0 a]
  | _, .u2 phi lam,qs => [.single (qs.at 0) (Real.pi/2) phi lam]
  | _, .u3 theta phi lam,qs => [.single (qs.at 0) theta phi lam]
  | _, .cx,qs => [.cnot (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]

theorem lowerApp_onlyUses {n k} (g : Gate k) (qs : Operands n k) (q : Fin n)
    (h : q.val ∉ qs.values) : (lowerApp g qs).Fresh q := by
  have hu := (qs.unused_iff q).mpr h
  cases g <;> simp_all [lowerApp,NativeCircuit.Fresh,NativeGate.Fresh,NativeGate.support,
    Fin.forall_fin_succ]

theorem lowerApp_map {m n k} (f : Fin m ↪ Fin n) (g : Gate k) (qs : Operands m k) :
    NativeCircuit.map f (lowerApp g qs) = lowerApp g (VOQC.Operands.map f qs) := by
  cases g <;> simp [lowerApp,NativeCircuit.map,NativeGate.map,VOQC.Operands.map_at]

noncomputable def matchGate {k} (g h : Gate k) : Bool := by
  classical
  exact decide (g = h)

@[simp] theorem matchGate_refl {k} (g : Gate k) : matchGate g g = true := by
  classical
  simp [matchGate]

theorem matchGate_eq {k} {g h : Gate k} : matchGate g h = true ↔ g = h := by
  classical
  simp [matchGate]

noncomputable def gateSet : VOQC.GateSet Gate where
  lower := lowerApp
  onlyUses := lowerApp_onlyUses
  lower_map := lowerApp_map
  matchGate := matchGate
  matchGate_refl := matchGate_refl
  matchGate_sound := by intro n k g h qs he; rw [(matchGate_eq.mp he)]

noncomputable def lower {n} (c : Circuit n) : NativeCircuit n := gateSet.lowerList c
noncomputable def matrix {n} (c : Circuit n) := (lower c).matrix
noncomputable def toProgram {n} (c : Circuit n) : UnitaryProgram n := NativeCircuit.toProgram (lower c)

@[simp] theorem toProgram_matrix {n} (c : Circuit n) : (toProgram c).matrix = matrix c :=
  NativeCircuit.toProgram_matrix _

/-- Re-encoding a native instruction does not invent a matrix-valued syntax leaf. -/
def ofNativeGate {n} : NativeGate n → App n
  | .single q theta phi lam => .app (.u3 theta phi lam) (Extraction.Operands.singleton q)
  | .cnot c t hct => .app .cx ⟨[c.val,t.val],rfl,by simp,by
      have h : c.val ≠ t.val := fun he => hct (Fin.ext he)
      simpa using h⟩

def ofNative {n} (c : NativeCircuit n) : Circuit n := List.map ofNativeGate c

@[simp] theorem lower_ofNativeGate {n} (g : NativeGate n) :
    gateSet.lowerApp (ofNativeGate g) = [g] := by cases g <;> rfl

@[simp] theorem lower_ofNative {n} (c : NativeCircuit n) : lower (ofNative c) = c := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    change gateSet.lowerApp (ofNativeGate g) ++ lower (ofNative tail) = g :: tail
    rw [lower_ofNativeGate,ih]
    rfl

@[simp] theorem matrix_ofNative {n} (c : NativeCircuit n) : matrix (ofNative c) = c.matrix := by
  simp only [matrix,lower_ofNative]

end VOQC.IBM
