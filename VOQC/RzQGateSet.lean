/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.FullGateSet.Basic
public import VOQC.FullGateSet.ExactRationalAngles

/-! # Exact rational-phase gate bases and their full-basis embedding

The executable rational optimizer continues to use SQIR's H/X/phase/CNOT circuits. The Z
constructor there is a convenience alias for rational phase one. This module exposes the
source arity-indexed basis and proves the native and full-basis bridges.
-/

@[expose] public section
namespace VOQC.RzQ
open SQIR

inductive Gate : Nat → Type where
  | h : Gate 1
  | x : Gate 1
  | rz (angle : ℚ) : Gate 1
  | cx : Gate 2
  deriving DecidableEq

abbrev App (n : Nat) := VOQC.Application Gate n
abbrev Circuit (n : Nat) := VOQC.GateList Gate n

def lowerApp {n : Nat} : {k : Nat} → Gate k → Operands n k → SQIR.Circuit n
  | _, .h,qs => [.h (qs.at 0)]
  | _, .x,qs => [.x (qs.at 0)]
  | _, .rz a,qs => [.phase a (qs.at 0)]
  | _, .cx,qs => [.cx (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]

def lower {n} (c : Circuit n) : SQIR.Circuit n :=
  c.flatMap (fun | .app g qs => lowerApp g qs)

def matchGate {k} (g other : Gate k) : Bool := decide (g = other)

@[simp] theorem matchGate_eq {k} (g other : Gate k) : matchGate g other = true ↔ g = other := by
  simp [matchGate]

theorem lowerApp_onlyUses {n k} (g : Gate k) (qs : Operands n k) (q : Fin n)
    (h : q.val ∉ qs.values) : (lowerApp g qs).toNative.Fresh q := by
  have hu := (qs.unused_iff q).mpr h
  cases g <;> simp_all [lowerApp,Circuit.toNative,nativeGateOfGate,NativeCircuit.Fresh,
    NativeGate.Fresh,NativeGate.support,Fin.forall_fin_succ]

theorem lowerApp_map {m n k} (f : Fin m ↪ Fin n) (g : Gate k) (qs : Operands m k) :
    NativeCircuit.map f (lowerApp g qs).toNative = (lowerApp g (VOQC.Operands.map f qs)).toNative := by
  cases g <;> simp [lowerApp,Circuit.toNative,nativeGateOfGate,NativeCircuit.map,
    NativeGate.map,VOQC.Operands.map_at]

noncomputable def gateSet : VOQC.GateSet Gate where
  lower := fun g qs => (lowerApp g qs).toNative
  onlyUses := lowerApp_onlyUses
  lower_map := lowerApp_map
  matchGate := matchGate
  matchGate_refl := by intro k g; simp
  matchGate_sound := by intro n k g other qs he; rw [(matchGate_eq g other).mp he]

def ofSQIRGate {n} : SQIR.Gate n → App n
  | .h q => .app .h (Extraction.Operands.singleton q)
  | .x q => .app .x (Extraction.Operands.singleton q)
  | .z q => .app (.rz 1) (Extraction.Operands.singleton q)
  | .phase a q => .app (.rz a) (Extraction.Operands.singleton q)
  | .cx c t hct => .app .cx ⟨[c.val,t.val],rfl,by simp,by
      have h : c.val ≠ t.val := fun he => hct (Fin.ext he)
      simpa using h⟩

def ofSQIR {n} (c : SQIR.Circuit n) : Circuit n := List.map ofSQIRGate c

theorem lower_ofSQIR_matrix {n} (c : SQIR.Circuit n) : (lower (ofSQIR c)).matrix = c.matrix := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    cases g <;>
      change SQIR.Circuit.matrix (lower (ofSQIR tail)) * _ = SQIR.Circuit.matrix tail * _
    all_goals rw [ih]
    all_goals first | rfl | exact congrArg (fun U => SQIR.Circuit.matrix tail * U) (SQIR.Gate.matrix_phase_one _)

def toFullApp {n} : App n → Full.App n
  | .app .h qs => .app .h qs
  | .app .x qs => .app .x qs
  | .app (.rz a) qs => .app (.rzq a) qs
  | .app .cx qs => .app .cx qs

def toFull {n} (c : Circuit n) : Full.Circuit n := List.map toFullApp c

theorem toFullApp_lower {n} (a : App n) :
    (match toFullApp a with | .app g qs => Full.lowerApp g qs) =
      (match a with | .app g qs => (lowerApp g qs).toNative) := by
  cases a with | app g qs => cases g <;> rfl

theorem toFull_lower {n} (c : Circuit n) : Full.lower (toFull c) = (lower c).toNative := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | app g qs =>
      change (match toFullApp (.app g qs) with | .app other rs => Full.lowerApp other rs) ++
        Full.lower (toFull tail) = (lowerApp g qs ++ lower tail).toNative
      rw [toFullApp_lower,ih]
      exact List.map_append.symm

theorem toFull_matrix {n} (c : Circuit n) : Full.matrix (toFull c) = (lower c).matrix := by
  simp only [Full.matrix,toFull_lower,Circuit.matrix_toNative]

def bound (a : ℚ) : ℚ := Qubit.normalizePhase a

theorem bound_interval (a : ℚ) : 0 ≤ bound a ∧ bound a < 2 :=
  ⟨Qubit.normalizePhase_nonneg a,Qubit.normalizePhase_lt_two a⟩

def combineRotations {n} (a b : ℚ) (q : Fin n) : SQIR.Circuit n :=
  let r := bound (a+b)
  if r = 0 then [] else [.phase r q]

theorem combineRotations_matrix {n} (a b : ℚ) (q : Fin n) :
    SQIR.Circuit.matrix (combineRotations a b q) = SQIR.Circuit.matrix [.phase a q,.phase b q] := by
  simp only [combineRotations]
  split_ifs with h
  · have he : (SQIR.Gate.phase (a+b) q).matrix = 1 := by
      rw [←SQIR.Gate.matrix_phase_normalize,←bound,h,SQIR.Gate.matrix_phase_zero]
    simp only [Circuit.matrix_nil,Circuit.matrix_cons,one_mul]
    rw [←SQIR.Gate.matrix_phase_add,add_comm b a,he]
  · simp only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul,bound,
      SQIR.Gate.matrix_phase_normalize]
    rw [←SQIR.Gate.matrix_phase_add,add_comm b a]

def invertRotation {n} (a : ℚ) (q : Fin n) : SQIR.Gate n := .phase (bound (-a)) q

theorem invertRotation_matrix {n} (a : ℚ) (q : Fin n) :
    (invertRotation a q).matrix = (SQIR.Gate.phase a q).matrix⁻¹ := by
  simp only [invertRotation,bound,SQIR.Gate.matrix,Qubit.phaseQ_normalize,
    Qubit.phaseQ_neg,qubitUnitary_inv,Matrix.unitaryAt_inv]

end VOQC.RzQ
