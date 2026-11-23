/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Structured unitary syntax and derived gate constructors
-/

@[expose] public section
namespace SQIR

/-- A structured general-angle unitary program with explicit one-qubit/CNOT leaves. -/
inductive UnitaryProgram : Nat → Type where
  | skip (n : Nat) : UnitaryProgram n
  | single {n : Nat} (q : Fin n) (θ φ lam : ℝ) : UnitaryProgram n
  | cnot {n : Nat} (control target : Fin n) (distinct : control ≠ target) : UnitaryProgram n
  | seq {n : Nat} (first second : UnitaryProgram n) : UnitaryProgram n
  | par {m n : Nat} (left : UnitaryProgram m) (right : UnitaryProgram n) :
      UnitaryProgram (m + n)
  | controlled {n : Nat} (body : UnitaryProgram n) : UnitaryProgram (n + 1)
  | rename {n : Nat} (e : Equiv.Perm (Fin n)) (body : UnitaryProgram n) : UnitaryProgram n

/-- Source one-parameter phase gate, retaining the phase of |0⟩ exactly. -/
noncomputable def UnitaryProgram.U1 {n : Nat} (q : Fin n) (lam : ℝ) : UnitaryProgram n := .single q 0 0 lam

/-- Source two-parameter one-qubit gate. -/
noncomputable def UnitaryProgram.U2 {n : Nat} (q : Fin n) (φ lam : ℝ) : UnitaryProgram n :=
  .single q (Real.pi / 2) φ lam

/-- Source three-parameter one-qubit gate. -/
noncomputable def UnitaryProgram.U3 {n : Nat} (q : Fin n) (θ φ lam : ℝ) : UnitaryProgram n := .single q θ φ lam

noncomputable def UnitaryProgram.Rx {n : Nat} (q : Fin n) (θ : ℝ) : UnitaryProgram n :=
  .single q θ (-(Real.pi / 2)) (Real.pi / 2)

noncomputable def UnitaryProgram.Ry {n : Nat} (q : Fin n) (θ : ℝ) : UnitaryProgram n := .single q θ 0 0

noncomputable def UnitaryProgram.Rz {n : Nat} (q : Fin n) (θ : ℝ) : UnitaryProgram n := .U1 q θ

noncomputable def UnitaryProgram.Y {n : Nat} (q : Fin n) : UnitaryProgram n :=
  .single q Real.pi (Real.pi / 2) (Real.pi / 2)

/-- Source's six native instructions for a controlled arbitrary U3 gate. -/
noncomputable def UnitaryProgram.CU {n : Nat} (c t : Fin n) (hct : c ≠ t) (θ φ lam : ℝ) :
    UnitaryProgram n :=
  .seq (.U1 c ((lam + φ) / 2))
    (.seq (.U1 t ((lam - φ) / 2))
      (.seq (.cnot c t hct)
        (.seq (.single t (-θ / 2) 0 (-(φ + lam) / 2))
          (.seq (.cnot c t hct) (.single t (θ / 2) φ 0)))))


end SQIR
