/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.ProgramPhaseEquivalence
public import SQIR.UnitaryOps.NativeLowering

/-! # Scalar-phase equivalence of actual native instruction lists -/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

def NativePhaseEquivalent {n} (a b : NativeCircuit n) : Prop :=
  (NativeCircuit.toProgram a).PhaseEquivalent (NativeCircuit.toProgram b)

theorem NativePhaseEquivalent.refl {n} (a : NativeCircuit n) : NativePhaseEquivalent a a :=
  UnitaryProgram.PhaseEquivalent.refl _

theorem NativePhaseEquivalent.symm {n} {a b : NativeCircuit n} (h : NativePhaseEquivalent a b) :
    NativePhaseEquivalent b a := UnitaryProgram.PhaseEquivalent.symm h

theorem NativePhaseEquivalent.trans {n} {a b c : NativeCircuit n}
    (h : NativePhaseEquivalent a b) (k : NativePhaseEquivalent b c) : NativePhaseEquivalent a c :=
  UnitaryProgram.PhaseEquivalent.trans h k

theorem NativePhaseEquivalent.of_matrix_eq {n} {a b : NativeCircuit n} (h : a.matrix = b.matrix) :
    NativePhaseEquivalent a b := by
  apply UnitaryProgram.PhaseEquivalent.of_matrix_eq
  simpa only [NativeCircuit.toProgram_matrix] using h

theorem NativePhaseEquivalent.append {n} {a a' b b' : NativeCircuit n}
    (ha : NativePhaseEquivalent a a') (hb : NativePhaseEquivalent b b') :
    NativePhaseEquivalent (a ++ b) (a' ++ b') := by
  rcases ha with ⟨z,hz,he⟩
  rcases hb with ⟨w,hw,hf⟩
  refine ⟨w*z,?_,?_⟩
  · calc
      (w*z)*star (w*z) = (w*star w)*(z*star z) := by simp only [star_mul]; ring
      _ = 1 := by rw [hw,hz,mul_one]
  · simp only [NativeCircuit.toProgram_matrix] at he hf ⊢
    simp only [NativeCircuit.matrix_append,Matrix.UnitaryGroup.mul_val,he,hf,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm z w]

end VOQC
