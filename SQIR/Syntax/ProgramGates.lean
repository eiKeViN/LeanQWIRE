/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Structural
public import SQIR.DensitySem.UnitaryChannel
public import SQIR.Equivalences.Basic
public import SQIR.UnitaryOps.NativeToffoli

/-! # General-program gate conveniences and exact native realizations

CZ and SWAP retain their concrete source gate lists. Toffoli is the proved fifteen-instruction
native Clifford+T decomposition, connected through the named-to-general-program bridge.
-/

@[expose] public section
namespace SQIR

noncomputable def UnitaryProgram.H {n : Nat} (q : Fin n) : UnitaryProgram n :=
  .single q (Real.pi / 2) 0 Real.pi

noncomputable def UnitaryProgram.X {n : Nat} (q : Fin n) : UnitaryProgram n :=
  .single q Real.pi 0 Real.pi

noncomputable def UnitaryProgram.Z {n : Nat} (q : Fin n) : UnitaryProgram n := .U1 q Real.pi

noncomputable def UnitaryProgram.S {n : Nat} (q : Fin n) : UnitaryProgram n :=
  .U1 q (Real.pi / 2)

noncomputable def UnitaryProgram.T {n : Nat} (q : Fin n) : UnitaryProgram n :=
  .U1 q (Real.pi / 4)

noncomputable def UnitaryProgram.CZ {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    UnitaryProgram n := Circuit.toProgram [.h t, .cx c t hct, .h t]

noncomputable def UnitaryProgram.SWAP {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    UnitaryProgram n := Circuit.toProgram [.cx c t hct, .cx t c hct.symm, .cx c t hct]

noncomputable def UnitaryProgram.CCX {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : UnitaryProgram n :=
  (nativeToffoli a b t hab hat hbt).toProgram

/-- Source CZ is the diagonal (-1) phase on the joint true/true basis subspace. -/
theorem UnitaryProgram.CZ_matrix {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (UnitaryProgram.CZ c t hct).matrix.val =
      Matrix.diagonal (fun x : Register n => if x c && x t then (-1 : ℂ) else 1) := by
  simp only [CZ, Circuit.toProgram_matrix, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  exact hch_diagonal c t hct

/-- The source SWAP network permutes exactly the two chosen coordinate labels. -/
theorem UnitaryProgram.SWAP_matrix {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (UnitaryProgram.SWAP c t hct).matrix = Matrix.unitaryPerm (Register.relabel (Equiv.swap c t)) := by
  have he : Register.cnot c t hct * Register.cnot t c hct.symm * Register.cnot c t hct =
      Register.relabel (Equiv.swap c t) := by
    apply Equiv.ext
    intro x
    funext q
    by_cases hqc : q = c
    · subst q
      cases hc : x c <;> cases ht : x t <;>
        simp [Register.cnot, Register.relabel, hct, hct.symm, hc, ht]
    · by_cases hqt : q = t
      · subst q
        cases hc : x c <;> cases ht : x t <;>
          simp [Register.cnot, Register.relabel, hct, hct.symm, hc, ht]
      · simp [Register.cnot, Register.relabel, hqc, hqt, Equiv.swap_apply_of_ne_of_ne hqc hqt,
          Function.update_apply]
  simp only [SWAP, Circuit.toProgram_matrix, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Gate.matrix, ← Matrix.unitaryPerm_mul]
  rw [he]

/-- Source CCX retains its native gate implementation and exact basis permutation. -/
theorem UnitaryProgram.CCX_matrix {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (UnitaryProgram.CCX a b t hab hat hbt).matrix =
      Matrix.unitaryPerm (Register.toffoli a b t hab hat hbt) := by
  rw [CCX, Circuit.toProgram_matrix, nativeToffoli_matrix]

end SQIR
