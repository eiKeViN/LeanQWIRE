/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Binary
public meta import HeisenbergLogic.Stabilizer.Binary

/-! # Binary stabilizer coordinates and exact phase regressions

The finite checks distinguish binary dependence from scalar phases, and symplectic
commutation from coincidence of local labels. Trace lemmas apply to complete matrices.
-/

@[expose] public section

namespace HeisenbergLogicTests.Binary

open HeisenbergLogic HeisenbergLogic.Stabilizer

def x : PhasedPauli 1 := PhasedPauli.atom 0 .x
def z : PhasedPauli 1 := PhasedPauli.atom 0 .z
def y : PhasedPauli 1 := PhasedPauli.atom 0 .y

def bell : Fin 2 → PhasedPauli 2 := ![⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩]

/-- All four local labels are recovered exactly from their binary coordinates. -/
theorem local_roundtrip : ∀ p : Pauli, Binary.localDecode (Binary.localEncode p) = p := by
  intro p
  exact Binary.localDecode_encode p

/-- X and Z anticommute at one shared wire. -/
theorem xz_symplectic : Binary.symplectic x.binary z.binary = 1 := by decide +kernel

/-- Two local anticommutations cancel in the Bell generators. -/
theorem bell_symplectic : Binary.symplectic (bell 0).binary (bell 1).binary = 0 := by
  decide +kernel

/-- The exact row product includes i even though its binary component is just addition. -/
theorem xy_phase_retained : (x.mul y).code = (1, [.z]) ∧
    (x.mul y).binary = x.binary + y.binary := by
  constructor
  · decide +kernel
  · exact PhasedPauli.binary_mul x y

/-- Scalar phase changes do not disguise binary dependence. -/
theorem opposite_x_dependent :
    Binary.checkIndependent (![x, ⟨2, ![.x]⟩] : Fin 2 → PhasedPauli 1) = false := by
  decide +kernel

/-- Bell's two binary rows are independent. -/
theorem bell_independent_check : Binary.checkIndependent bell = true := by decide +kernel

theorem bell_independent : LinearIndependent (ZMod 2) (fun i => (bell i).binary) :=
  (Binary.checkIndependent_eq_true bell).mp bell_independent_check

/-- Bell's binary commutation check proves actual phase-sensitive matrix commutation. -/
theorem bell_commuting_check : Binary.checkCommuting bell = true := by decide +kernel

theorem bell_commuting : ∀ i j, Commute (bell i).matrix (bell j).matrix :=
  Binary.checkCommuting_sound bell bell_commuting_check

/-- The one-wire X/Z family is independent, but is not commuting. -/
theorem xz_independent_not_commuting :
    Binary.checkIndependent (![x, z] : Fin 2 → PhasedPauli 1) = true ∧
      Binary.checkCommuting (![x, z] : Fin 2 → PhasedPauli 1) = false := by
  decide +kernel

/-- The third nonidentity one-wire label is dependent on X and Z over F₂. -/
theorem xyz_dependent :
    Binary.checkIndependent (![x, y, z] : Fin 3 → PhasedPauli 1) = false := by decide +kernel

/-- The empty family is independent, including on the vacuum register. -/
theorem empty_independent :
    Binary.checkIndependent (fun j : Fin 0 => Fin.elim0 j : Fin 0 → PhasedPauli 0) = true := by
  decide +kernel

/-- A scalar-only row has zero binary encoding and cannot be independent by itself. -/
theorem scalar_row_dependent :
    Binary.checkIndependent (![PhasedPauli.identity] : Fin 1 → PhasedPauli 0) = false := by
  decide +kernel

/-- A nonidentity word has zero full matrix trace, even with spectators. -/
theorem spectator_trace_zero :
    Matrix.trace (PauliString.matrix (![.i, .y, .z] : PauliString 3)) = 0 :=
  PauliString.trace_matrix_eq_zero _ (by decide +kernel)

/-- The vacuum identity has trace one. -/
theorem vacuum_trace : Matrix.trace (PauliString.matrix (PauliString.identity 0)) = 1 := by simp

/-- A non-Hermitian scalar phase is retained by the trace, rather than discarded. -/
theorem imaginary_identity_trace :
    Matrix.trace (PhasedPauli.matrix (⟨1, PauliString.identity 1⟩ : PhasedPauli 1)) =
      2 * Complex.I := by
  simp [PhasedPauli.matrix, Matrix.trace_smul, Matrix.trace_one, SQIR.Register, mul_comm]

/-- A zero symplectic value is equivalent to exact word commutation. -/
theorem bell_word_commutation : Commute (bell 0).word.matrix (bell 1).word.matrix :=
  (Binary.commute_iff _ _).mpr bell_symplectic

/-- info: true -/
#guard_msgs in
#eval Binary.checkIndependent bell

/-- info: false -/
#guard_msgs in
#eval Binary.checkCommuting (![x, z] : Fin 2 → PhasedPauli 1)

end HeisenbergLogicTests.Binary
