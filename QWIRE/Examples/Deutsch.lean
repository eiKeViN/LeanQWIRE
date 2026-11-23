/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Examples.HOASExamples.Basic

/-! # Deutsch's algorithm for every one-bit Boolean oracle -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace QWIRE.Examples

/-- The reversible embedding `|x,y⟩ ↦ |x,y xor f(x)⟩`. -/
def oraclePerm (f : Bool → Bool) : Equiv.Perm (Bool × Bool) where
  toFun p := (p.1, xor (f p.1) p.2)
  invFun p := (p.1, xor (f p.1) p.2)
  left_inv := by rintro ⟨a, b⟩; cases h : f a <;> cases b <;> simp [h]
  right_inv := by rintro ⟨a, b⟩; cases h : f a <;> cases b <;> simp [h]

/-- An oracle is a permutation gate, not a claim about an arbitrary matrix. -/
def oracle (f : Bool → Bool) : Circuit (.tensor .qubit .qubit) (.tensor .qubit .qubit) :=
  .gate (.permute ⟨trivial, trivial⟩ (oraclePerm f))

/-- Prepare `|+⟩ ⊗ |-⟩`. -/
noncomputable def deutschInput : Circuit .unit (.tensor .qubit .qubit) :=
  (preparePair false true).seq ((Gates.circuit Gates.H).par (Gates.circuit Gates.H))

/-- Deutsch's single oracle query and final interference step. -/
noncomputable def deutschQuantum (f : Bool → Bool) :
    Circuit .unit (.tensor .qubit .qubit) :=
  deutschInput.seq ((oracle f).seq ((Gates.circuit Gates.H).par (.id .qubit)))

/-- Measure the answer and discard the target, without postselection. -/
noncomputable def deutsch (f : Bool → Bool) : Circuit .unit .bit :=
  (deutschQuantum f).seq
    (((Circuit.gate .measure).par ((Circuit.gate .measure).seq (.gate .discard))).seq
      (.relabel (.unitRight .bit)))

/-- The initial target's relative phase is independent of the first register. -/
theorem deutschInput_correct (mode : Mode) (ρ : Matrix Unit Unit ℂ) (i j : Bool × Bool) :
    deutschInput.denote mode ρ i j =
      (if i.2 = j.2 then ρ () () / 4 else -(ρ () () / 4)) := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [deutschInput, preparePair, Gates.circuit, Gates.H, Gates.fromQubit, Qubit.H,
      finTwoEquiv, Circuit.denote, Gate.denote, WireIso.basis, MatrixMap.kron_def,
      MatrixMap.conj, MatrixMap.submatrix, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.single, Matrix.conjTranspose_apply,
      Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow, show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num] <;> constructor <;> ring

set_option maxHeartbeats 2000000 in
/-- The answer qubit is the XOR of the two function values after one oracle call. -/
theorem deutschQuantum_correct (f : Bool → Bool) (mode : Mode)
    (ρ : Matrix Unit Unit ℂ) (i j : Bool × Bool) :
    (deutschQuantum f).denote mode ρ i j =
      if i.1 = xor (f false) (f true) ∧ j.1 = xor (f false) (f true) then
        (if i.2 = j.2 then ρ () () / 2 else -(ρ () () / 2)) else 0 := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  change (((Gates.circuit Gates.H).par (.id .qubit)).denote mode
    ((oracle f).denote mode (deutschInput.denote mode ρ))) (a, b) (c, d) = _
  have hinput : deutschInput.denote mode ρ =
      fun i j => if i.2 = j.2 then ρ () () / 4 else -(ρ () () / 4) := by
    ext i j
    exact deutschInput_correct mode ρ i j
  rw [hinput]
  cases h₀ : f false <;> cases h₁ : f true <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [oracle, oraclePerm, Gates.circuit, Gates.H, Gates.fromQubit, Qubit.H,
      finTwoEquiv, Circuit.denote, Gate.denote, MatrixMap.kron_def, MatrixMap.conj,
      MatrixMap.submatrix, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.single, Matrix.conjTranspose_apply, h₀, h₁,
      Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow, show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num] <;>
    simp <;> constructor <;> ring

/-- Deutsch's algorithm returns zero for constant functions and one for balanced functions. -/
theorem deutsch_correct (f : Bool → Bool) (mode : Mode) (ρ : Matrix Unit Unit ℂ)
    (i j : Bool) :
    (deutsch f).denote mode ρ i j =
      if i = xor (f false) (f true) ∧ j = xor (f false) (f true) then ρ () () else 0 := by
  change (((Circuit.gate .measure).par
    ((Circuit.gate .measure).seq (.gate .discard))).denote mode
      ((deutschQuantum f).denote mode ρ)) (i, ()) (j, ()) = _
  have hquantum : (deutschQuantum f).denote mode ρ = fun i j =>
      if i.1 = xor (f false) (f true) ∧ j.1 = xor (f false) (f true) then
        (if i.2 = j.2 then ρ () () / 2 else -(ρ () () / 2)) else 0 := by
    ext i j
    exact deutschQuantum_correct f mode ρ i j
  rw [hquantum]
  cases h₀ : f false <;> cases h₁ : f true <;> cases i <;> cases j <;>
    simp [Circuit.denote, Gate.denote, MatrixMap.measureBasis,
      MatrixMap.kron_def, MatrixMap.submatrix, Matrix.submatrix_apply,
      LinearMap.comp_apply, Matrix.single,
      Matrix.trace]

end QWIRE.Examples
