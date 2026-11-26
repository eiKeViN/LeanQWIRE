/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Pauli.Product
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Exact traces of full-register Pauli words

A nonidentity word anticommutes with a local Pauli at a nonidentity coordinate.
Conjugation by that involution and cyclicity of trace force its trace to vanish.
-/

@[expose] public section

namespace HeisenbergLogic

namespace Pauli

@[simp] theorem product_comm (a b : Pauli) : product a b = product b a := by
  cases a <;> cases b <;> rfl

/-- A local atom which anticommutes with every nonidentity input label. -/
def antiAtom : Pauli → Pauli
  | .x => .z
  | _ => .x

end Pauli

namespace PauliString

variable {n : Nat}

@[simp] theorem product_comm (a b : PauliString n) : product a b = product b a := by
  funext q
  exact Pauli.product_comm _ _

theorem productPhase_single_left (q : Fin n) (a : Pauli) (w : PauliString n) :
    productPhase (single q a) w = Pauli.productPhase a (w q) := by
  unfold productPhase
  calc
    _ = Pauli.productPhase (single q a q) (w q) := by
      apply Finset.sum_eq_single q
      · intro j _ hj
        simp [single, identity, hj]
      · simp
    _ = _ := by simp [single]

theorem productPhase_single_right (q : Fin n) (w : PauliString n) (a : Pauli) :
    productPhase w (single q a) = Pauli.productPhase (w q) a := by
  unfold productPhase
  calc
    _ = Pauli.productPhase (w q) (single q a q) := by
      apply Finset.sum_eq_single q
      · intro j _ hj
        simp [single, identity, hj]
      · simp
    _ = _ := by simp [single]

/-- A nonidentity coordinate supplies an actual local anticommuting involution. -/
theorem local_anticommute (w : PauliString n) (q : Fin n) (hq : w q ≠ .i) :
    (Pauli.at q (Pauli.antiAtom (w q))).val * w.matrix =
      -(w.matrix * (Pauli.at q (Pauli.antiAtom (w q))).val) := by
  rw [← matrix_single, matrix_product, matrix_product,
    productPhase_single_left, productPhase_single_right, product_comm w]
  have hs : (Complex.I : ℂ) ^ Pauli.productPhase (Pauli.antiAtom (w q)) (w q) =
      -Complex.I ^ Pauli.productPhase (w q) (Pauli.antiAtom (w q)) := by
    cases hp : w q <;> simp_all [Pauli.antiAtom, Pauli.productPhase, pow_succ]
  rw [hs, neg_smul]

/-- Every nonidentity Pauli word has zero exact matrix trace. -/
theorem trace_matrix_eq_zero (w : PauliString n) (h : w ≠ identity n) :
    Matrix.trace w.matrix = 0 := by
  have hq : ∃ q, w q ≠ .i := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  obtain ⟨q, hq⟩ := hq
  let P := (Pauli.at q (Pauli.antiAtom (w q))).val
  have hp : P * P = 1 := by
    change (Pauli.at q (Pauli.antiAtom (w q)) * Pauli.at q (Pauli.antiAtom (w q))).val = _
    rw [Pauli.at_sq]
    rfl
  have ha : P * w.matrix = -(w.matrix * P) := local_anticommute w q hq
  have hc : P * w.matrix * P = -w.matrix := by
    rw [ha, neg_mul, mul_assoc, hp, mul_one]
  have ht : Matrix.trace w.matrix = -Matrix.trace w.matrix := by
    calc
      _ = Matrix.trace (P * w.matrix * P) := by
        rw [Matrix.trace_mul_cycle, hp, one_mul]
      _ = _ := by rw [hc, Matrix.trace_neg]
  linear_combination (1 / 2 : ℂ) * ht

/-- Trace retains the full register dimension exactly in the identity case. -/
theorem trace_matrix (w : PauliString n) :
    Matrix.trace w.matrix = if w = identity n then (2 : ℂ) ^ n else 0 := by
  split_ifs with h
  · subst w
    simp [Matrix.trace_one, SQIR.Register]
  · exact trace_matrix_eq_zero w h

end PauliString
end HeisenbergLogic
