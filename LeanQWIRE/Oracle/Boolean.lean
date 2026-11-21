/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import LeanQWIRE.Types

/-! # Boolean expressions and reversible target updates

The source language corresponds to ReQWIRE's constants, variables, negation, conjunction and XOR.
Variable indices are bounded by the input register size.
-/

@[expose] public section

namespace LeanQWIRE.Oracle

abbrev Assignment (n : ℕ) := Fin n → Bool

/-- Finite Boolean expression source language. -/
inductive BoolExpr (n : ℕ) where
  | const (value : Bool)
  | var (index : Fin n)
  | not (body : BoolExpr n)
  | and (left right : BoolExpr n)
  | xor (left right : BoolExpr n)
  deriving DecidableEq, Repr

/-- Classical interpretation of the Boolean source language. -/
def BoolExpr.eval {n : ℕ} (e : BoolExpr n) (x : Assignment n) : Bool :=
  match e with
  | .const b => b
  | .var i => x i
  | .not e => !(e.eval x)
  | .and e f => e.eval x && f.eval x
  | .xor e f => e.eval x ^^ f.eval x

/-- Right-associated register of `n` qubits, retaining its terminal unit factor. -/
def register : ℕ → Wire
  | 0 => .unit
  | n + 1 => .tensor .qubit (register n)

theorem register_isQuantum (n : ℕ) : (register n).IsQuantum := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

/-- Identify the finite product basis of a register with its Boolean assignments. -/
def registerEquiv : (n : ℕ) → (register n).Basis ≃ Assignment n
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ()
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by funext i; exact Fin.elim0 i }
  | n + 1 =>
    (Equiv.prodCongr (Equiv.refl Bool) (registerEquiv n)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))

/-- Reversible conditional NOT on a separate target bit. -/
def toggle {n : ℕ} (f : Assignment n → Bool) : Equiv.Perm (Assignment n × Bool) where
  toFun p := (p.1, p.2 ^^ f p.1)
  invFun p := (p.1, p.2 ^^ f p.1)
  left_inv p := by rcases p with ⟨x, t⟩; simp
  right_inv p := by rcases p with ⟨x, t⟩; simp

@[simp]
theorem toggle_apply {n : ℕ} (f : Assignment n → Bool) (x : Assignment n) (t : Bool) :
    toggle f (x, t) = (x, t ^^ f x) := rfl

/-- The source-level oracle contract updates only the target. -/
def oraclePerm {n : ℕ} (e : BoolExpr n) : Equiv.Perm (Assignment n × Bool) := toggle e.eval

end LeanQWIRE.Oracle
