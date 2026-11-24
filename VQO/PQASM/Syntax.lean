/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Semantics

/-! # PQASM source syntax and symbolic evaluation

Literal source correspondence: `PQASM.v` at VQO `e57d3fc`. Hadamard uses the
source's symbolic `up_h`, which discards a general Phi relative phase. Thus
syntactic inverse involution alone does not assert semantic reversibility.
-/

@[expose] public section
namespace VQO.PQASM

abbrev Pos {r : Nat} (sizes : Fin r → Nat) := OQASM.Pos sizes
abbrev State (k : Nat) {r : Nat} (sizes : Fin r → Nat) := OQASM.State k sizes

inductive Expr {r : Nat} (sizes : Fin r → Nat) where
  | oqasm (body : OQASM.Expr sizes)
  | h (p : Pos sizes)
  | seq (first second : Expr sizes)
  deriving DecidableEq, Repr

namespace Expr

def inverse {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Expr sizes
  | .oqasm e => .oqasm e.inverse
  | .h p => .h p
  | .seq a b => .seq b.inverse a.inverse

@[simp] theorem inverse_inverse {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.inverse = e := by induction e <;> simp [inverse, *]

def eval {k r : Nat} {sizes : Fin r → Nat} : Expr sizes → State k sizes → State k sizes
  | .oqasm e, s => e.eval s
  | .h p, s => Function.update s p (OQASM.State.hadamard (s p))
  | .seq a b, s => b.eval (a.eval s)

def support {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Finset (Pos sizes)
  | .oqasm e => e.support
  | .h p => {p}
  | .seq a b => a.support ∪ b.support

def WellFormed {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Prop
  | .oqasm e => e.WellFormed
  | .h _ => True
  | .seq a b => a.WellFormed ∧ b.WellFormed

/-- Positive precision is essential for the Boolean Hadamard phase. -/
def Precise {r : Nat} {sizes : Fin r → Nat} (k : Nat) : Expr sizes → Prop
  | .oqasm e => e.Precise k
  | .h _ => 0 < k
  | .seq a b => a.Precise k ∧ b.Precise k

@[simp] theorem support_inverse {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.support = e.support := by
  induction e <;> simp [inverse, support, *, Finset.union_comm]

@[simp] theorem wellFormed_inverse {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.WellFormed ↔ e.WellFormed := by
  induction e <;> simp [inverse, WellFormed, *, and_comm]

@[simp] theorem precise_inverse {k r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.Precise k ↔ e.Precise k := by
  induction e <;> simp [inverse, Precise, *, and_comm]

theorem eval_fresh {k r : Nat} {sizes : Fin r → Nat} (e : Expr sizes)
    (s : State k sizes) (p : Pos sizes) (hp : p ∉ e.support) : e.eval s p = s p := by
  induction e generalizing s with
  | oqasm e => exact e.eval_fresh s p hp
  | h q =>
    have hne : p ≠ q := by simpa [support] using hp
    simp [eval, Function.update_of_ne hne]
  | seq a b iha ihb =>
    have hh : p ∉ a.support ∧ p ∉ b.support := by simpa [support] using hp
    exact (ihb _ hh.2).trans (iha _ hh.1)

end Expr
end VQO.PQASM
