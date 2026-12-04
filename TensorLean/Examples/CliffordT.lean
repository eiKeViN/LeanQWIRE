/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Theory
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import TensorLean.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The source Clifford+T presentation and its concrete model

The presentation declares exactly the Hadamard involution equation. All four generators
have their source Boolean/complex interpretation, extended by zero at other arities.
Concrete validity of the one declared rule is proved before abstract consequences are
instantiated. This module is an example import, not a dependency of the semantic core.
-/

@[expose] public section

noncomputable section

namespace TensorLean.Examples.CliffordT

open TensorLean

/-- The selected Boolean domain, in the source's false-before-true order. -/
def boolDomain : Domain Bool := ⟨[false, true]⟩

theorem boolDomain_wellFormed : boolDomain.WellFormed := by
  simp [Domain.WellFormed, boolDomain]

/-- The concrete gate family retained independently from the finite signature labels. -/
inductive Gate where
  | hadamard | phase | cnot | t
  deriving DecidableEq, Repr

/-- The source normalized Hadamard entry. -/
def hadamard (a b : Bool) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ * if a && b then -1 else 1

/-- Fixed-arity generator meanings; mismatched ordered-list arities are zero. -/
def gateInterpretation : Gate → List Bool → List Bool → ℂ
  | .hadamard, [a], [b] => hadamard a b
  | .phase, [a], [b] => if a && b then Complex.I else if a ^^ b then 0 else 1
  | .cnot, [a, b], [c, e] => if a = c ∧ e = (a ^^ b) then 1 else 0
  | .t, [a], [b] =>
      if a && b then (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * Complex.I
      else if a ^^ b then 0 else 1
  | _, _, _ => 0

def ah : AProp Gate 1 1 := .generator .hadamard 1 1
def phaseGate : AProp Gate 1 1 := .generator .phase 1 1
def acnot : AProp Gate 2 2 := .generator .cnot 2 2
def tGate : AProp Gate 1 1 := .generator .t 1 1

private theorem inv_sqrt_sq :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  congr 1
  norm_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem boundary_one (v : Boundary Bool 1) : v = fun _ => v 0 := by
  funext i
  exact congrArg v (Subsingleton.elim i 0)

/-- Actual concrete Hadamard involution, with no abstract-rule premise. -/
theorem H_H : AProp.SemanticEq boolDomain gateInterpretation (.compose ah ah) (.identity 1) := by
  intro v w _ _
  rw [boundary_one v, boundary_one w]
  cases v 0 <;> cases w 0 <;>
    simp [AProp.eval, ah, gateInterpretation, hadamard, Tensor.compose, Tensor.identity,
      Domain.sum, Domain.power, boolDomain, List.ofFn_succ, inv_sqrt_sq,
      mul_neg, neg_mul]
  all_goals norm_num
  all_goals decide

/-- Source finite-label decoding. -/
def finToGate (i : Fin 4) : Gate :=
  match i.val with
  | 0 => .hadamard
  | 1 => .phase
  | 2 => .cnot
  | _ => .t

/-- Source finite-label encoding. -/
def gateToFin : Gate → Fin 4
  | .hadamard => 0
  | .phase => 1
  | .cnot => 2
  | .t => 3

@[simp] theorem finToGate_gateToFin (g : Gate) : finToGate (gateToFin g) = g := by
  cases g <;> rfl

@[simp] theorem gateToFin_finToGate (i : Fin 4) : gateToFin (finToGate i) = i := by
  fin_cases i <;> rfl

/-- The two source label maps form a native equivalence, without a cancellation instance. -/
def gateEquiv : Fin 4 ≃ Gate where
  toFun := finToGate
  invFun := gateToFin
  left_inv := gateToFin_finToGate
  right_inv := finToGate_gateToFin

def h : AProp (Fin 4) 1 1 := .generator 0 1 1
def s : AProp (Fin 4) 1 1 := .generator 1 1 1
def cnot : AProp (Fin 4) 2 2 := .generator 2 2 2
def t : AProp (Fin 4) 1 1 := .generator 3 1 1

def involutionRule : Theory.Rule (Fin 4) := ⟨1, 1, .compose h h, .identity 1⟩

/-- The source declares no S, T or CNOT equation in this theory. -/
def signature : Theory.Signature (Fin 4) :=
  .ofList ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩ [involutionRule]

def interpretation (g : Fin 4) : List Bool → List Bool → ℂ := gateInterpretation (finToGate g)

theorem H_H_finite :
    AProp.SemanticEq boolDomain interpretation (.compose h h) (.identity 1) := by
  simpa [AProp.SemanticEq, AProp.eval, h, ah, interpretation, finToGate] using H_H

/-- Concrete validity discharges the one-rule presentation's actual model obligations. -/
def model : Theory.Model boolDomain signature ℂ :=
  Theory.Model.ofList boolDomain signature.labels [involutionRule] interpretation
    (by intro g k h xs ys _ _; cases h; rfl)
    (by
      intro rule member
      have hr := List.mem_singleton.mp member
      subst rule
      exact H_H_finite)

theorem H_H_syntax {A : Type*} [DecidableEq A] (d : Domain A) :
    Theory.Equivalent d signature (.compose h h) (.identity 1) := by
  apply Theory.rules_hold
  exact List.mem_singleton_self _

/-- The source crossing proof uses matching across stacking and a swap. -/
theorem test_rewrite_syntax {A : Type*} [DecidableEq A]
    (d : Domain A) (hd : d.WellFormed) :
    Theory.Equivalent d signature
      (.compose (.compose (.stack h (.identity 1)) (.swap 1 1))
        (.stack (.identity 1) h)) (.swap 1 1) := by
  tensor_rw (H_H_syntax d) at lhs
  tensor_smc

/-- The same proof path uses the actual complex-valued rule, not an assumed model law. -/
theorem test_rewrite_semantics :
    AProp.SemanticEq boolDomain gateInterpretation
      (.compose (.compose (.stack ah (.identity 1)) (.swap 1 1))
        (.stack (.identity 1) ah)) (.swap 1 1) := by
  have hd := boolDomain_wellFormed
  tensor_rw H_H at lhs
  tensor_smc

end TensorLean.Examples.CliffordT
