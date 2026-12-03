/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Tensor
import Mathlib.Data.ZMod.Defs

/-!
# Tensor consumer regressions

Concrete finite gates, arity-polymorphic generators and native matrix clients exercise the
public APIs. Infinite carrier types do not need a global `Fintype` instance.
-/

namespace TensorLean.Tests.Tensor

open TensorLean TensorLean.Tensor

private def boolDomain : Domain Bool := ⟨[false, true]⟩

private def notGate : Tensor Bool ℕ 1 1 :=
  fun v w => if w 0 = !v 0 then 1 else 0

/-- A classical involution composes correctly through the raw finite tensor evaluator. -/
example : EqOn boolDomain (compose boolDomain notGate notGate) (identity 1) := by
  intro v w _ _
  obtain ⟨a, rfl⟩ : ∃ a : Bool, v = fun _ => a :=
    ⟨v 0, funext fun i => congrArg v (Fin.eq_zero i)⟩
  obtain ⟨b, rfl⟩ : ∃ b : Bool, w = fun _ => b :=
    ⟨w 0, funext fun i => congrArg w (Fin.eq_zero i)⟩
  cases a <;> cases b <;> decide

/-- Tensor-product ordering is left-block before right-block. -/
example : stack notGate (identity 1) ![false, true] ![true, true] = 1 := by decide

/-- A cup creates correlated rather than independent output values. -/
example : (cup 1 : Tensor Bool ℕ 0 2) ![] ![false, true] = 0 := by decide

/-- Domain choices with the same carrier can be used together without competing instances. -/
example :
    compose (⟨[7]⟩ : Domain ℕ) (identity 1) (identity 1) (fun _ => 7) (fun _ => 7) =
      (1 : ℕ) ∧
    compose (⟨[7, 7]⟩ : Domain ℕ) (identity 1) (identity 1) (fun _ => 7) (fun _ => 7) =
      (2 : ℕ) := by decide

/-- Finite matrices retain exact semantics even when their carrier is the infinite type Nat. -/
example (d : Domain ℕ) (hd : d.WellFormed) (f g : Tensor ℕ (ZMod 2) 1 1) :
    toMatrix d (compose d f g) = toMatrix d f * toMatrix d g := toMatrix_compose d hd f g

/-- Closing a wire yields the selected dimension, including repeated enumeration entries. -/
example : contract (n := 0) (m := 0) (k := 1) (⟨[4, 4, 9]⟩ : Domain ℕ)
    (identity 1 : Tensor ℕ ℕ (0 + 1) (0 + 1)) ![] ![] = 3 := by decide

/-- A wrong output arity cannot accidentally activate a fixed-arity generator. -/
example (f : Tensor ℕ ℕ 1 1) : extend f 1 2 = 0 := extend_of_ne_right f (by decide)

/-- Three repeated one-wire gates use the native finite product interface. -/
example : stackCopies notGate 3 ![false, true, false] ![true, false, true] = 1 := by decide

end TensorLean.Tests.Tensor
