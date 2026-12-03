/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Independent reflective-client consumers

The client is a typed one-dimensional weighted circuit with a separate resource counter.
Its chosen relation compares weights through a semiring homomorphism. The parity instance
therefore relates genuinely different integer tensors, while an exact complex instance
retains symbolic parameters without deciding their equality.
-/

open TensorLean

namespace Tests.TensorLean.Adapter

private def unitDomain : Domain Unit := ⟨[()]⟩

private theorem unit_wellFormed : unitDomain.WellFormed := by
  simp [unitDomain, Domain.WellFormed]

private theorem unit_power_length (n : ℕ) : (unitDomain.power n).elements.length = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [unitDomain, Domain.power] using ih

private theorem unit_supported (n : ℕ) (v : Boundary Unit n) :
    (unitDomain.power n).Supported v := by
  apply (unitDomain.supported_power n v).mpr
  intro i
  simp [unitDomain, Domain.Supported]

/-- This client has its own data and costed operations, rather than being APROP syntax. -/
private structure ScalarCircuit (R : Type*) (n m : ℕ) where
  weight : R
  cost : ℕ

private def serial [Mul R] (x : ScalarCircuit R n m) (y : ScalarCircuit R m k) :
    ScalarCircuit R n k := ⟨x.weight * y.weight, x.cost + y.cost + 1⟩

private def parallel [Mul R] (x : ScalarCircuit R n m) (y : ScalarCircuit R p q) :
    ScalarCircuit R (n + p) (m + q) := ⟨x.weight * y.weight, x.cost + y.cost⟩

private def scalarAdapter {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    DiagramAdapter (R := R) unitDomain (ScalarCircuit R) where
  setoid _ _ :=
    { r := fun x y => f x.weight = f y.weight
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ }
  compose := serial
  stack := parallel
  compose_congr := by
    intro n m k x x' y y' hx hy
    change f (x.weight * y.weight) = f (x'.weight * y'.weight)
    simp only [map_mul]
    exact congrArg₂ (· * ·) hx hy
  stack_congr := by
    intro n m p q x x' y y' hx hy
    change f (x.weight * y.weight) = f (x'.weight * y'.weight)
    simp only [map_mul]
    exact congrArg₂ (· * ·) hx hy
  interpret x := fun _ _ => x.weight
  reflect := by
    intro n m x y h
    exact congrArg f (h (fun _ => ()) (fun _ => ())
      (unit_supported _ _) (unit_supported _ _))
  interpret_compose := by
    intro n m k x y v w _ _
    change x.weight * y.weight = (unitDomain.power m).sum (fun _ => x.weight * y.weight)
    simp [Domain.sum_const, unit_power_length]
  interpret_stack := by
    intro n m p q x y v w _ _
    rfl

private def scalarInterpretation (weight : G → R) (g : G) (_ _ : List Unit) : R := weight g

private def scalarPrimitives {R S G : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (weight : G → R) :
    DiagramAdapter.DenotationData (scalarAdapter f) (scalarInterpretation weight) where
  identity _ := ⟨1, 0⟩
  swap _ _ := ⟨1, 0⟩
  cup _ := ⟨1, 0⟩
  cap _ := ⟨1, 0⟩
  permutation _ := ⟨1, 0⟩
  generator g _ _ := ⟨weight g, 1⟩
  identity_correct := by
    intro n
    constructor
    intro v w _ _
    simp [scalarAdapter, AProp.eval, Tensor.identity, Subsingleton.elim v w]
  swap_correct := by
    intro n m
    constructor
    intro v w _ _
    simp [scalarAdapter, AProp.eval, Tensor.swap,
      Subsingleton.elim v (Tensor.append (Tensor.right w) (Tensor.left w))]
  cup_correct := by
    intro n
    constructor
    intro v w _ _
    simp [scalarAdapter, AProp.eval, Tensor.cup, Tensor.identity,
      Subsingleton.elim (Tensor.left w) (Tensor.right w)]
  cap_correct := by
    intro n
    constructor
    intro v w _ _
    simp [scalarAdapter, AProp.eval, Tensor.cap, Tensor.identity,
      Subsingleton.elim (Tensor.left v) (Tensor.right v)]
  permutation_correct := by
    intro n m ports
    constructor
    intro v w _ _
    simp [scalarAdapter, AProp.eval, Tensor.permutation, Subsingleton.elim v (w ∘ ports)]
  generator_correct := by
    intro g n m
    constructor
    intro v w _ _
    rfl

/-- Arbitrary complex parameters are carried in labels; no equality on complex atoms is used. -/
example (z w : ℂ) :
    (scalarAdapter (RingHom.id ℂ)).Quote (scalarInterpretation (id : ℂ → ℂ))
      (serial (⟨z, 1⟩ : ScalarCircuit ℂ 1 2) (⟨w, 1⟩ : ScalarCircuit ℂ 2 3))
      (.compose (.generator z 1 2) (.generator w 2 3)) :=
  ((scalarPrimitives (RingHom.id ℂ) id).generator_correct z 1 2).compose
    ((scalarPrimitives (RingHom.id ℂ) id).generator_correct w 2 3)

/-- Semantic associativity transfers back to a concrete costed client. -/
example (z w u : ℂ) :
    (scalarAdapter (RingHom.id ℂ)).Rel
      (serial (serial (⟨z, 1⟩ : ScalarCircuit ℂ 1 2) (⟨w, 1⟩ : ScalarCircuit ℂ 2 3))
        (⟨u, 1⟩ : ScalarCircuit ℂ 3 4))
      (serial (⟨z, 1⟩ : ScalarCircuit ℂ 1 2)
        (serial (⟨w, 1⟩ : ScalarCircuit ℂ 2 3) (⟨u, 1⟩ : ScalarCircuit ℂ 3 4))) := by
  have hd := unit_wellFormed
  let P := scalarPrimitives (RingHom.id ℂ) (id : ℂ → ℂ)
  tensor_quote using
    (((P.generator_correct z 1 2).compose (P.generator_correct w 2 3)).compose
      (P.generator_correct u 3 4)),
    ((P.generator_correct z 1 2).compose
      ((P.generator_correct w 2 3).compose (P.generator_correct u 3 4)))
  tensor_smc

/-- Every constructor, including compact structure and port permutations, denotes soundly. -/
example (z : ℂ) :
    (scalarAdapter (RingHom.id ℂ)).Denote (scalarInterpretation (id : ℂ → ℂ))
      (.compose (.stack (.cup 1) (.generator z 0 1))
        (.stack (.permutation (Equiv.refl (Fin 2))) (.identity 1)))
      ((scalarPrimitives (RingHom.id ℂ) id).denote
        (.compose (.stack (.cup 1) (.generator z 0 1))
          (.stack (.permutation (Equiv.refl (Fin 2))) (.identity 1)))) :=
  (scalarPrimitives (RingHom.id ℂ) id).denote_correct _

private def parity : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

/-- A genuinely coarser client relation: these integer tensors are unequal. -/
example : (scalarAdapter parity).Rel
    (⟨3, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) := by
  change (3 : ZMod 2) = 1
  decide

example : ¬ Tensor.EqOn unitDomain
    ((scalarAdapter parity).interpret (⟨3, 1⟩ : ScalarCircuit ℤ 1 1))
    ((scalarAdapter parity).interpret (⟨1, 4⟩ : ScalarCircuit ℤ 1 1)) := by
  intro h
  have wrong : (3 : ℤ) = 1 := h (fun _ => ()) (fun _ => ())
    (unit_supported _ _) (unit_supported _ _)
  exact (by decide : (3 : ℤ) ≠ 1) wrong

/-- The public client tactic uses the coarse rule inside a searched/certified context,
even though the rule does not preserve the exact integer tensor interpretation. -/
example :
    (scalarAdapter parity).Rel
      (serial (serial (⟨5, 1⟩ : ScalarCircuit ℤ 1 1) (⟨3, 1⟩ : ScalarCircuit ℤ 1 1))
        (⟨7, 1⟩ : ScalarCircuit ℤ 1 1))
      (serial (serial (⟨5, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1))
        (⟨7, 1⟩ : ScalarCircuit ℤ 1 1)) := by
  have hd := unit_wellFormed
  let P := scalarPrimitives parity (id : ℤ → ℤ)
  have rule : (scalarAdapter parity).Rel
      (⟨3, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) := by
    change (3 : ZMod 2) = 1
    decide
  have qtarget := ((P.generator_correct 5 1 1).compose (P.generator_correct 3 1 1)).compose
    (P.generator_correct 7 1 1)
  have qpattern := P.generator_correct 3 1 1
  tensor_client_rw rule using P, qtarget, qpattern at lhs occurrence 0
  rfl

/-- Right-side control changes the quoted right client and reverses the final transport. -/
example :
    (scalarAdapter parity).Rel
      (serial (serial (⟨5, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1))
        (⟨7, 1⟩ : ScalarCircuit ℤ 1 1))
      (serial (serial (⟨5, 1⟩ : ScalarCircuit ℤ 1 1) (⟨3, 1⟩ : ScalarCircuit ℤ 1 1))
        (⟨7, 1⟩ : ScalarCircuit ℤ 1 1)) := by
  have hd := unit_wellFormed
  let P := scalarPrimitives parity (id : ℤ → ℤ)
  have rule : (scalarAdapter parity).Rel
      (⟨3, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) := by
    change (3 : ZMod 2) = 1
    decide
  have qtarget := ((P.generator_correct 5 1 1).compose (P.generator_correct 3 1 1)).compose
    (P.generator_correct 7 1 1)
  tensor_client_rw rule using P, qtarget, P.generator_correct 3 1 1 at rhs occurrence 0
  rfl

/-- Reversing the client rule requires a quotation of its original right-hand side. -/
example :
    (scalarAdapter parity).Rel
      (serial (serial (⟨5, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1))
        (⟨7, 1⟩ : ScalarCircuit ℤ 1 1))
      (serial (serial (⟨5, 1⟩ : ScalarCircuit ℤ 1 1) (⟨3, 1⟩ : ScalarCircuit ℤ 1 1))
        (⟨7, 1⟩ : ScalarCircuit ℤ 1 1)) := by
  have hd := unit_wellFormed
  let P := scalarPrimitives parity (id : ℤ → ℤ)
  have rule : (scalarAdapter parity).Rel
      (⟨3, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) := by
    change (3 : ZMod 2) = 1
    decide
  have qone : (scalarAdapter parity).Quote (scalarInterpretation (id : ℤ → ℤ))
      (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) (.generator 1 1 1) := ⟨fun _ _ _ _ => rfl⟩
  have qtarget := ((P.generator_correct 5 1 1).compose qone).compose
    (P.generator_correct 7 1 1)
  tensor_client_rw ← rule using P, qtarget, qone at lhs occurrence 0
  rfl

/-- Missing occurrences, mismatched quotation and nonrules fail before changing the goal. -/
example :
    (scalarAdapter parity).Rel
      (serial (⟨3, 1⟩ : ScalarCircuit ℤ 1 1) (⟨7, 1⟩ : ScalarCircuit ℤ 1 1))
      (serial (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) (⟨7, 1⟩ : ScalarCircuit ℤ 1 1)) := by
  have hd := unit_wellFormed
  let P := scalarPrimitives parity (id : ℤ → ℤ)
  have rule : (scalarAdapter parity).Rel
      (⟨3, 1⟩ : ScalarCircuit ℤ 1 1) (⟨1, 4⟩ : ScalarCircuit ℤ 1 1) := by
    change (3 : ZMod 2) = 1
    decide
  have qtarget := (P.generator_correct 3 1 1).compose (P.generator_correct 7 1 1)
  have qpattern := P.generator_correct 3 1 1
  have wrongModel := (scalarPrimitives (RingHom.id ℤ) (id : ℤ → ℤ)).generator_correct 3 1 1
  fail_if_success tensor_client_rw rule using P, qtarget, qpattern at lhs occurrence 1
  fail_if_success tensor_client_rw rule using P, qtarget, P.generator_correct 7 1 1 at lhs
  fail_if_success tensor_client_rw rule using P, qtarget, wrongModel at lhs
  fail_if_success tensor_client_rw True.intro using P, qtarget, qpattern at lhs
  tensor_client_rw rule using P, qtarget, qpattern
  rfl

/-- Reflection for an exact tensor goal does not identify resource counters as data. -/
example : (scalarAdapter (RingHom.id ℂ)).Rel
    (⟨1, 0⟩ : ScalarCircuit ℂ 1 1) (⟨1, 37⟩ : ScalarCircuit ℂ 1 1) := rfl

example : (⟨(1 : ℂ), 0⟩ : ScalarCircuit ℂ 1 1) ≠ ⟨1, 37⟩ := by
  intro h
  have wrong := congrArg ScalarCircuit.cost h
  exact (by decide : 0 ≠ 37) wrong

end Tests.TensorLean.Adapter
