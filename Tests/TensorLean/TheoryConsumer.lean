/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Theory

/-!
# Independent consumers of the generated scalar theory

No generator matrix entries or rule equations are chosen. A singleton selected domain
already equates a closed wire with the scalar identity, even though their incidence
graphs have different vertex carriers. This distinguishes supported scalar-theory equality
from graph isomorphism or a syntax relation generated only by declared equations.
-/

namespace TensorLean.Tests.TheoryConsumer

open TensorLean

private def noRules (G : Type*) : Theory.Signature G where
  labels := ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  rules := fun _ _ => False

private def singleton : Domain ℕ := ⟨[7]⟩

private def loop : AProp ℕ 0 0 := .compose (.cup 1) (.cap 1)

private def unitScalar : AProp ℕ 0 0 := .identity 0

/-- The free scalar model knows the selected dimension, without a generator valuation. -/
public theorem singleton_loop_equivalent (a : ℕ) (signature : Theory.Signature ℕ) :
    Theory.Equivalent (⟨[a]⟩ : Domain ℕ) signature
      (.compose (.cup 1) (.cap 1)) (.identity 0) := by
  intro v w _ _
  have balanced : Tensor.left (n := 1) (m := 1)
      (Fin.cons a (Fin.cons a (Fin.elim0 : Fin 0 → ℕ))) =
      Tensor.right (n := 1) (m := 1) (Fin.cons a (Fin.cons a Fin.elim0)) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  have h : AProp.eval (⟨[a]⟩ : Domain ℕ) (Theory.symbolicInterpretation (G := ℕ))
      (.compose (.cup 1) (.cap 1)) v w =
      AProp.eval (⟨[a]⟩ : Domain ℕ) Theory.symbolicInterpretation (.identity 0) v w := by
    simp [AProp.eval, Tensor.compose, Tensor.cup, Tensor.cap,
      Tensor.identity, Domain.sum, Domain.power, balanced,
      Subsingleton.elim v w]
  rw [h]
  exact (Theory.scalarCongruence (⟨[a]⟩ : Domain ℕ) signature).refl _

example : Theory.Equivalent singleton (noRules ℕ) loop unitScalar :=
  singleton_loop_equivalent 7 (noRules ℕ)

/-- The closed wire has a genuine quotient vertex, retained by the graph construction. -/
private def loopVertex : loop.toGraph.Vertex :=
  Setoid.FiniteGenerated.map _ (Sum.inl (0 : Fin 1))

/-- Scalar-theory equality does not assert graph isomorphism. -/
theorem loop_not_isomorphic_unit :
    ¬ Hypergraph.Isomorphic loop.toGraph.graph unitScalar.toGraph.graph := by
  intro ⟨iso⟩
  exact Fin.elim0 (iso.vertices loopVertex)

end TensorLean.Tests.TheoryConsumer
