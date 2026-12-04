/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.Hopf

/-!
# Consumers of the source Hopf presentation

The signature contains only the original twelve laws. The alternate antipode is absent
from these laws, and its uniqueness theorem must consume the independently supplied
semantic inverse premise. Derived diagrams are tested on a non-full selected domain of
an infinite carrier as well as the source Boolean carrier.
-/

namespace TensorLean.Tests.Examples.Hopf

open TensorLean TensorLean.Examples

private def sourceDomain : Domain Bool := ⟨[false, true]⟩
private def selectedDomain : Domain ℕ := ⟨[0, 1]⟩

private theorem source_wf : sourceDomain.WellFormed := by
  simp [sourceDomain, Domain.WellFormed]

private theorem selected_wf : selectedDomain.WellFormed := by
  simp [selectedDomain, Domain.WellFormed]

/-- The desired derived results are not inserted into a larger axiom list. -/
example : Hopf.presentation.length = 12 := rfl

private def usesAlternate : {n m : ℕ} → AProp Hopf.Label n m → Bool
  | _, _, .generator g _ _ => decide (g = 5)
  | _, _, .compose f g => usesAlternate f || usesAlternate g
  | _, _, .stack f g => usesAlternate f || usesAlternate g
  | _, _, _ => false

/-- Label five is entirely unconstrained by the chosen twelve equations. -/
example : Hopf.presentation.all
    (fun rule => !(usesAlternate rule.lhs || usesAlternate rule.rhs)) = true := by decide

example : usesAlternate Hopf.alternate = true := rfl

/-- The source permutation lists input positions in output order. -/
example : (match Hopf.shuffle3 with
    | .permutation ports => List.ofFn (fun i => (ports.symm i).val)
    | _ => []) = [0, 3, 1, 4, 2, 5] := by decide

/-- The noncommutative presentation has distinct raw multiplication orders. This is a
syntax observation, not a claim that the generated theory decides inequivalence. -/
example : Hopf.mul ≠ AProp.compose (.swap 1 1) Hopf.mul := by
  intro h
  change AProp.generator (0 : Fin 6) 2 1 =
    AProp.compose (.swap 1 1) (AProp.generator (0 : Fin 6) 2 1) at h
  cases h

example : Hopf.Eqv sourceDomain
    (.compose (Hopf.stack Hopf.mul (.identity 1)) Hopf.mul)
    (.compose (Hopf.stack (.identity 1) Hopf.mul) Hopf.mul) := Hopf.assoc sourceDomain

example : Hopf.Eqv sourceDomain
    (.compose (Hopf.stack Hopf.mul2 (.identity 2)) Hopf.mul2)
    (.compose (Hopf.stack (.identity 2) Hopf.mul2) Hopf.mul2) :=
  Hopf.assoc2 sourceDomain source_wf

example : Hopf.Eqv selectedDomain
    (.compose Hopf.comul2 (Hopf.stack (.identity 2) Hopf.counit2)) (.identity 2) :=
  Hopf.counitR2 selectedDomain selected_wf

example : Hopf.Eqv selectedDomain
    (.compose (.compose Hopf.comul2 (Hopf.stack (.identity 2) Hopf.antipode2)) Hopf.mul2)
    (Hopf.stack Hopf.counit2 Hopf.unit2) := Hopf.antiR2 selectedDomain selected_wf

example : Hopf.Eqv sourceDomain
    (.compose (Hopf.stack Hopf.unit3 (.identity 3)) Hopf.mul3) (.identity 3) :=
  Hopf.unitL3 sourceDomain source_wf

/-- Only the semantic left-inverse premise is needed; no literal syntax equality is assumed. -/
example (inverse : Hopf.Eqv sourceDomain
    (.compose (.compose Hopf.comul (Hopf.stack Hopf.alternate (.identity 1))) Hopf.mul)
    (.compose Hopf.counit Hopf.unit)) :
    Hopf.Eqv sourceDomain Hopf.alternate Hopf.antipode :=
  Hopf.sp_is_s sourceDomain source_wf inverse

example : Hopf.Eqv selectedDomain (.compose Hopf.mul Hopf.antipode)
    (.compose (.compose (Hopf.stack Hopf.antipode Hopf.antipode) (.swap 1 1)) Hopf.mul) :=
  Hopf.s_anti_hm selectedDomain selected_wf

example : Hopf.Eqv selectedDomain (.compose Hopf.mul Hopf.antipodeSquared)
    (.compose (Hopf.stack Hopf.antipodeSquared Hopf.antipodeSquared) Hopf.mul) :=
  Hopf.s2_hm selectedDomain selected_wf

/-- Base rule validity itself retains the raw enumeration, without requiring WellFormed. -/
example : Hopf.Eqv (⟨[0, 0]⟩ : Domain ℕ) (.compose Hopf.unit Hopf.comul)
    (Hopf.stack Hopf.unit Hopf.unit) := Hopf.ucp _

example : ¬ (⟨[0, 0]⟩ : Domain ℕ).WellFormed := by
  simp [Domain.WellFormed]

end TensorLean.Tests.Examples.Hopf
