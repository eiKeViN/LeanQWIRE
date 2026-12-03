/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Tactic.SMC
import TensorLean.Theory.Signature
import Mathlib.Basic.Complex.Basic

/-! Public reflection clients with mathematical labels that have no executable equality. -/

namespace TensorLean.Tests.Tactics

open TensorLean

example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) (g : G) :
    AProp.SemanticEq d I (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  tensor_smc

/-- Interchange is checked structurally, without evaluating any entry of the four boxes. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) (a b c e : G) :
    AProp.SemanticEq d I
      (.compose (.stack (.generator a 1 1) (.generator b 1 1))
        (.stack (.generator c 1 1) (.generator e 1 1)))
      (.stack (.compose (.generator a 1 1) (.generator c 1 1))
        (.compose (.generator b 1 1) (.generator e 1 1))) := by
  tensor_smc

/-- The shared table retains the same opaque atom on opposite sides of a swap. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) (a b : G) :
    AProp.SemanticEq d I
      (.compose (.stack (.generator a 1 1) (.generator b 1 1)) (.swap 1 1))
      (.compose (.swap 1 1) (.stack (.generator b 1 1) (.generator a 1 1))) := by
  tensor_smc

/-- No default generator label is needed for an empty atom table. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    AProp.SemanticEq d I (.compose (.swap 1 1) (.swap 1 1)) (.identity 2) := by
  tensor_smc

/-- Compact snake identity: the graph contains a wire, rather than a discarded scalar. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    AProp.SemanticEq d I
      (AProp.compose
        (AProp.stack (n := 0) (m := 2) (p := 1) (q := 1)
          (AProp.cup (G := G) 1) (AProp.identity 1))
        (AProp.stack (n := 1) (m := 1) (p := 2) (q := 0)
          (AProp.identity 1) (AProp.cap 1)))
      (.identity 1) := by
  tensor_smc

/-- Cleanup changes only the selected side and leaves an ordinary semantic goal. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) (g : G) :
    AProp.SemanticEq d I (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  tensor_clean lhs
  exact AProp.SemanticEq.refl d I _

example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) (g : G) :
    AProp.SemanticEq d I (.generator g 1 1) (.compose (.generator g 1 1) (.identity 1)) := by
  tensor_clean rhs
  exact AProp.SemanticEq.refl d I _

example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) (g : G) :
    AProp.SemanticEq d I (.compose (.identity 1) (.generator g 1 1))
      (.compose (.generator g 1 1) (.identity 1)) := by
  tensor_clean
  exact AProp.SemanticEq.refl d I _

/-- Cleanup preserves the generated-theory relation in the residual goal. -/
example {G A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)
    (signature : Theory.Signature G) (g : G) :
    Theory.Equivalent d signature
      (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  tensor_clean lhs
  exact Theory.Equivalent.refl _

/-- Total syntax cleanup retains the actual scalar loop while removing a zero-wire unit. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    AProp.SemanticEq d I
      (.compose (.identity 0) (.compose (.cup 1) (.cap 1)))
      (.compose (.cup 1) (.cap 1)) := by
  tensor_clean lhs
  exact AProp.SemanticEq.refl d I _

/-- Source zero-wire structural cases require no choice of generator label. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    AProp.SemanticEq d I (.stack (.identity 1) (.identity 2)) (.identity 3) := by
  tensor_clean lhs
  exact AProp.SemanticEq.refl d I _

example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    AProp.SemanticEq d I (.cup 0) (.identity 0) := by
  tensor_clean lhs
  exact AProp.SemanticEq.refl d I _

/-- Missing duplicate-freedom is a genuine failure, not an admitted side condition. -/
example (_I : ℕ → List ℕ → List ℕ → ℕ) : True := by
  fail_if_success
    have : AProp.SemanticEq (⟨[0, 0]⟩ : Domain ℕ) _I
        (.compose (.identity 1) (.generator 3 1 1)) (.generator 3 1 1) := by
      tensor_smc
  trivial

/-- Real/complex parameters are arbitrary Lean terms, never a decidable semantic oracle. -/
example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : (ℝ × ℂ) → List A → List A → R)
    (angle : ℝ) (phase : ℂ) :
    AProp.SemanticEq d I
      (.compose (.generator (angle, phase) 1 1) (.identity 1))
      (.generator (angle, phase) 1 1) := by
  tensor_smc

/-- The same structural engine proves equality in the actual generated scalar theory. -/
example {G A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)
    (signature : Theory.Signature G) (g : G) :
    Theory.Equivalent d signature
      (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  tensor_smc

example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R) {n m : ℕ} (t : AProp G n m) :
    AProp.SemanticEq d I t t := by
  tensor_smc

/-- A changed label is not silently folded into the same reflection atom. -/
example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (_hd : d.WellFormed) (_I : ℕ → List A → List A → R) : True := by
  fail_if_success
    have : AProp.SemanticEq d _I (.generator 3 1 1) (.generator 4 1 1) := by tensor_smc
  trivial

/-- Ordered boundary ports cannot be ignored even when there are no generator edges. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (_hd : d.WellFormed) (_I : G → List A → List A → R) : True := by
  fail_if_success
    have : AProp.SemanticEq d _I (.swap 1 1) (.identity 2) := by tensor_smc
  trivial

/-- A cup/cap scalar loop is retained, so it cannot be mistaken for the empty graph. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (_hd : d.WellFormed) (_I : G → List A → List A → R) : True := by
  fail_if_success
    have : AProp.SemanticEq d _I (.compose (.cup 1) (.cap 1)) (.identity 0) := by tensor_smc
  trivial

/-- Unknown diagram structure fails cleanly instead of inventing a generator interpretation. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (_hd : d.WellFormed) (_I : G → List A → List A → R)
    (_t : AProp G 1 1) (_g : G) : True := by
  fail_if_success
    have : AProp.SemanticEq d _I _t (.generator _g 1 1) := by tensor_smc
  trivial

example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (_hd : d.WellFormed) (_I : G → List A → List A → R) (_g : G) :
    AProp.SemanticEq d _I (.compose (.generator _g 1 1) (.identity 1)) (.generator _g 1 1) := by
  tensor_smc

/-- Introducing a local proof adds elaborator metadata to the goal; reflection ignores it. -/
example {G A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)
    (signature : Theory.Signature G) (g : G) :
    Theory.Equivalent d signature
      (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  have unusedFact : True := True.intro
  tensor_clean lhs
  guard_target =~ Theory.Equivalent d signature (.generator g 1 1) (.generator g 1 1)
  exact Theory.Equivalent.refl _

private abbrev Presented {G A : Type*} [DecidableEq A]
    (d : Domain A) (signature : Theory.Signature G) {n m : ℕ}
    (left right : AProp G n m) : Prop := Theory.Equivalent d signature left right

/-- A caller's definitional relation alias retains the generated-theory meaning. -/
example {G A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)
    (signature : Theory.Signature G) (g : G) :
    Presented d signature
      (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  tensor_smc

/-- Local let-bound relation aliases are exposed without unfolding scalar congruences. -/
example {G A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)
    (signature : Theory.Signature G) (g : G) :
    let relation : AProp G 1 1 → AProp G 1 1 → Prop := Theory.Equivalent d signature
    relation (.compose (.identity 1) (.generator g 1 1)) (.generator g 1 1) := by
  tensor_smc

end TensorLean.Tests.Tactics
