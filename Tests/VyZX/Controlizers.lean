/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerRules
public import VyZX.CoreRules.AdditionControlRules

/-! # Both control branches, exact decoding and conditional sum contracts -/
@[expose] public section
namespace VyZXTests
open VyZX SQIR

theorem controlizer_uniform_zero_all_arities {n m : Nat} (d : ZX n m) :
    ZX.Exact (ZX.state0.compose (ZX.controlizer d)) (ZX.uniformState (n+m)) :=
  ZX.controlizer_state_zero d

theorem controlizer_one_all_arities {n m : Nat} (d : ZX n m) :
    ZX.Exact (ZX.state1.compose (ZX.controlizer d))
      (ZX.scale ((Real.sqrt 2 : ℂ)^(n+m)) d.procToState) :=
  ZX.controlizer_state_one d

theorem controlizer_input_first_entry {n m : Nat} (d : ZX n m) (y : Register (n+m)) :
    (ZX.controlizer d).denote y (constant 1 true) =
      (Real.sqrt 2 : ℂ)^(n+m) *
        d.denote (Register.splitAdd n m y).2 (Register.splitAdd n m y).1 := by
  simpa using (ZX.isControlized_iff_entries d _).mp (ZX.controlizer_correct d) y true

theorem controlizer_decoding_all_rectangles {n m : Nat} (d : ZX n m) :
    ZX.Exact d (ZX.scale ((Real.sqrt 2 : ℂ)⁻¹^(n+m))
      ((ZX.state1.compose (ZX.controlizer d)).stateToProc)) := ZX.controlizer_decode d

theorem controlizer_nullary_zero_still_uniform :
    ZX.Exact (ZX.state0.compose (ZX.controlizer (ZX.zero 0 0))) (ZX.uniformState 0) :=
  ZX.controlizer_state_zero _

theorem compose_controlizer_preserves_both_branches {n m k : Nat}
    (d : ZX n m) (e : ZX m k) (c₀ : ZX 1 (n+m)) (c₁ : ZX 1 (m+k))
    (h₀ : ZX.IsControlized d c₀) (h₁ : ZX.IsControlized e c₁) :
    ZX.IsControlized (d.compose e) (ZX.composeControlizer c₀ c₁) :=
  ZX.composeControlizer_correct d e c₀ c₁ h₀ h₁

theorem stack_controlizer_preserves_both_branches {n m k l : Nat}
    (d : ZX n m) (e : ZX k l) (c₀ : ZX 1 (n+m)) (c₁ : ZX 1 (k+l))
    (h₀ : ZX.IsControlized d c₀) (h₁ : ZX.IsControlized e c₁) :
    ZX.IsControlized (d.stack e) (ZX.stackControlizer c₀ c₁) :=
  ZX.stackControlizer_correct d e c₀ c₁ h₀ h₁

theorem controlled_sum_keeps_uniform_zero {n : Nat} (c₀ c₁ : ZX 1 n)
    (h₀ : ZX.IsControlledState c₀) (h₁ : ZX.IsControlledState c₁) :
    ZX.IsControlledState (ZX.sumControlizer c₀ c₁) :=
  ZX.sumControlizer_state_zero c₀ c₁ h₀ h₁

theorem controlled_sum_adds_only_the_one_branch {n : Nat} (c₀ c₁ : ZX 1 n)
    (h₀ : ZX.IsControlledState c₀) (h₁ : ZX.IsControlledState c₁) :
    (ZX.state1.compose (ZX.sumControlizer c₀ c₁)).denote =
      (ZX.state1.compose c₀).denote + (ZX.state1.compose c₁).denote :=
  ZX.sumControlizer_state_one c₀ c₁ h₀ h₁

theorem arbitrary_controlled_scalar_including_zero (z : ℂ) (c : ZX 1 0)
    (h : ZX.IsControlledScalar z c) :
    ∀ (y : Register 0) (x : Register 1), c.denote y x = if x 0 then z else 1 := by
  intro y x
  exact congrArg (fun A : Operator 1 0 => A y x) (ZX.controlledScalar_semantics h)

end VyZXTests
