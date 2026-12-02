/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Limits.Shapes.Exponential
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.Data.Fintype.Card

/-!
# One exponential pair need not extend to every output

The five-element diamond lattice `M₃` is a thin category. For an atom `a`, the
pair `(a, a)` has exponential `⊤`. The pair `(a, ⊥)` has no exponential, for any
representing object and any selection of product cones.
-/

@[expose] public section

namespace Tests.ForMathlib.Exponential.PairOnly

open CategoryTheory CategoryTheory.Limits

/-- The bottom, three pairwise incomparable atoms, and top of `M₃`. -/
inductive Diamond
  | bot | a | b | c | top
  deriving DecidableEq

namespace Diamond

instance : Fintype Diamond where
  elems := {bot, a, b, c, top}
  complete x := by cases x <;> simp

instance : LE Diamond := ⟨fun x y => x = bot ∨ x = y ∨ y = top⟩

instance : DecidableLE Diamond := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

instance : PartialOrder Diamond where
  le_refl x := .inr (.inl rfl)
  le_trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by
    intro x y
    cases x <;> cases y <;> decide

instance : BoundedOrder Diamond where
  bot := bot
  top := top
  bot_le _ := .inl rfl
  le_top _ := .inr (.inr rfl)

instance : Lattice Diamond where
  inf x y := if x = top then y else if y = top then x else if x = y then x else bot
  sup x y := if x = bot then y else if y = bot then x else if x = y then x else top
  inf_le_left := by intro x y; cases x <;> cases y <;> decide
  inf_le_right := by intro x y; cases x <;> cases y <;> decide
  le_inf := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  le_sup_left := by intro x y; cases x <;> cases y <;> decide
  le_sup_right := by intro x y; cases x <;> cases y <;> decide
  sup_le := by intro x y z; cases x <;> cases y <;> cases z <;> decide

example : Fintype.card Diamond = 5 := rfl

/-- Meet is a chosen categorical product, using the native preorder-category API. -/
def product (X Y : Diamond) : BinaryFan X Y :=
  BinaryFan.mk (P := X ⊓ Y) (homOfLE inf_le_left) (homOfLE inf_le_right)

/-- The atom has an exponential when the output is that same atom. -/
def atomSelf : ExponentialWitness a a top where
  product X := product X a
  productIsLimit X := Preorder.isLimitBinaryFan X a
  evaluation := homOfLE inf_le_right
  transpose _ := homOfLE le_top
  beta _ := Subsingleton.elim _ _
  transpose_unique _ _ _ := Subsingleton.elim _ _

/-- No object represents the bottom-output exponential, even with arbitrary product choices. -/
theorem no_bottom_exponential (E : Diamond) : ¬ Nonempty (ExponentialWitness a bot E) := by
  rintro ⟨W⟩
  have toBottom (X : Diamond) (h : X ⊓ a ≤ bot) : (W.product X).pt ⟶ bot :=
    homOfLE ((le_inf (leOfHom (W.product X).fst) (leOfHom (W.product X).snd)).trans h)
  have hb : b ≤ E := leOfHom (W.transpose (toBottom b (by decide)))
  have hc : c ≤ E := leOfHom (W.transpose (toBottom c (by decide)))
  have htop : top ≤ E := show b ⊔ c ≤ E from sup_le hb hc
  have ha : a ⟶ E := homOfLE (le_top.trans htop)
  have contradiction : a ≤ bot := leOfHom
    (BinaryFan.IsLimit.lift (W.productIsLimit E) ha (𝟙 a) ≫ W.evaluation)
  exact (by decide : ¬ a ≤ bot) contradiction

/-- A witness for one pair does not make the fixed input exponentiable at every output. -/
theorem not_all_outputs : ¬ ∀ B : Diamond, ∃ E, Nonempty (ExponentialWitness a B E) := by
  intro h
  obtain ⟨E, hE⟩ := h bot
  exact no_bottom_exponential E hE

end Diamond
end Tests.ForMathlib.Exponential.PairOnly
