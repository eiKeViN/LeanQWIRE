/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Setoid.Basic

/-!
# Disjoint sums of setoids and their quotients

Both the binary sum and dependent sum preserve the summand tag. Quotienting
commutes with these disjoint sums, without choosing representatives.
-/

@[expose] public section

namespace Setoid

variable {α β : Type*}

/-- Equivalence within a summand, with no cross-summand identifications. -/
protected def sum (r : Setoid α) (s : Setoid β) : Setoid (α ⊕ β) where
  r x y := match x, y with
    | .inl a, .inl b => r a b
    | .inr a, .inr b => s a b
    | _, _ => False
  iseqv := ⟨by intro x; cases x <;> first | apply r.refl | apply s.refl,
    by intro x y h; cases x <;> cases y <;>
         first | exact r.symm h | exact s.symm h | exact False.elim h,
    by intro x y z h k; cases x <;> cases y <;> cases z <;>
         first | exact r.trans h k | exact s.trans h k | exact False.elim h | exact False.elim k⟩

/-- The quotient of a sum is the sum of the quotients. -/
def sumQuotientEquiv (r : Setoid α) (s : Setoid β) :
    Quotient (r.sum s) ≃ Quotient r ⊕ Quotient s where
  toFun := Quotient.lift (Sum.map (Quotient.mk r) (Quotient.mk s)) (by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (Quotient.sound h)
    · exact False.elim h
    · exact False.elim h
    · exact congrArg Sum.inr (Quotient.sound h))
  invFun := Sum.elim
    (Quotient.map Sum.inl (fun _ _ h => h))
    (Quotient.map Sum.inr (fun _ _ h => h))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => cases x <;> rfl
  right_inv q := by
    cases q with
    | inl q => induction q using Quotient.inductionOn; rfl
    | inr q => induction q using Quotient.inductionOn; rfl

@[simp] theorem sumQuotientEquiv_inl (r : Setoid α) (s : Setoid β) (a : α) :
    sumQuotientEquiv r s (Quotient.mk _ (Sum.inl a)) = Sum.inl (Quotient.mk r a) := rfl

@[simp] theorem sumQuotientEquiv_inr (r : Setoid α) (s : Setoid β) (b : β) :
    sumQuotientEquiv r s (Quotient.mk _ (Sum.inr b)) = Sum.inr (Quotient.mk s b) := rfl

variable {ι : Type*} {A : ι → Type*}

/-- Generating relation for the disjoint sum of a dependent family of setoids. -/
inductive SigmaStep (r : ∀ i, Setoid (A i)) : (Σ i, A i) → (Σ i, A i) → Prop
  | same (i : ι) (a b : A i) (h : r i a b) : SigmaStep r ⟨i, a⟩ ⟨i, b⟩

/-- Same-summand generators already form an equivalence relation, since each fiber does. -/
theorem SigmaStep.equivalence (r : ∀ i, Setoid (A i)) : Equivalence (SigmaStep r) where
  refl := by
    rintro ⟨i, a⟩
    exact .same i a a ((r i).refl a)
  symm := by
    rintro _ _ h
    cases h with
    | same i a b h => exact .same i b a ((r i).symm h)
  trans := by
    rintro _ _ _ h k
    cases h with
    | same i a b h =>
      cases k with
      | same _ _ c k => exact .same i a c ((r i).trans h k)

/-- The disjoint sum of setoids, presented by same-summand generators. -/
protected def sigma (r : ∀ i, Setoid (A i)) : Setoid (Σ i, A i) :=
  Relation.EqvGen.setoid (SigmaStep r)

/-- The generator presentation adds no pairs beyond same-fiber equivalence. -/
theorem sigma_rel_iff_step (r : ∀ i, Setoid (A i)) (x y : Σ i, A i) :
    Setoid.sigma r x y ↔ SigmaStep r x y :=
  (SigmaStep.equivalence r).eqvGen_iff

/-- Within a fixed summand, the disjoint-sum relation is exactly the fiber relation. -/
@[simp] theorem sigma_mk_rel_iff (r : ∀ i, Setoid (A i)) (i : ι) (a b : A i) :
    Setoid.sigma r ⟨i, a⟩ ⟨i, b⟩ ↔ r i a b := by
  rw [sigma_rel_iff_step]
  exact ⟨fun h => by cases h; assumption, fun h => .same i a b h⟩

/-- Equivalent tagged representatives always have the same tag. -/
theorem sigma_rel_index {r : ∀ i, Setoid (A i)} {x y : Σ i, A i}
    (h : Setoid.sigma r x y) : x.1 = y.1 := by
  cases (sigma_rel_iff_step r x y).1 h
  rfl

/-- Dependent disjoint sums also commute with quotienting, including empty and infinite indices. -/
def sigmaQuotientEquiv (r : ∀ i, Setoid (A i)) :
    Quotient (Setoid.sigma r) ≃ Σ i, Quotient (r i) where
  toFun := Quotient.lift (fun x => ⟨x.1, Quotient.mk (r x.1) x.2⟩) (by
    intro a b h
    cases (sigma_rel_iff_step r a b).1 h with
    | same i a b hab => exact congrArg (Sigma.mk i) (Quotient.sound hab))
  invFun x := Quotient.map (Sigma.mk x.1)
    (fun a b h => (sigma_mk_rel_iff r x.1 a b).2 h) x.2
  left_inv q := by
    induction q using Quotient.inductionOn
    rfl
  right_inv x := by
    rcases x with ⟨i, q⟩
    induction q using Quotient.inductionOn
    rfl

@[simp] theorem sigmaQuotientEquiv_mk (r : ∀ i, Setoid (A i)) (i : ι) (a : A i) :
    sigmaQuotientEquiv r (Quotient.mk _ ⟨i, a⟩) = ⟨i, Quotient.mk (r i) a⟩ := rfl

end Setoid
