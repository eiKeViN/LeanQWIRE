/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR
public import Tests.VyZX.Semantics

/-!
# Independent consumers of categorical rewriting

Selected intervals distinguish identical repeated occurrences, and local operations
preserve the opposite equation side. Raw setoid maps and ZX diagrams retain their
chosen semantic relation. Failure clients check unavailable laws, invalid intervals,
unmatched rules, and the exact/projective scalar distinction.
-/

@[expose] public section

namespace Tests.ViCAR.Automation

open _root_.ViCAR CategoryTheory

section Native

variable {C : Type*} [Category C] {X : C} (f g k t q : X ⟶ X)

/-- The second of two identical pairs is selected by its flattened interval. -/
example (h : f ≫ g = k) :
    ((f ≫ g) ≫ (f ≫ g)) ≫ t = (f ≫ g) ≫ (k ≫ t) := by
  vicar_assoc_rw [h] at_lhs 3 4
  simp only [Category.assoc]

/-- Selection can cross the original parentheses. -/
example (h : g ≫ k = q) :
    f ≫ ((g ≫ k) ≫ t) = f ≫ q ≫ t := by
  vicar_assoc_rw [h] at_lhs 2 3

/-- The default search finds a matching interval across the original parentheses. -/
example (h : f ≫ g = k) : f ≫ (g ≫ t) = k ≫ t := by
  vicar_assoc_rw [h]

/-- A sequence searches anew after each preceding rewrite. -/
example (h₁ : f ≫ g = k) (h₂ : k ≫ t = q) :
    (f ≫ g) ≫ t = q := by
  vicar_assoc_rw [h₁, h₂]

/-- A rule sequence stops once its selected equation has closed. -/
example (h₁ : f = k) (_h₂ : g = t) : f = k := by
  vicar_assoc_rw [h₁, _h₂]

/-- Later rules cannot rewrite an earlier rule's newly exposed premise. -/
example (P : Prop) (hp : P) (h₁ : P → f = k) (_h₂ : g = t) : f = k := by
  vicar_assoc_rw [h₁, _h₂]
  guard_target = P
  exact hp

/-- Reassociation remains available inside a larger typed morphism expression. -/
example (F : (X ⟶ X) → (X ⟶ X)) (h : f ≫ g = k) :
    F (f ≫ (g ≫ t)) = F (k ≫ t) := by
  vicar_assoc_rw [h]

/-- Reverse rewriting is kept distinct from the selected equation side. -/
example (h : k = f ≫ g) :
    ((f ≫ g) ≫ (f ≫ g)) ≫ t = (f ≫ g) ≫ (k ≫ t) := by
  vicar_assoc_rw [← h] at_lhs 3 4
  simp only [Category.assoc]

/-- The same interval selection is available on the equation's right side. -/
example (h : f ≫ g = k) :
    (f ≫ g) ≫ (k ≫ t) = ((f ≫ g) ≫ (f ≫ g)) ≫ t := by
  vicar_assoc_rw [h] at_rhs 3 4
  simp only [Category.assoc]

/-- A local equation can be rewritten without changing the target. -/
example (h : f ≫ g = k) (H : ((f ≫ g) ≫ t) = q) : k ≫ t = q := by
  vicar_assoc_rw [h] at H lhs 1 2
  exact H

/-- A local sequence preserves rules declared after its original hypothesis. -/
example (r : X ⟶ X) (H : (f ≫ g) ≫ t = q)
    (h₁ : f ≫ g = k) (h₂ : k ≫ t = r) : r = q := by
  vicar_assoc_rw [h₁, h₂] at H
  exact H

/-- A selected right side of a local equation leaves its left side unchanged. -/
example (h : f ≫ g = k) (H : q = ((f ≫ g) ≫ t)) : q = k ≫ t := by
  vicar_assoc_rw [h] at H rhs 1 2
  exact H

/-- Invalid intervals and unmatched rules leave no fabricated equality. -/
example (h : f ≫ g = k) : ((f ≫ g) ≫ t) = k ≫ t := by
  fail_if_success vicar_assoc_rw [h] at_lhs 0 1
  fail_if_success vicar_assoc_rw [h] at_lhs 3 2
  fail_if_success vicar_assoc_rw [h] at_lhs 2 4
  fail_if_success vicar_assoc_rw [h] at_lhs 2 3
  vicar_assoc_rw [h] at_lhs 1 2

/-- Supplied native equations participate in categorical simplification. -/
example (h : f = k) : (𝟙 X ≫ f) ≫ t = k ≫ t := by
  vicar_simp [h]

/-- Local rewriting may use a rule declared after the selected hypothesis. -/
example (H : (f ≫ g) ≫ t = q) (h : f ≫ g = k) : k ≫ t = q := by
  vicar_assoc_rw [h] at H lhs 1 2
  exact H

/-- Native invertibility is used only when evidence is present. -/
example {Y : C} (e : X ≅ Y) : (e.hom ≫ e.inv) ≫ f = f := by
  vicar_simp

/-- An arbitrary arrow pair is not assigned inverse laws. -/
example (h : f ≫ g = 𝟙 X) : f ≫ g = 𝟙 X := by
  fail_if_success solve | vicar_simp
  exact h

/-- Rules with unsupplied premises preserve genuine proof obligations. -/
example (P : Prop) (hp : P) (h : P → f ≫ g = k) :
    (f ≫ g) ≫ t = k ≫ t := by
  vicar_assoc_rw [h] at_lhs 1 2
  guard_target = P
  exact hp

/-- Quantified rule parameters and their conditional premise remain usable. -/
example (P : (X ⟶ X) → Prop) (hp : P f)
    (h : ∀ a, P a → a ≫ g = k) : (f ≫ g) ≫ t = k ≫ t := by
  vicar_assoc_rw [h] at_lhs 1 2
  guard_target = P f
  exact hp

/-- Endpoint mismatch prevents a compositional rule from rewriting another hom type. -/
example {Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) (w : X ⟶ Z)
    (_h : u ≫ v = w) (r : Y ⟶ Y) : 𝟙 Y ≫ r = r := by
  fail_if_success vicar_assoc_rw [_h] at_lhs 1 2
  vicar_simp

end Native

section Raw

variable {O : Type*} (D : CategoryData O) [CategoryLaws D]
  {A B C E : O} (f : D.Hom A B) (g : D.Hom B C) (t : D.Hom C E)

/-- The generic relation is returned from quotient-category reasoning. -/
example : D.Rel (D.comp (D.comp (D.id A) f) (D.comp g t))
    (D.comp (D.comp f g) t) := by
  vicar_simp

/-- Closing one goal does not let simplification consume the next pending goal. -/
example : D.Rel f f ∧ D.Rel (D.comp (D.id A) f) f := by
  constructor
  vicar_simp
  guard_target = D.Rel (D.comp (D.id A) f) f
  vicar_simp

/-- Simplifying a selected hypothesis leaves the raw target untouched. -/
example (k : D.Hom A B) (h : D.Rel (D.comp (D.id A) f) k) : D.Rel f k := by
  vicar_simp at h
  guard_target = D.Rel f k
  vicar_to_cat
  exact h

/-- Supplied raw equations are interpreted before the simplifier uses them. -/
example (k : D.Hom A B) (h : D.Rel f k) :
    D.Rel (D.comp (D.id A) f) k := by
  vicar_simp [h]

/-- Multiple locations retain both the semantic hypothesis and target relation. -/
example (k : D.Hom A B) (h : D.Rel (D.comp (D.id A) f) k) :
    D.Rel (D.comp f (D.id B)) k := by
  vicar_simp at h ⊢
  exact h

/-- Wildcard locations leave unrelated hypotheses available while simplifying relations. -/
example (k : D.Hom A B) (P : Prop) (hp : P)
    (h : D.Rel (D.comp (D.id A) f) k) : D.Rel (D.comp f (D.id B)) k ∧ P := by
  constructor
  · vicar_simp at *
    exact h
  · exact hp

/-- A later raw rule can simplify an earlier semantic hypothesis. -/
example (k q : D.Hom A B) (H : D.Rel (D.comp (D.id A) f) q)
    (h : D.Rel f k) : D.Rel k q := by
  vicar_simp [h] at H
  vicar_to_cat
  exact H

/-- A local rule uses its own category even when the target belongs to another one. -/
example {P : Type*} (Eraw : CategoryData P) [CategoryLaws Eraw]
    {U V : P} (a b c : Eraw.Hom U V) (d : D.Hom A B)
    (H : Eraw.Rel (Eraw.comp (Eraw.id U) a) c) (r : Eraw.Rel a b)
    (finish : Eraw.Rel b c → D.Rel f d) : D.Rel f d := by
  vicar_simp [r] at H
  guard_target = D.Rel f d
  apply finish
  exact (Eraw.quotientMap_eq_iff _ _).mp H

/-- A semantic hypothesis can be converted while retaining the original conclusion. -/
example (k : D.Hom A C) (h : D.Rel (D.comp f g) k) :
    D.Rel (D.comp (D.comp f g) t) (D.comp k t) := by
  vicar_to_cat at h ⊢
  vicar_assoc_rw [h] at_lhs 1 2

/-- The public rewrite entry also lifts raw rules and goals together. -/
example (k : D.Hom A C) (h : D.Rel (D.comp f g) k) :
    D.Rel (D.comp (D.comp f g) t) (D.comp k t) := by
  vicar_assoc_rw [h] at_lhs 1 2

/-- A raw rule sequence searches fresh intervals after each semantic replacement. -/
example (k : D.Hom A C) (q : D.Hom A E)
    (h₁ : D.Rel (D.comp f g) k) (h₂ : D.Rel (D.comp k t) q) :
    D.Rel (D.comp (D.comp f g) t) q := by
  vicar_assoc_rw [h₁, h₂]

/-- Lifting and rewriting a local sequence keep later raw rules available. -/
example (k : D.Hom A C) (q r : D.Hom A E)
    (H : D.Rel (D.comp (D.comp f g) t) q)
    (h₁ : D.Rel (D.comp f g) k) (h₂ : D.Rel (D.comp k t) r) : D.Rel r q := by
  vicar_assoc_rw [h₁, h₂] at H
  vicar_to_cat
  exact H

/-- Conditional raw rules retain the premise after their quotient interpretation. -/
example (P : Prop) (hp : P) (k : D.Hom A C)
    (h : P → D.Rel (D.comp f g) k) :
    D.Rel (D.comp (D.comp f g) t) (D.comp k t) := by
  vicar_assoc_rw [h] at_lhs 1 2
  guard_target = P
  exact hp

/-- A candidate inverse pair cannot be cancelled without its inverse laws. -/
example (I : IsoData D A B)
    (h : D.Rel (D.comp I.hom I.inv) (D.id A)) :
    D.Rel (D.comp I.hom I.inv) (D.id A) := by
  fail_if_success solve | vicar_simp
  exact h

/-- Recorded raw inverse laws authorize cancellation with a trailing arrow. -/
example (I : IsoData D A B) [IsoLaws I] (r : D.Hom A E) :
    D.Rel (D.comp I.hom (D.comp I.inv r)) r := by
  vicar_simp

/-- A locally proved proposition is sufficient evidence for cancellation. -/
example (I : IsoData D A B) (hI : IsoLaws I) :
    D.Rel (D.comp I.inv I.hom) (D.id B) := by
  have : IsoLaws I := hI
  vicar_simp

/-- Tensor-interior cleanup retains the selected raw tensor without installing a native instance. -/
example (M : MonoidalData D) [MonoidalLaws M] :
    D.Rel (M.tensorHom (D.comp (D.id A) f) (D.comp g (D.id C)))
      (M.tensorHom f g) := by
  vicar_simp

/-- A raw rule is reusable inside the selected tensor, including its compositional tail. -/
example (M : MonoidalData D) [MonoidalLaws M]
    (k : D.Hom A C) (h : D.Rel (D.comp f g) k) :
    D.Rel (M.tensorHom (D.comp f (D.comp g t)) f)
      (M.tensorHom (D.comp k t) f) := by
  vicar_assoc_rw [h]

/-- The selected tensor's recorded structural laws authorize its own cancellation. -/
example (M : MonoidalData D) [MonoidalLaws M] :
    D.Rel (D.comp (M.associator A B C).hom (M.associator A B C).inv)
      (D.id (M.tensorObj (M.tensorObj A B) C)) := by
  vicar_simp

end Raw

section LateLaws

/-- A relation can precede the evidence used to form its quotient equality. -/
example {O : Type*} (D : CategoryData O) {A B : O} (f g : D.Hom A B)
    (h : D.Rel (D.comp (D.id A) f) g) (laws : CategoryLaws D) : D.Rel f g := by
  have : CategoryLaws D := laws
  vicar_simp at h
  vicar_to_cat
  exact h

end LateLaws

section Unlawful

variable {O : Type*} (D : CategoryData O) {A : O} (f : D.Hom A A)

/-- Raw operations do not supply categorical laws to the bridge. -/
example (h : D.Rel (D.comp (D.id A) f) f) :
    D.Rel (D.comp (D.id A) f) f := by
  fail_if_success vicar_to_cat
  fail_if_success vicar_simp
  exact h

end Unlawful

section Setoid

open _root_.ViCAR.Setoids

/-- The relation deliberately identifies unequal representatives. -/
abbrev parity : Obj where
  Carrier := Nat
  setoid := ⟨fun n m => n % 2 = m % 2, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

def zeroMap : Map parity parity := ⟨fun _ => 0, fun _ => rfl⟩
def twoMap : Map parity parity := ⟨fun _ => 2, fun _ => rfl⟩

/-- The consumer equation cannot be replaced by equality of raw maps. -/
example : zeroMap ≠ twoMap := by
  intro h
  have bad := congrArg (fun z : Map parity parity => z 0) h
  exact (by decide : (0 : Nat) ≠ 2) bad

/-- Native rewriting composes an actual relation-respecting representative rule. -/
example (t : Map parity parity) :
    Map.Rel (Map.comp zeroMap t) (Map.comp twoMap t) := by
  have h : Map.Rel zeroMap twoMap := by
    intro n
    change (0 : Nat) % 2 = 2 % 2
    rfl
  vicar_to_cat using data at h ⊢
  vicar_assoc_rw [h] at_lhs 1 1

/-- The generic left-unit equation is reusable in this C2 representative model. -/
example (t : Map parity parity) :
    Map.Rel (Map.comp (Map.comp (Map.id parity) zeroMap) t) (Map.comp zeroMap t) := by
  have h := CategoryLaws.id_comp (D := data) zeroMap
  vicar_assoc_rw [h] using data at_lhs 1 2

end Setoid

section ZX

open _root_.ViCAR.ZXModel VyZX

/-- Arbitrary widths retain exact amplitudes while removing wire identities. -/
example {n m k : Nat} (f : ZX n m) (g : ZX m k) :
    ZX.Exact (((ZX.wires n).compose f).compose g) (f.compose g) := by
  vicar_simp using data .exact

/-- The very same generic equation rewrites an actual C3 exact consumer. -/
example {n m k : Nat} (f : ZX n m) (g : ZX m k) :
    ZX.Exact (((ZX.wires n).compose f).compose g) (f.compose g) := by
  have h := CategoryLaws.id_comp (D := data .exact) f
  vicar_assoc_rw [h] using data .exact at_lhs 1 2

/-- The same generic unit rule works for the projective relation. -/
example {n m : Nat} (f : ZX n m) :
    ZX.Proportional ((ZX.wires n).compose f) f := by
  vicar_simp using data .projective

/-- Concrete stack syntax keeps arbitrary-width exact identity cleanup inside its factors. -/
example {n m p q : Nat} (f : ZX n m) (g : ZX p q) :
    ZX.Exact (((ZX.wires n).compose f).stack g) (f.stack g) := by
  vicar_simp using data .exact

/-- The selected projective stack also normalizes each component's identities. -/
example {n m p q : Nat} (f : ZX n m) (g : ZX p q) :
    ZX.Proportional (f.stack (g.compose (ZX.wires q))) (f.stack g) := by
  vicar_simp using data .projective

/-- Exact raw rules rewrite compositional prefixes within actual parallel syntax. -/
example {n m k l p q : Nat} (f : ZX n m) (g : ZX m k) (t : ZX k l)
    (a : ZX p q) (r : ZX n k) (h : ZX.Exact (f.compose g) r) :
    ZX.Exact ((f.compose (g.compose t)).stack a) ((r.compose t).stack a) := by
  vicar_assoc_rw [h] using data .exact

/-- A zero-wire projective scalar rule remains usable beside an arbitrary register. -/
example {n m : Nat} (f : ZX n m) :
    ZX.Proportional ((ZX.zSpider 0 0 0).stack f) (ZX.empty.stack f) := by
  have h := VyZXTests.scalar_two_is_proportional
  vicar_assoc_rw [h] using data .projective

/-- Nonunit scalars may be rewritten only in the chosen projective relation. -/
example (t : ZX 0 0) :
    ZX.Proportional ((ZX.zSpider 0 0 0).compose t) (ZX.empty.compose t) := by
  have h := VyZXTests.scalar_two_is_proportional
  vicar_to_cat using data .projective at h ⊢
  vicar_assoc_rw [h] at_lhs 1 1

/-- A projective hypothesis cannot authorize an exact rewrite. -/
example : ¬ ZX.Exact (ZX.zSpider 0 0 0) ZX.empty := by
  have h := VyZXTests.scalar_two_is_proportional
  fail_if_success vicar_to_cat using data .exact at h
  exact VyZXTests.scalar_two_is_not_exact

/-- The projective quotient also preserves the zero orbit. -/
example : ¬ ZX.Proportional (ZX.zSpider 0 0 Real.pi) ZX.empty := by
  exact VyZXTests.zero_graph_not_proportional_to_empty

/-- The simplifier cannot close either of the deliberately false scalar equations. -/
example : True := by
  fail_if_success
    have : ZX.Exact (ZX.zSpider 0 0 0) ZX.empty := by
      vicar_simp using data .exact
  fail_if_success
    have : ZX.Proportional (ZX.zSpider 0 0 Real.pi) ZX.empty := by
      vicar_simp using data .projective
  trivial

end ZX

end Tests.ViCAR.Automation
