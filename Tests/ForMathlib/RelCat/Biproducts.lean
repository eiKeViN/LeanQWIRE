/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Biproducts

/-!
# Relational block maps through native biproducts

These consumers use arbitrary, possibly nondeterministic relations. The binary
block interface supplies routing and parallel updates; its scalar operations are
relational composition and disjunction. An infinite family also exercises native
indexed biproduct routing without assuming preadditivity.
-/

@[expose] public section

universe u

namespace Tests.ForMathlib.RelCat.Biproducts

open CategoryTheory CategoryTheory.Limits CategoryTheory.RelCat
open scoped SetRel

noncomputable section

example : HasZeroMorphisms RelCat.{u} := inferInstance
example : HasBinaryBiproducts RelCat.{u} := inferInstance
example : HasFiniteBiproducts RelCat.{u} := inferInstance

/-- A two-by-two block relation, assembled entirely through the native API. -/
def block {A B C D : RelCat.{u}} (ac : A ⟶ C) (ad : A ⟶ D)
    (bc : B ⟶ C) (bd : B ⟶ D) : A ⊞ B ⟶ C ⊞ D :=
  biprod.desc (biprod.lift ac ad) (biprod.lift bc bd)

/-- Extracting the upper-left block recovers the supplied relation. -/
theorem block_inl_fst {A B C D : RelCat.{u}} (ac : A ⟶ C) (ad : A ⟶ D)
    (bc : B ⟶ C) (bd : B ⟶ D) :
    biprod.inl ≫ block ac ad bc bd ≫ biprod.fst = ac := by
  simp [block]

/-- A parallel update after a block relation acts on the two output rows. -/
theorem block_comp_parallel {A B C D E F : RelCat.{u}}
    (ac : A ⟶ C) (ad : A ⟶ D) (bc : B ⟶ C) (bd : B ⟶ D)
    (ce : C ⟶ E) (df : D ⟶ F) :
    block ac ad bc bd ≫ biprod.map ce df =
      block (ac ≫ ce) (ad ≫ df) (bc ≫ ce) (bd ≫ df) := by
  apply biprod.hom_ext'
  all_goals
    apply biprod.hom_ext <;> simp [block, Category.assoc]

/-- Native splitting followed by merging is the disjunction of the two paths. -/
theorem lift_desc_rel {X A B Y : RelCat.{u}} (f : X ⟶ A) (g : X ⟶ B)
    (h : A ⟶ Y) (k : B ⟶ Y) (x : X) (y : Y) :
    x ~[(biprod.lift f g ≫ biprod.desc h k).rel] y ↔
      x ~[(f ≫ h).rel] y ∨ x ~[(g ≫ k).rel] y := by
  rw [← sumPair_sumBiprodIso_hom f g, Category.assoc, sumBiprodIso_hom_desc]
  change (∃ p : A ⊕ B,
    (match p with | .inl a => x ~[f.rel] a | .inr b => x ~[g.rel] b) ∧
      (match p with | .inl a => a ~[h.rel] y | .inr b => b ~[k.rel] y)) ↔
    (∃ a, x ~[f.rel] a ∧ a ~[h.rel] y) ∨ (∃ b, x ~[g.rel] b ∧ b ~[k.rel] y)
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl a => exact .inl ⟨a, hp⟩
    | inr b => exact .inr ⟨b, hp⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨.inl a, ha⟩
    · exact ⟨.inr b, hb⟩

/-- Relational block multiplication uses an existential choice of intermediate channel. -/
theorem block_comp_entry {A B C D E F : RelCat.{u}}
    (ac : A ⟶ C) (ad : A ⟶ D) (bc : B ⟶ C) (bd : B ⟶ D)
    (ce : C ⟶ E) (cf : C ⟶ F) (de : D ⟶ E) (df : D ⟶ F)
    (a : A) (e : E) :
    a ~[(biprod.inl ≫ block ac ad bc bd ≫ block ce cf de df ≫ biprod.fst).rel] e ↔
      a ~[(ac ≫ ce).rel] e ∨ a ~[(ad ≫ de).rel] e := by
  have hentry : biprod.inl ≫ block ac ad bc bd ≫ block ce cf de df ≫ biprod.fst =
      biprod.lift ac ad ≫ biprod.desc ce de := by
    simp only [block, biprod.inl_desc_assoc]
    congr 1
    apply biprod.hom_ext' <;> simp
  rw [hentry]
  exact lift_desc_rel ac ad ce de a e

/-- Native infinite biproducts support channel-wise maps and extraction. -/
theorem indexed_parallel_extract {I : Type u} (F G : I → RelCat.{u})
    (f : ∀ i, F i ⟶ G i) (i : I) :
    biproduct.ι F i ≫ biproduct.map f ≫ biproduct.π G i = f i := by
  simp

/-- Off-diagonal channels remain zero after a parallel map. -/
theorem indexed_parallel_off_diagonal {I : Type u} (F G : I → RelCat.{u})
    (f : ∀ i, F i ⟶ G i) {i j : I} (h : i ≠ j) :
    biproduct.ι F i ≫ biproduct.map f ≫ biproduct.π G j = 0 := by
  rw [biproduct.map_π, ← Category.assoc, biproduct.ι_π_ne F h, zero_comp]

/-- Finite routing works when the index universe is smaller than the carrier universe. -/
example (F G : Fin 3 → RelCat.{u}) (X : RelCat.{u})
    (f : ∀ i, F i ⟶ G i) (g : ∀ i, G i ⟶ X) :
    biproduct.map f ≫ biproduct.desc g = biproduct.desc (fun i => f i ≫ g i) :=
  biproduct.map_desc f g

/-- A concrete infinite family, including nonempty arbitrarily large finite carriers. -/
def finiteRanks (n : Nat) : RelCat := Fin (n + 1)

example : HasBiproduct finiteRanks := inferInstance

end

end Tests.ForMathlib.RelCat.Biproducts
