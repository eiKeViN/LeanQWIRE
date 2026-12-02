/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX
public import Tests.VyZX.Semantics

/-!
# Native categorical reasoning on actual ZX diagrams

The clients below recover raw exact/projective conclusions from ordinary Mathlib
category laws. Nullary scalar and zero-graph clients distinguish the two quotients.
-/

@[expose] public section

namespace Tests.ViCAR.ZX

open _root_.ViCAR _root_.ViCAR.ZXModel CategoryTheory VyZX
open MonoidalCategory

section Native

variable (mode : Mode)
attribute [local instance] monoidalCategory symmetricCategory

/-- Tensor interchange applies to arbitrary rectangular diagrams in either policy. -/
theorem interchange {n m k p q r : Nat}
    (f : ZX n m) (g : ZX m k) (h : ZX p q) (i : ZX q r) :
    (data mode).Rel ((f.stack h).compose (g.stack i))
      ((f.compose g).stack (h.compose i)) := by
  apply ((data mode).quotientMap_eq_iff _ _).mp
  change ((data mode).quotientMap f ⊗ₘ (data mode).quotientMap h) ≫
      ((data mode).quotientMap g ⊗ₘ (data mode).quotientMap i) =
    ((data mode).quotientMap f ≫ (data mode).quotientMap g) ⊗ₘ
      ((data mode).quotientMap h ≫ (data mode).quotientMap i)
  exact tensorHom_comp_tensorHom _ _ _ _

/-- Native braiding naturality returns the original selected ZX relation. -/
theorem arbitrary_braiding {n m p q : Nat} (f : ZX n m) (g : ZX p q) :
    (data mode).Rel ((f.stack g).compose (ZX.blockSwap m q))
      ((ZX.blockSwap n p).compose (g.stack f)) := by
  apply ((data mode).quotientMap_eq_iff _ _).mp
  change ((data mode).quotientMap f ⊗ₘ (data mode).quotientMap g) ≫
      (β_ (⟨m⟩ : (data mode).QuotientCat) ⟨q⟩).hom =
    (β_ (⟨n⟩ : (data mode).QuotientCat) ⟨p⟩).hom ≫
      ((data mode).quotientMap g ⊗ₘ (data mode).quotientMap f)
  exact BraidedCategory.braiding_naturality _ _

/-- Symmetry includes empty blocks and needs no positivity premise. -/
theorem empty_block_symmetry (n : Nat) :
    (data mode).Rel ((ZX.blockSwap 0 n).compose (ZX.blockSwap n 0)) (ZX.wires (0+n)) := by
  apply ((data mode).quotientMap_eq_iff _ _).mp
  change (β_ (⟨0⟩ : (data mode).QuotientCat) ⟨n⟩).hom ≫ (β_ _ _).hom = 𝟙 _
  exact SymmetricCategory.symmetry _ _

/-- Native associator naturality retains arithmetic transports on unequal widths. -/
theorem reparenthesize {n m p q r s : Nat} (f : ZX n m) (g : ZX p q) (h : ZX r s) :
    (data mode).Rel
      (((f.stack g).stack h).compose (ZX.associator m q s))
      ((ZX.associator n p r).compose (f.stack (g.stack h))) := by
  apply ((data mode).quotientMap_eq_iff _ _).mp
  change (((data mode).quotientMap f ⊗ₘ (data mode).quotientMap g) ⊗ₘ
      (data mode).quotientMap h) ≫ (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫ ((data mode).quotientMap f ⊗ₘ
      ((data mode).quotientMap g ⊗ₘ (data mode).quotientMap h))
  exact associator_naturality _ _ _

end Native

/-- Source bi-isomorphism descent exposes the generated swap representative. -/
example (mode : Mode) (n m : Nat) :
    (braidingBiNatIso mode).toQuotient.hom.app (⟨n⟩, ⟨m⟩) =
      (data mode).quotientMap (ZX.blockSwap n m) := rfl

/-- The projective quotient accepts the nonunit-modulus factor two. -/
theorem projective_retains_nonzero_scalar_policy :
    (data .projective).quotientMap (ZX.zSpider 0 0 0) =
      (data .projective).quotientMap ZX.empty :=
  (projective_quotient_eq_iff _ _).2 VyZXTests.scalar_two_is_proportional

/-- Exact quotient equality cannot silently discard that same amplitude factor. -/
theorem exact_does_not_discard_factor_two :
    (data .exact).quotientMap (ZX.zSpider 0 0 0) ≠ (data .exact).quotientMap ZX.empty := by
  intro h
  exact VyZXTests.scalar_two_is_not_exact ((exact_quotient_eq_iff _ _).mp h)

/-- A zero graph is its own projective class, but not the identity scalar's class. -/
theorem projective_zero_is_not_identity :
    (data .projective).quotientMap (ZX.zSpider 0 0 Real.pi) ≠
      (data .projective).quotientMap ZX.empty := by
  intro h
  exact VyZXTests.zero_graph_not_proportional_to_empty
    ((projective_quotient_eq_iff _ _).mp h)

/-- Casts along actual arithmetic equalities preserve the original relation. -/
theorem transported_exact_iff {n m p q r s : Nat}
    (f g : ZX ((n+m)+p) ((q+r)+s)) :
    (data .exact).Rel (f.cast (Nat.add_assoc n m p) (Nat.add_assoc q r s))
      (g.cast (Nat.add_assoc n m p) (Nat.add_assoc q r s)) ↔ ZX.Exact f g :=
  cast_rel_iff .exact f g _ _

/-- Both mode-specific structures coexist; no global tensor choice is required. -/
example : True := by
  have _ := monoidalCategory .exact
  have _ := symmetricCategory .exact
  have _ := monoidalCategory .projective
  have _ := symmetricCategory .projective
  trivial

end Tests.ViCAR.ZX
