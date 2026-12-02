/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Functor
public import ViCAR.Models.ZX.Structure
public import ViCAR.Models.ZX.Braiding

/-!
# Closed symmetric monoidal ZX consumers

The generated block swaps give the braiding in either scalar policy. Every
coherence equation is proved in exact semantics first, then transported to the
selected relation. The Mathlib structures below are explicit choices.
-/

@[expose] public section

namespace ViCAR.ZXModel

open CategoryTheory VyZX

/-- The actual synthesized block-swap diagrams, with their reversed-block inverses. -/
def braided (mode : Mode) : BraidedData (monoidal mode) where
  braiding n m := { hom := ZX.blockSwap n m, inv := ZX.blockSwap m n }

instance braidedLaws (mode : Mode) : BraidedLaws (braided mode) where
  braiding_iso n m :=
    { hom_inv_id := rel_of_exact mode (blockSwap_inverse n m)
      inv_hom_id := rel_of_exact mode (blockSwap_inverse m n) }
  naturality_right n {_ _} f := rel_of_exact mode (ZX.blockSwap_natural (ZX.wires n) f)
  naturality_left {_ _} f n := rel_of_exact mode (ZX.blockSwap_natural f (ZX.wires n))
  hexagon_forward n m k := rel_of_exact mode (hexagon_forward n m k)
  hexagon_reverse n m k := rel_of_exact mode (hexagon_reverse n m k)

instance symmetricLaws (mode : Mode) : SymmetricLaws (braided mode) where
  symmetry n m := rel_of_exact mode (blockSwap_inverse n m)

/-- Parallel composition as the source's raw tensor bifunctor. -/
def tensorBifunctor (mode : Mode) : RawBifunctor (data mode) (data mode) (data mode) where
  obj := (· + ·)
  map := ZX.stack
  map_rel := MonoidalLaws.tensor_congr (M := monoidal mode)
  map_id := MonoidalLaws.tensor_id (M := monoidal mode)
  map_comp f g f' g' := rel_of_exact mode (ZX.stack_compose f g f' g')

/-- Block swaps form a natural bi-isomorphism with the commuted tensor. -/
def braidingBiNatIso (mode : Mode) :
    RawBiNatIso (tensorBifunctor mode) (tensorBifunctor mode).commute where
  app := (braided mode).braiding
  app_laws := BraidedLaws.braiding_iso (B := braided mode)
  naturality f g := rel_of_exact mode (ZX.blockSwap_natural f g)

/-- Stack and wire transports descend to Mathlib's monoidal category. -/
@[instance_reducible] def monoidalCategory (mode : Mode) :
    MonoidalCategory (data mode).QuotientCat :=
  (monoidal mode).monoidalCategory

/-- Exact synthesized block swaps descend to Mathlib's braiding. -/
@[instance_reducible] def braidedCategory (mode : Mode) :
    @BraidedCategory (data mode).QuotientCat _ (monoidalCategory mode) :=
  (braided mode).braidedCategory

/-- Both the exact and the projective consumers satisfy symmetry with closed proofs. -/
@[instance_reducible] def symmetricCategory (mode : Mode) :
    @SymmetricCategory (data mode).QuotientCat _ (monoidalCategory mode) :=
  (braided mode).symmetricCategory

section QuotientOperations

variable (mode : Mode)

attribute [local instance] monoidalCategory symmetricCategory
open MonoidalCategory

/-- Parallel raw composition is exactly the native tensor on representatives. -/
@[simp] theorem quotient_stack {n m p q : Nat} (f : ZX n m) (g : ZX p q) :
    (data mode).quotientMap f ⊗ₘ (data mode).quotientMap g =
      (data mode).quotientMap (f.stack g) := rfl

/-- Native associators retain the explicit arithmetic boundary transport. -/
@[simp] theorem quotient_associator (n m k : Nat) :
    (α_ (⟨n⟩ : (data mode).QuotientCat) ⟨m⟩ ⟨k⟩).hom =
      (data mode).quotientMap (ZX.associator n m k) := rfl

/-- Native left unitors retain their zero-width boundary transport. -/
@[simp] theorem quotient_leftUnitor (n : Nat) :
    (λ_ (⟨n⟩ : (data mode).QuotientCat)).hom =
      (data mode).quotientMap (wireTransport (Nat.zero_add n)) := rfl

/-- Native right unitors retain their zero-width boundary transport. -/
@[simp] theorem quotient_rightUnitor (n : Nat) :
    (ρ_ (⟨n⟩ : (data mode).QuotientCat)).hom =
      (data mode).quotientMap (wireTransport (Nat.add_zero n)) := rfl

/-- Native braiding is the quotient of an actual generated ZX block-swap graph. -/
@[simp] theorem quotient_braiding (n m : Nat) :
    (β_ (⟨n⟩ : (data mode).QuotientCat) ⟨m⟩).hom =
      (data mode).quotientMap (ZX.blockSwap n m) := rfl

end QuotientOperations

end ViCAR.ZXModel
