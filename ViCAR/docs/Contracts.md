# ViCAR contracts

This component connects raw diagram operations and semantic relations to Mathlib.
The current foundation provides universal Lean theorems and explicit law-dependent
constructors. Concrete closed consumer instances have their own model declarations.

## Operations and laws

`CategoryData` records typed morphisms, a relation, identity and sequential composition.
Composition executes its left operand first. `CategoryLaws` states that the relation is
an equivalence, composition is compatible, and the identity/associativity laws hold
modulo that relation. Data alone does not create a Mathlib category.

`CategoryData.QuotientCat` tags the objects by the selected data. Its morphisms are
quotients by exactly the original relation. `quotientMap_eq_iff` preserves and reflects
that relation; `quotientMap_id` and `quotientMap_comp` connect the raw operations.
This is not a quotient by an unspecified generated closure.

`ofCategory` automatically reuses a Mathlib category with equality as its relation.
`ofCongruence` reuses a native congruence on an existing Mathlib category. Raw syntax
whose laws hold only semantically uses `CategoryData` directly instead.

`RawFunctor` includes relation compatibility and identity/composition preservation
modulo the target relation. `RawNatTrans` states its naturality square in that relation.
Their `toQuotient` maps produce ordinary Mathlib functors and natural transformations.
`RawNatTrans.toQuotient_eq_iff` reflects equality precisely as pointwise target relation.

`CategoryData.opposite` reverses raw composition. `oppositeQuotientEquivalence`
compares its quotient with the native opposite; `RawContraFunctor` uses this bridge.
`RawBifunctor` preserves both variables' relations and simultaneous composition.
Its quotient is an ordinary functor on a product category. `RawBiNatTrans` equality
after descent is exactly pointwise target equivalence, and `RawBiNatIso` descends
its explicit inverse components to a Mathlib natural isomorphism.

## Tensor and structural arrows

`IsoData`, `MonoidalData` and `BraidedData` contain operations without asserting
inverse or coherence laws. The corresponding law bundles supply those obligations.
Quotient monoidal, braided and symmetric structures are explicit values, so different
tensor operations on one object carrier do not compete as global instances.

The constructors are conditional reusable interfaces. A concrete model must actually
prove its law instances before a downstream goal can use Mathlib categorical reasoning.
No unproved law, UIP postulate, native decision oracle or new axiom is added.

## Scope and source interpretation

General tactics, foliation, coherence consumer automation, matrix/ZX models and editor
visualization belong to later packages. The future ZX source adapter must distinguish
exact amplitudes from equivalence up to a nonzero scalar. The Cat source relation is
existence of a natural isomorphism, rather than equality of functors.

Source correspondence is an explicit implementation review, not a machine-checked
translation theorem between Rocq and Lean. [Source map](SourceMap.md) owns that ledger;
[Validation](Validation.md) and [regression coverage](../../Tests/ViCAR/docs/Coverage.md)
identify executable evidence.
