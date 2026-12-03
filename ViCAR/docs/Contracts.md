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
`equalityFunctor` interprets `ofCategory` in the original category;
`congruenceFunctor` interprets `ofCongruence` in Mathlib's quotient. Both are fully
faithful equivalences, and their map-on-representative equations are explicit.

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

`RawNatIso` similarly retains both raw component arrows and their inverse laws.
Its forward transformation needs no category laws; inverse naturality needs only
target laws. Native whole-functor descent requires lawful source and target.

`RawFunctor.quotientUniversalEquiv` packages lift and restriction into an ordinary
target category, with both round trips and uniqueness; natural transformations and
natural isomorphisms have corresponding equivalences. `RawFunctor.toPaths` instead
interprets the underlying raw quiver in a lawful target without source laws. This
free-path interpretation and the exact semantic quotient have separate roles.

The generic raw functor category requires only target laws. Its quotient is equivalent
to the native functor category when both endpoints have laws; the comparison is fully
faithful and essentially surjective. Lifting native arrows/functors explicitly chooses
representatives, so the resulting equivalence is noncomputable. Generic indexed raw
product assembly requires no laws; a component projection needs laws only at its target.

## Tensor and structural arrows

`IsoData`, `MonoidalData` and `BraidedData` contain operations without asserting
inverse or coherence laws. The corresponding law bundles supply those obligations.
Quotient monoidal, braided and symmetric structures are explicit values, so different
tensor operations on one object carrier do not compete as global instances.

The constructors are conditional reusable interfaces. A concrete model must actually
prove its law instances before a downstream goal can use Mathlib categorical reasoning.
No unproved law, UIP postulate, native decision oracle or new axiom is added.

`MonoidalData.structuralMap_rel` compares parallel expressions in Mathlib's free
monoidal syntax and reflects their native coherence to the selected raw relation.
Formal tensor words retain the parenthesization needed by coherence. This supplies
structural proof support; arbitrary morphisms and braidings are outside that syntax.

## Concrete models and universal constructions

| Model | Actual relation and tensor | Closed guarantees |
| --- | --- | --- |
| `ProductTypes` / `SumTypes` | Function equality, equivalent to pointwise equality; product / disjoint sum | Native Type product structure, explicit symmetric sum structure, distributivity/naturality and absorption |
| `Relations .product` / `Relations .sum` | Pointwise logical equivalence, reflected as equality by propositional and function extensionality; conjunction / summand-preserving tensor | Both symmetric monoidal structures, exact tensor and braiding formulas, equivalence across tensor tags and with native RelCat, strong monoidal and braided product-tensor interpretation |
| `Setoids.data` / `Setoids.Cat` | Pointwise target equivalence of relation-respecting raw maps | Exact quotient reflection, two explicit symmetric tensors, representative constructions, equivalence with Type and small categorical limits/colimits |
| `Models.catData` / `Models.CatModuloNatIso` | Functors related by existence of a natural isomorphism | Shared native congruence and exact quotient reflection; raw/native quotient equivalence, functor categories and indexed product categories |
| Finite matrices | Native `Mat R` morphism equality; Kronecker tensor on product indices | Closed symmetric monoidal structure on arbitrary finite index types, including empty and rectangular matrices |
| `ZXModel.data .exact` / `.projective` | Existing `ZX.Exact` / `ZX.Proportional`; stack tensor | Closed raw and quotient symmetric monoidal structures at arbitrary wire widths; semantic relation reflection |

In Relations, disjoint sum is also the categorical product. `sumProductIsLimit`
and `indexedSumIsLimit` prove the binary and arbitrary small indexed properties.
The indexed carrier is a dependent sum, not a Cartesian product of carrier types.
Product tensor on Relations is a different operation and is not asserted to be its
categorical product. Sum-tensor associators/unitors use the verified chosen products;
`sum_tensorHom` and `sum_braiding` explicitly identify them with source operations.

`toRelCat` and `fromRelCat` form `relCatEquivalence` for either tensor tag. Product-tensor
coherence and symmetry derive from native `RelCat` through faithful transport;
`toRelCatProductCoreMonoidal` uses identity tensor and unit comparison isomorphisms.
The sum-model projection and pairing map lemmas identify the concrete operations with
their native counterparts; their factorization and uniqueness proofs reuse that foundation.
Native products and coproducts range over `I : Type u` for `RelCat.{u}`. The native
coproduct API is separate from the source sum-model product API.

The tagged sum model exposes its selected Cartesian structure. Native RelCat also has
empty-relation zero morphisms and disjoint-sum biproducts, including indexed biproducts
over `I : Type u`. Generic block composition has disjunction of relational paths as its
entry formula. These interfaces require no preadditive structure. The carrier-product
tensor preserves finite coproducts and supplies `IsMonoidalDistrib`; its chosen
distributivity maps agree with the explicit carrier maps. The sum tensor does not have
that distributivity property, as the one-point/two-point counterexample demonstrates.

Setoids retain representative functions and their respectfulness proofs. They supply
indexed products/coproducts, exponentials with beta/eta and universal properties,
and compatible-family/generated-edge constructions for diagram limits/colimits.
The common `rawLimitObj`/`rawColimitObj` implementations accept any
`RawFunctor D data`, without requiring category laws on the indexing data `D`.
Their cone/cocone factorization and uniqueness hold in the target relation, and
the exact original-arrow compatibility and generating-edge conditions are proved.
Native `Diagram` APIs delegate to this common implementation.
`Diagram.ofQuotientRawFunctor` additionally handles lawful raw indices through
their quotient, with representative-choice independence proved explicitly.
`Models/Setoids/Quotient.lean` separately provides `quotientFunctor` and
`quotientEquivalence` from the morphism quotient to `Type u`. Its full interpretation
uses representative choice to lift arbitrary quotient functions. It transfers
`HasLimitsOfSize.{u,u}` and `HasColimitsOfSize.{u,u}` for ordinary small diagrams.
The raw-index constructions still accept indices without category laws; the native
instances concern genuine functors and do not replace these raw constructions.
The separate free-path bridge identifies raw cones/cocones modulo pointwise leg
equivalence with native cones/cocones at the same vertex. Compatibility on raw arrows
is equivalent to compatibility on all paths. `rawLimitPathIsLimit` and
`rawColimitPathIsColimit` prove the existing representative constructions satisfy the
native universal properties, and their Type interpretations preserve them. Choosing
representative legs does not change the resulting native cone/cocone.
Product, Pi, sum, sigma and exponential comparison equivalences connect their
representatives to ordinary quotient types. Products/Pi reuse existing Mathlib
equivalences; the disjoint sums and map-class/function correspondence are shared additions.

`Constructions` uses actual Mathlib BinaryFan/Fan/Cofan/Cone/Cocone universal
properties for factorization, uniqueness and induced isomorphisms.
`ExponentialWitness A B E` states the source's pair-specific exponential property
using chosen binary products `X × A`, evaluation, transpose, beta and uniqueness.
Its hom equivalence needs only the category and this witness, with no terminal,
monoidal, symmetric or global closure assumption. The shared interface also derives
parameter naturality and an ordinary Mathlib `Functor.RepresentableBy` witness.
`ChosenProductsWith` makes the product family and evaluation presheaf independently
available; `ExponentialWitness.ofRepresentableBy` supplies the reverse constructor.
Evaluation is the universal element, and `uniqueUpToIso` compares witnesses even when
their product choices differ, with evaluation/transpose compatibility in both directions.
An independent example constructs it in the category of infinite types and proves
that this category has no terminal object. A five-element diamond example has the
atom/atom exponential but excludes the atom/bottom exponential for every representing
object and every product choice. A native walking-arrow internal-Hom example also
excludes identification with the pointwise function space.
`Models/Setoids/Exponential.lean` realizes the witness on the existing raw exponential
carrier and proves evaluation/currying compatibility with the quotient comparisons.
Native Cartesian closed APIs remain separate conveniences:
`exponentialHomEquiv` takes `A × X` input, whereas `sourceExponentialHomEquiv`
explicitly braids `X × A` into that convention. Tests distinguish their argument order.
Generic interfaces take universal-property hypotheses explicitly; Types and Setoids
provide actual closed consumer witnesses. Raw limit/colimit factorization and
uniqueness retain `D.Rel`, rather than asserting equality of raw representatives.

Raw functor-category morphisms are `RawNatTrans` modulo component target relation;
Cat's functor relation remains natural isomorphism. Their different meanings are
not conflated. Empty and infinite indexed constructions are covered by regressions.

## Matrix and ZX semantics

The [matrix and ZX contract](contracts/MatrixZX.md) specifies index conventions,
interpretation, scalar policy and source index conventions. Matrix
infrastructure uses native finite index types rather than requiring positive
dimensions or restricting morphisms to unitaries. ZX models retain the existing
syntax; their structural laws include arithmetic boundary transports.

## Scope and source interpretation

The [core automation contract](contracts/Automation.md) covers the relation-to-quotient
bridge, categorical simplification and selected-interval associative rewriting.
The [foliation contract](contracts/Foliation.md) covers typed expressions, weak/strong
layers, syntactic identity trimming and retained elaborated metadata.
The [monoidal contract](contracts/Monoidal.md) covers native coherence and raw
consumer normalization, including explicit tensor choice and structural transports.
The [display contract](contracts/Display.md) covers live Infoview diagrams, selection,
wire conventions and presentation limits. The ZX source adapter distinguishes exact amplitudes from
equivalence up to a nonzero scalar. The Cat source relation is
existence of a natural isomorphism, rather than equality of functors.

Source correspondence is an explicit implementation review, not a machine-checked
translation theorem between Rocq and Lean. [Source map](SourceMap.md) owns that ledger;
[Validation](Validation.md) and [regression coverage](../../Tests/ViCAR/docs/Coverage.md)
identify executable evidence.
