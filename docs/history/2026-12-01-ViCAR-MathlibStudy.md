# Mathlib study of ViCAR foundations

Study baseline: [LeanQWIRE `8991196`](https://github.com/eiKeViN/LeanQWIRE/commit/89911967016566d1bbe671f7afefe3dcd382ca79),
with Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Lean 4.36.0.
Five independent reading paths started from Mathlib mathematics, consumers and development
history, then returned to the pilot. The earlier quality checklist was not the research frame.
This record proposes improvements; it changes no implementation or development policy.

The [compiled probe packet](2026-12-01-ViCAR-MathlibStudy-Probes.md) preserves the experiments,
including an expected compilation failure and successful alternatives. Historical reviewer
arguments, current source behavior and our proposed changes are distinguished below.

## Reading paths and discoveries

| Reading path | Mathlib material and actual uses | Main discovery |
| --- | --- | --- |
| Setoids and maps | `Order/Setoid/Basic`, `Order/RelIso/Basic`, `Basic/FunLike/Basic`, quotient elimination; order/graph morphisms and product quotients | The semantic map relation is a standard kernel; explicit right inverses and representative equations matter. A recent compiler-facing change also applies to our new bundle. |
| Relations and tensors | `Category/RelCat`, `Basic/Rel`, Cartesian and distributive monoidal structures, zero morphisms and binary biproducts; uniform spaces and relation operations | Curried and set-of-pairs representations serve different uses. Sum is both product and coproduct here; carrier-product tensor is a separate operation. |
| Exponentials | Closed/Cartesian/Types/functor-category files, `RepresentedBy`, Yoneda and adjunctions; internal algebraic objects and simplicial enrichment | Representation includes naturality and a universal element. Chosen data should enrich the intended tensor, and pair-specific exponentials need not become global closed structure. |
| Cat and natural isomorphism | Cat, functor categories, quotient, isomorphism classes, Pi and equivalences; homotopy-category/shift constructions | Quotient APIs support descent and generic functor capabilities. The object-level meaning of our Cat quotient deserves its own theorem. |
| Raw data and semantics | Quivers, prefunctors, Paths, localization, free monoidal categories and categorical quotients | Mathlib also needs operations before laws and syntax before quotienting. The useful improvement is an interpretation interface, not compulsory inheritance or strictification. |

## What the history explains

### Function bundles have compiler and search behavior

[PR #8386](https://github.com/leanprover-community/mathlib4/pull/8386) separated function
data from preservation classes: morphism classes take `FunLike` as a parameter and live in
`Prop`. Its description and reviews discuss coercion search, failing instance search,
type synonyms and `outParam`; this was not merely a preference for shorter structures.
Our `RelHomClass` integration follows that established separation.

[PR #43620](https://github.com/leanprover-community/mathlib4/pull/43620), implemented by
[a5c1af9](https://github.com/leanprover-community/mathlib4/commit/a5c1af9396da72739b771223b8d82aa3b3361a63),
later added `macro_inline` to function-like instances, including `RelHom`'s. It restores
computability when unused arguments must disappear before the compiler's noncomputability
check. The related [Lean issue #14894](https://github.com/leanprover/lean4/issues/14894)
explains the compiler concern. This history led to a reproducible problem in our wrapper.

### Mathematical equivalence does not settle a chosen representation

[PR #44999](https://github.com/leanprover-community/mathlib4/pull/44999),
[d170374](https://github.com/leanprover-community/mathlib4/commit/d1703744a15f9cb2dd6ddfe69305db74d595ed4a),
corrected `Setoid.gi.choice`: satisfying the same mathematical laws did not preserve the
definitional behavior intended by the choice field. In `Setoid.Basic`, the quotient-kernel
equivalence supplied with an explicit right inverse is likewise distinct from a construction
which obtains representatives merely from surjectivity.

The limits history makes a related distinction. Mathlib3
[#3995](https://github.com/leanprover-community/mathlib3/pull/3995) moved existence of limits
into `Prop`; [discussion](https://github.com/leanprover-community/mathlib3/pull/3995#issuecomment-689359223)
records both the instance-coherence motivation and constructive concerns. Mathlib4
[#11248](https://github.com/leanprover-community/mathlib4/pull/11248) later supplied chosen
products for concrete internal-algebra uses; a
[reviewer explicitly wanted their use localized](https://github.com/leanprover-community/mathlib4/pull/11248#pullrequestreview-1926284478).
These are contextual choices, rather than one direction of travel for every library.

### Add properties to the tensor already being used

The [review of #13710](https://github.com/leanprover-community/mathlib4/pull/13710#discussion_r1634999322)
identified two different monoidal structures coexisting through the old `CartesianClosed`
interface and recommended constructing `MonoidalClosed` for the intended structure.
Another [review](https://github.com/leanprover-community/mathlib4/pull/13710#discussion_r1634843006)
requested the more general `HomObj`/functor-Hom construction for simplicial enrichment.

[PR #24399](https://github.com/leanprover-community/mathlib4/pull/24399),
[1def1b4](https://github.com/leanprover-community/mathlib4/commit/1def1b4f8b192da4e848ea4bc1e493f0827150c8),
changed chosen Cartesian structure to extend existing monoidal data, motivated by opposite
categories and `Mon_ C`. Its [discussion](https://github.com/leanprover-community/mathlib4/pull/24399#discussion_r2062737991)
also explains why braiding remains separate data. Later,
[#36331](https://github.com/leanprover-community/mathlib4/pull/36331) stopped rebuilding the
functor category's pointwise tensor through another chosen-product construction, even though
the results were definitionally equal after unfolding. No numerical speedup follows from that fact.

### Representation changes have consumers and counterarguments

[#25587](https://github.com/leanprover-community/mathlib4/pull/25587) adopted sets of pairs
for relations because uniformities actually contain `Set (α × α)` and needed the Set API.
[#27447](https://github.com/leanprover-community/mathlib4/pull/27447) then renamed this
representation `SetRel` and restored curried `Rel` for clarity and compatibility.
[Issue #39397](https://github.com/leanprover-community/mathlib4/issues/39397) challenged the
claim that the curried form was inherently worse; [#42354](https://github.com/leanprover-community/mathlib4/pull/42354)
rewrote the explanation around different uses. This supports keeping our source predicates
and a faithful native bridge, rather than replacing every occurrence with sets of pairs.

Cat wrappers have a similarly specific motivation.
[#31807](https://github.com/leanprover-community/mathlib4/pull/31807),
[07ecd39](https://github.com/leanprover-community/mathlib4/commit/07ecd39affe136aa26cce17ebdec1268917ecd90),
wrapped functors and transformations as Cat morphisms. The
[API discussion](https://github.com/leanprover-community/mathlib4/pull/31807#discussion_r2554294177)
explains how alternative `.app`/`.obj` spellings can split normalization paths, with a
[dependent-typing example](https://github.com/leanprover-community/mathlib4/pull/31807#discussion_r2557751460).
Fewer wrappers is not automatically a better interface.

### Mathlib itself develops mathematics below Category

[#31632](https://github.com/leanprover-community/mathlib4/pull/31632),
[#31718](https://github.com/leanprover-community/mathlib4/pull/31718) and
[#31160](https://github.com/leanprover-community/mathlib4/pull/31160) moved applicable material
to `CategoryStruct`, with bicategories and stacks among the motivating uses.
[#28106](https://github.com/leanprover-community/mathlib4/pull/28106) nevertheless removed
`Functor extends Prefunctor` to improve elaboration: sharing mathematical layers did not
require that particular inheritance graph.

`Monoidal/Free/Basic` is especially close to ViCAR: raw syntax, generated equivalence,
hom-setoid quotient and semantic interpretation. [#11172](https://github.com/leanprover-community/mathlib4/pull/11172)
even added raw whiskering primitives for the coherence reifier's definitional contract.
Raw data is useful mathematical infrastructure; which primitives to retain depends on its uses.

## Concrete improvements exposed by the study

### Repair executable coercion for arbitrary chosen setoids

The current `Setoid.Hom` function-like instance lacks `@[macro_inline]`. This new execution
scenario fails with `lean.dependsOnNoncomputable`, although it only applies a supplied function:

```lean
noncomputable def chosenSetoid : Setoid Nat :=
  Classical.choice (show Nonempty (Setoid Nat) from ⟨⊥⟩)

def runChosen (f : Setoid.Hom chosenSetoid chosenSetoid) (n : Nat) : Nat := f n
```

An otherwise identical local instance with the attribute makes that definition compile.
The probe checks both outcomes. This is a demonstrated new-use failure, not a claim that
the existing project build fails. The small follow-up is the instance attribute plus a
compilation regression for this execution scenario.

### Make existing categorical capabilities available at their public names

`Cat.natIsoProjection.Full` and `.EssSurj` currently fail ordinary instance synthesis,
although `inferInstanceAs` supplies both from the underlying `Quotient.functor`. Exporting
these instances lets generic consumers lift quotient arrows without unfolding the projection.
The same applies to the component projection. Faithfulness is not implied or proposed.

For `Relations .sum`, locally enabling the existing `sumCartesian` makes generic projections,
pairing and terminal maps agree with the source operations by `rfl`, and supplies finite products.
The tagged sum model can expose this Cartesian instance and derive its current monoidal
instance from it, checking instance coherence. Native `RelCat` should still retain explicit
tensor choices, since it supports two different tensors on the same carrier category.

### Remove a source-law requirement introduced by the proof route

`Models.rawNatCompose` proves naturality by descending both source and target to quotients.
A direct relational proof using target associativity, congruence and the two naturality laws
needs only `CategoryLaws cD`. The raw functor category and all its laws then work for a
lawless source `cC`; the probe constructs them in that context.

`rawProductFunctor` also has explicit law assumptions unused by its construction; assembly
from the component functors compiles without them. These general constructions can move out
of the concrete Cat model when implemented. Other operations must be inspected individually:
for example, raw component projection uses target reflexivity.

### Expose the kernel and the exact fiber relation

The existing map-semantics theorem gives the stronger standard interface
`Hom.setoid r s = Setoid.ker Hom.quotientMap`. An explicit kernel bridge connects the result
to Mathlib's first-isomorphism API. A replacement quotient equivalence using
`quotientKerEquivOfRightInverse` compiles and retains its representative computation by `rfl`;
rewriting the present short implementation is optional.

`SigmaStep r` is already an equivalence when every fiber is a setoid. Consequently the probe
proves both `sigma r x y ↔ SigmaStep r x y` and
`sigma r ⟨i,a⟩ ⟨i,b⟩ ↔ r i a b`. Publishing these characterizations is more useful than only
exposing tag equality. The current generator presentation can remain. A raw colimit's edge
relation is generally not transitive, so this observation does not remove its need for closure.

### Connect raw setoid exponentials to the native witness

The setoid model already has evaluation, currying and uniqueness on representatives.
The probe descends currying by `Quotient.liftOn` and builds an `ExponentialWitness` on the
existing chosen exponential carrier. This is a missing bridge between two implemented layers.
Compatibility equations with the existing quotient/function-space comparison should accompany
the bridge; those equations are follow-up work, not claimed by the current probe.

Additional probes identify evaluation as the represented presheaf's universal element,
reconstruct a witness from a representation with the same selected products, and compare
different choices of product cones to obtain `E ≅ E'` via `RepresentableBy.uniqueUpToIso`.
Factoring the product family/presheaf out of a complete witness would make the reverse
constructor independently usable if such consumers recur. A new global closedness class
is not required for this work.

Keep the pair-specific specification and the infinite-types/no-terminal example. A further
mathematical example, not formalized here, is the five-element diamond lattice: a fixed atom
has an exponential for output equal to that atom, but not for output bottom. It separates
one input/output pair from `Closed A`, which requires every output object.

### State the object-level meaning of the Cat quotient

The following exact characterization compiled, without additional assumptions:

```lean
Nonempty (Cat.natIsoProjection.obj C ≅ Cat.natIsoProjection.obj D) ↔
  Nonempty (C ≌ D)
```

For the reverse implication, fullness supplies two functor representatives; equality
reflection gives unit/counit natural isomorphisms; `Equivalence.mk` performs adjointification.
Thus equivalent categories become isomorphic objects in this quotient, while the object
carrier itself is retained. They are not equated as objects. This deserves an exposed
theorem and a consumer, complementing the existing tests of functor classes.

The probe also descends `isomorphismClasses` through the quotient using native `Quotient.lift`.
Mathlib's actual homotopy-category/shift consumers use analogous natural-transformation
and natural-isomorphism descent, introduced in
[#6653](https://github.com/leanprover-community/mathlib4/pull/6653) and developed in
[#14087](https://github.com/leanprover-community/mathlib4/pull/14087).

### Supply interpretation and representation boundaries

For a lawful raw source and an ordinary target category, the probe supplies lift, restriction
and both roundtrips for
`RawFunctor D (CategoryData.ofCategory C) ≃ (D.QuotientCat ⥤ C)`.
Existing adapters already give that expressive power; the universal property would package
it for semantic interpretations and uniqueness arguments.

For a lawless source, a separate Paths bridge works using only target laws:
`Paths (RawCarrier D) ⥤ E.QuotientCat`. Mathlib localization uses this quiver/free-category
route. Connecting raw cones to native cones still requires proving that compatibility on
generators is equivalent to compatibility on paths; that larger bridge is proposed, not done.
Do not replace ViCAR's exact relation-reflecting quotient by an unrestricted generated closure.

On relations, a `toRelCat` bridge for `isoOfEquiv` turns the remaining associator-compatibility
proof into boundary normalization and native identity/tensor laws. Structural graph symmetry
can similarly use `Functor.map_comp`. Naturality for arbitrary nondeterministic relations
still needs a proof covering those relations, not merely function graphs.

## Optional mathematical development

The same sum object in `RelCat` already satisfies product and coproduct universal properties.
The probe adds empty-relation zero morphisms, packages the four inclusion/projection equations
as a `BinaryBicone`, and reuses both existing universal properties to obtain an `IsBilimit`
and `HasBinaryBiproduct`. This opens generic block/matrix interfaces. It does not supply
an additive group structure or justify declaring the category preadditive.

Our carrier-product tensor distributes over sum coproducts. A future generic interface is
`IsMonoidalDistrib` for that tensor. It is not Cartesian distributivity of the sum tensor:
setting `A = PUnit` and `B = C = PEmpty` in the latter would require an isomorphism between
a one-point and a two-point relation object, excluded by Mathlib's `rel_iso_iff`.

Future pure structural rewriting can also use Mathlib monoidal coherence on the quotient
and reflect the result through `quotientMap_eq_iff`. Structural coherence does not assert
equality of arbitrary circuit gates.

## Suggested follow-up and verification

Start with the demonstrated executable-coercion failure and the already-proved structures
hidden from generic consumers. Then connect the setoid exponential and expose the raw/quotient
and Cat-object semantics. Treat free-diagram limits, biproducts and generic distributivity as
separate mathematical developments with their own consumers, rather than prerequisites for
fixing the smaller interfaces.

The coordinator reran all ten archived probes with the pinned compiler. All exited zero;
the expected failure is guarded, and one Cartesian probe emits an unused-variable warning.
No proof holes, new axioms or `native_decide` occur in the packet. Printed axiom dependencies
of the four exponential constructions are the existing `propext`, `Classical.choice` and
`Quot.sound`; the probes do not establish choice-free implementations. Proposed changes
remain research results and have not been installed in the project.

Old Bors PR metadata can identify a test merge rather than the actual source commit.
The study used pinned code, commit search and actual review text; closing or merging a PR
was not treated as evidence of general agreement or measured quality improvement.
