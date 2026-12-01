# ViCAR architecture

The component preserves raw representation while exposing lawful mathematical categories
for existing Mathlib proofs and tactics.

- `Classes/Category.lean` owns raw category data, the law bundle, the quotient,
  native adapters, raw functors and raw natural transformations.
- `Classes/Category/Native.lean` compares the ordinary-category adapters with their
  original categories and native congruence quotients.
- `Classes/Monoidal.lean` owns raw structural isomorphisms, monoidal/braided/symmetric
  data and laws, and explicit Mathlib structure values on the quotient.
- `Classes/Functor.lean` owns the raw opposite, contravariant bridge, bifunctors
  and componentwise bi-natural transformations and isomorphisms.
- `Models/` owns concrete consumers. Core classes do not import these consumers.
- `Constructions.lean` adapts native universal constructions, exports the shared
  pair-specific exponential interface and reflects factorization to raw representatives.
- `ViCAR.lean` is the public facade. Internal implementation imports concrete leaves.

The relation models consume the native mathematical structures in
[ForMathlib/CategoryTheory/Category/RelCat](../../ForMathlib/CategoryTheory/Category/RelCat/).
`Relations.lean` retains tensor tags and curried predicates, equips `toRelCat` with
an inverse equivalence, and derives product-tensor coherence and symmetry by faithful
transport. `RelationsSum.lean` preserves the source's concrete lifts while reusing native
projection, factorization and uniqueness proofs. The foundation modules do not import ViCAR.

## Foundation ownership

| Capability | Shared foundation and retained component responsibility |
| --- | --- |
| Setoids | `ForMathlib/Order/Setoid/{Map,Sum}.lean` owns representative maps, their quotient semantics and disjoint-sum setoids. Existing Mathlib product/Pi setoids and quotient equivalences are reused. `Models/Setoids.lean` keeps bundled objects, raw diagrams and selected tensors; `Models/Setoids/Quotient.lean` supplies the interpretation into types. |
| Pair-specific exponentials | `ForMathlib/CategoryTheory/Limits/Shapes/Exponential.lean` owns the universal property, parameter naturality and `RepresentableBy` bridge. `Constructions.lean` retains its source names and argument-order conveniences. |
| Functors modulo natural isomorphism | `ForMathlib/CategoryTheory/Category/Cat/NatIso.lean` owns the native congruence and quotient. `Models/Cat.lean` supplies raw adapters, raw functor categories and source conventions. |
| Raw category, functor and tensor data | Remain in `Classes/`: laws are stated in a selected morphism relation and operations remain available without those laws. Mathlib's native category quotient instead starts with a lawful category. The ordinary-category cases have explicit equivalence bridges. |
| Types and generic limit conveniences | `Models/Types.lean` retains the selected sum representation and uses native Type products/closed structure. `Constructions.lean` keeps source-facing names for existing Mathlib universal-property APIs. |

The [placement record](../../ForMathlib/docs/UpstreamPlacement.md) owns detailed reuse searches;
[shared examples](../../Tests/ForMathlib/README.md) exercise the mathematical APIs independently.

The quotient has the same objects and precisely the supplied equivalence on morphisms.
Its construction does not require strict syntactic associativity. Monoidal structures
are explicit values indexed by raw tensor data; consumers select one with a local
instance instead of relying on competing global priorities.

The [Contracts](Contracts.md) page owns the semantic guarantees; the
[Source map](SourceMap.md) owns source versions and adaptation responsibilities.
