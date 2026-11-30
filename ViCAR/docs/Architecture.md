# ViCAR architecture

The component preserves raw representation while exposing lawful mathematical categories
for existing Mathlib proofs and tactics.

- `Classes/Category.lean` owns raw category data, the law bundle, the quotient,
  native adapters, raw functors and raw natural transformations.
- `Classes/Monoidal.lean` owns raw structural isomorphisms, monoidal/braided/symmetric
  data and laws, and explicit Mathlib structure values on the quotient.
- `Classes/Functor.lean` owns the raw opposite, contravariant bridge, bifunctors
  and componentwise bi-natural transformations and isomorphisms.
- `Models/` owns concrete consumers. Core classes do not import these consumers.
- `Constructions.lean` owns native universal constructions and factorization
  equations/uniqueness reflected back to raw representatives.
- `ViCAR.lean` is the public facade. Internal implementation imports concrete leaves.

The relation models consume the native mathematical structures in
[ForMathlib/CategoryTheory/Category/RelCat](../../ForMathlib/CategoryTheory/Category/RelCat/).
`Relations.lean` retains tensor tags and curried predicates, equips `toRelCat` with
an inverse equivalence, and derives product-tensor coherence and symmetry by faithful
transport. `RelationsSum.lean` preserves the source's concrete lifts while reusing native
projection, factorization and uniqueness proofs. The foundation modules do not import ViCAR.

The quotient has the same objects and precisely the supplied equivalence on morphisms.
Its construction does not require strict syntactic associativity. Monoidal structures
are explicit values indexed by raw tensor data; consumers select one with a local
instance instead of relying on competing global priorities.

The [Contracts](Contracts.md) page owns the semantic guarantees; the
[Source map](SourceMap.md) owns source versions and adaptation responsibilities.
