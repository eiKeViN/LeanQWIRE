# ViCAR architecture

The component preserves raw representation while exposing lawful mathematical categories
for existing Mathlib proofs and tactics.

- `Classes/Category.lean` owns raw category data, the law bundle, the quotient,
  native adapters, raw functors and raw natural transformations.
- `Classes/Category/Native.lean` compares the ordinary-category adapters with their
  original categories and native congruence quotients.
- `Classes/Category/{Paths,Pi}.lean` supplies the underlying quiver/free-path interpretation
  and generic indexed raw products. `Classes/Functor/{Category,Quotient,Native}.lean`
  owns raw transformation categories, their native comparison, and the exact quotient's
  interpretation universal property.
- `Classes/Monoidal.lean` owns raw structural isomorphisms, monoidal/braided/symmetric
  data and laws, and explicit Mathlib structure values on the quotient.
- `Classes/Monoidal/Coherence.lean` interprets formal structural expressions and reflects
  Mathlib's monoidal coherence into the original raw relation.
- `Classes/Category/Rewrite.lean` owns semantic relation transport through composition;
  `Classes/Monoidal/Rewrite.lean` owns tensor pushout/interchange formulas and cancellation
  supported by explicit inverse laws. These interfaces operate on raw representatives.
- `Classes/Functor.lean` owns the raw opposite, contravariant bridge, bifunctors
  and componentwise bi-natural transformations and isomorphisms.
- `Models/` owns concrete consumers. Core classes do not import these consumers.
- `Constructions.lean` adapts native universal constructions, exports the shared
  pair-specific exponential interface and reflects factorization to raw representatives.
- `Tactic/Bridge.lean` converts selected raw relations and rule proofs into their exact
  quotient equalities, retaining each raw tensor as its explicit `quotientTensor`.
  `Tactic/Simp.lean` normalizes category laws and actual inverse pairs.
  `Tactic/AssocRewrite.lean` builds checked interval conversions from native
  associativity proofs and Mathlib's reassociated rewrite rules.
  `Tactic/Rewrite.lean` supplies raw-relation rule/goal adaptation.
  `Tactic.lean` exposes the public bridge,
  simplification and associative-rewrite commands. The tactics import core interfaces;
  concrete model selection remains with their callers.
- `ViCAR.lean` is the public facade. Internal implementation imports concrete leaves.

The relation models consume the native mathematical structures in
[ForMathlib/CategoryTheory/Category/RelCat](../../ForMathlib/CategoryTheory/Category/RelCat/).
`Relations.lean` retains tensor tags and curried predicates, equips `toRelCat` with
an inverse equivalence, and derives product-tensor coherence and symmetry by faithful
transport. `RelationsSum.lean` preserves the source's concrete lifts while reusing native
projection, factorization and uniqueness proofs. The foundation modules do not import ViCAR.

`Models/Matrix.lean` reuses native `Mat` and its staged Kronecker symmetric structure.
`Models/ZX/*` is the consumer layer importing existing VyZX syntax and semantic rules;
the core classes and mathematical staging do not depend on VyZX. `Interpretation`
transposes the existing denotation into native matrix morphisms, and
`ProjectiveInterpretation` targets the scalar-orbit matrix quotient owned by
`Models/MatrixProjective.lean`. The scalar policy is separate from the syntax and
from the general Kronecker mathematics.
`Models/ZX/Rewrite.lean` registers the proved interpretation of concrete `ZX.stack`:
the scalar-policy data alone does not identify a chosen raw tensor operation.

`Diagram/*` owns typed raw syntax, composition-free layers, dependent sequences
and universal weak/strong/identity-trim correctness and shape theorems.
`Tactic/Diagram/*` owns shared recognition and elaborated metadata;
`Tactic/Foliation.lean` materializes normalized arrows and invokes those theorems.
Structural and unknown atoms retain their original expressions and boundaries.
This representation serves raw syntax and live diagram display, so remains in
ViCAR rather than duplicating native mathematical categories in staging.

Kernel reduction of the indexed diagram normalizers uses primitive recursors to
avoid repeated course-of-values table expansion. The pinned compiler does not
compile these indexed recursors directly, so safe recursive implementations supply
the compiled path via `implemented_by`; pointwise equality certificates connect
each pair. The semantic proofs and tactic-generated terms remain kernel checked.

`Tactic/Monoidal.lean` consumes C5 strong layers, supplies an explicit goal-local
quotient monoidal value, reconstructs native structural expressions, and invokes
Mathlib coherence. `Models/ZX/Coherence.lean` supplies proved source aliases.
`Classes/Functor/Curried.lean` retains lawless-index uncurrying and compares its
lawful descent with native `Functor.uncurry`. The shared metadata and selected
operation matcher remain independent of concrete ZX syntax.

`Display/Protocol.lean` owns the presentation schema; `Display/Extract.lean` reads
typed metadata and selected tensor boundaries. The display widget exposes a Lean
RPC in the saved goal context and a local `with_vicar_diagrams` proof wrapper.
`widget/` owns the pure port layout and React Infoview panel, built as an ES module
against the already pinned ProofWidgets/Infoview interfaces. The checked-in bundle
lets ordinary Lean builds work without Node; frontend changes rebuild that bundle.
The display's quotient adapter recognizes the selected raw datum's native quotient,
reuses its exact tensor and decodes tagged objects through their underlying values.
The renderer uses those ports without choosing raw representatives of quotient arrows.
The quotient path shares the native presentation adapter with monoidal automation,
disabling registered consumer-rule unfolding so unknown named arrows remain opaque.
`widget/src/png.mjs` snapshots the styled SVG and rasterizes its complete bounds
through the browser canvas for PNG export.

## Foundation ownership

| Capability | Shared foundation and retained component responsibility |
| --- | --- |
| Setoids | `ForMathlib/Order/Setoid/{Map,Sum}.lean` owns representative maps, kernel semantics and exact disjoint-sum relations. Existing Mathlib product/Pi setoids and quotient equivalences are reused. `Models/Setoids.lean` keeps bundled objects, raw diagrams and selected tensors; its `Quotient`, `Exponential` and `PathLimits` leaves supply native interpretations. |
| Pair-specific exponentials | `ForMathlib/CategoryTheory/Limits/Shapes/Exponential.lean` owns chosen product families, the universal property, both directions of the `RepresentableBy` bridge and comparison across choices. `Constructions.lean` retains source names and argument-order conveniences. |
| Functors modulo natural isomorphism | `ForMathlib/CategoryTheory/Category/Cat/NatIso.lean` owns the native congruence, quotient, object-isomorphism characterization and isomorphism-class descent. `Models/Cat.lean` supplies raw adapters and source aliases for generic constructions in `Classes/`. |
| Free-diagram cones | `ForMathlib/CategoryTheory/PathCategory/Cones.lean` equates compatibility on generators and paths using ordinary quivers/categories. `Models/Setoids/PathLimits.lean` interprets the retained raw constructions, including lawless indices, as native universal properties. |
| Raw category, functor and tensor data | Remain in `Classes/`: laws are stated in a selected morphism relation and operations remain available without those laws. Mathlib's native category quotient instead starts with a lawful category. The ordinary-category cases have explicit equivalence bridges. |
| Types and generic limit conveniences | `Models/Types.lean` retains the selected sum representation and uses native Type products/closed structure. `Constructions.lean` keeps source-facing names for existing Mathlib universal-property APIs. |
| Kronecker matrices | `ForMathlib/CategoryTheory/Monoidal/Mat.lean` supplies the native finite-matrix tensor; `ForMathlib/LinearAlgebra/Matrix/Kronecker.lean` supplies swap and trace formulas. `Models/Matrix.lean` keeps source-facing choices. |
| ZX and scalar policy | `Models/ZX/*` keeps the original diagram relations, wire conventions and semantic bridges. `MatrixProjective` reuses native unit scalar orbits while retaining zero morphisms. |

The [placement record](../../ForMathlib/docs/UpstreamPlacement.md) owns detailed reuse searches;
[shared examples](../../Tests/ForMathlib/README.md) exercise the mathematical APIs independently.

The quotient has the same objects and precisely the supplied equivalence on morphisms.
Its construction does not require strict syntactic associativity. Monoidal structures
are explicit values indexed by raw tensor data; constructors pass the selected value
explicitly, and related consumers can share a narrow section-local instance. Native
tensor choices do not compete through global priorities.

The automation bridge recognizes concrete model operations only at a `quotientMap`
boundary, using three generic interpretation equations for identity, composition
and an explicitly supplied raw tensor, plus consumer equations registered with
`vicar_transport`. The ZX adapter currently contributes the concrete stack equation.
Matching these proved equations may unfold selected data projections; transport
rejects applications that leave additional proof obligations. Other atomic arrows
remain opaque. This accommodates concrete semireducible models without applying
a broader unfolding policy to categorical normalization.

The native composition engine remains within ViCAR because it supplies the
source-facing interval interface used by the raw semantic bridge. It reuses native
category laws and Mathlib's reassociation API; this adapter does not introduce
a separate general mathematical foundation in `ForMathlib`.

The [Contracts](Contracts.md) page owns the semantic guarantees; the
[automation contract](contracts/Automation.md) owns tactic syntax and selection semantics;
the [Source map](SourceMap.md) owns source versions and adaptation responsibilities.
