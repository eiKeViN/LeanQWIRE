# TensorLean architecture

TensorLean separates selected finite summation from tensor boundaries and symbolic syntax.
The core imports Mathlib and has no dependency on concrete quantum languages.

`Domain.lean` owns an explicit enumeration, its support, raw summation and the well-formedness
condition needed for delta elimination. A finite power enumerates boundary assignments;
even the zeroth power of an empty domain has one assignment. Multiplicities are retained
until a theorem explicitly assumes no duplicates.

`Tensor/*` owns functions from input/output assignments to scalars, the supported equivalence,
tensor operations and native matrix bridges. Equality outside the selected support is not
part of supported equivalence. Matrices restrict to the support; agreement with raw sums
requires the well-formedness condition.

`Expr/*` owns scope-indexed variables and expressions, semantic environments and verified
transformations. Bound indices use `Fin n`; a summation extends the scope. Renaming and
substitution lift under a binder. This representation eliminates malformed bound indices
instead of carrying validity proofs through each symbolic operation.
`Expr/Constraints.lean` scans normalized factor lists for either orientation of a usable delta,
then performs proved capture-free contraction from inner binders outward.

`Graph/*` owns directed labelled multihypergraphs with independent vertex and edge carriers.
Ordered incidence lists and boundary functions permit repeated vertices. All vertices in the
carrier belong to the graph, including isolated ones. Sum types provide disjoint namespaces;
finite quotients provide actual vertex identification without fresh identifier allocation.
The `Fin` specialization supplies an indexed representation for the expression bridge;
explicit carrier equivalences provide the same translation for arbitrary finite graphs.

Graph interpretation sums functions into the supported subtype, weighting each assignment by
its raw enumeration multiplicities. On duplicate-free domains all weights are one. Native
finite sums/products supply vertex-renaming and disjoint-union laws. The gluing assignment
bijection connects quotient state sums to constrained state sums; closed classes remain
vertices. Sequential composition shares the contraction proof through a reordered disjoint graph.
The [native finite-generated setoid extensions](../../ForMathlib/Order/Setoid/FiniteGenerated.lean)
own the general quotient mathematics. Their finite relation decider and quotient enumeration
share cached class tables, with a proof that membership agrees with the generated relation.

The pinned Mathlib `Combinatorics/Hypergraph/Basic` uses unordered vertex sets as edges and
does not retain parallel edges. TensorLean needs directed ordered ports and edge identities,
so this representation belongs in the component. It reuses native lists, finite functions,
`Setoid`, `Quotient`, the staged finite-generated setoid API and finite sums. Boundary pair
selection and graph operations remain here; generic quotient construction and assignment
factorization live in `ForMathlib` and import no component implementation.

`TensorLean.lean` exports the tensor, expression, graph, APROP, theory and generic adapter APIs.
`TensorLean.Theory` and `TensorLean.Adapter` are separately importable. `TensorLean.Tactic`
adds proof-generation machinery without making the core import it. None of these entries
imports a concrete quantum diagram language. Selected enumeration semantics and expression
representations stay in the component; their mathematical infrastructure uses pinned Mathlib.

`Tensor/Monoidal.lean` proves selected-domain interchange directly by finite summation and
an equivalence between supported assignments to consecutive blocks and pairs of assignments.
The shared example algebra uses this theorem for symbolic arities instead of constructing
a fresh finite graph certificate for each interchange law.
`Tensor/Symmetric.lean` similarly eliminates swap/permutation boundary deltas directly;
larger examples can combine the resulting naturality and reindexing laws without quoting
an entire multi-box diagram as a new graph certificate.

`Graph/Comparison/*` separates checked incidence certificates and delayed label obligations
from the source-guided search. It reuses native `PEquiv` and its
[consistent extension/totalization API](../../ForMathlib/Basic/PEquiv.lean). The search order,
budget and statistics are explicit component data. Completed candidates pass the independent
checker before becoming public witnesses. The high-level `Graph/Comparison.lean` facade
adds exact and relation-valued comparisons and one-sided Boolean soundness.

`Graph/Matching.lean` checks injective incidence embeddings without imposing host external
boundary alignment. `Graph/Matching/Search.lean` reuses the same edge-search engine for
first matches and bounded distinct placements. These modules supply the interface data
consumed by context reconstruction; its admissibility conditions belong to `Graph/Rewrite/*`.
Current contracts are in [comparison and matching](contracts/Comparison.md).

`Graph/Presentation.lean` packages an actual finite graph with computational carrier instances
and explicit traversal lists. Primitive graphs use finite indices; stacking uses disjoint
sums; composition uses the existing finite-generated quotient. Representative-image lists,
with duplicate removal after gluing, supply executable traversal orders without choosing
names for arbitrary quotient classes. These lists guide reconstruction and search; the final
checker still checks the complete carriers.

Presentation constructors explicitly select the staged
[`Sum.decidableEq`](../../ForMathlib/Data/Sum/Basic.lean) for tagged quotient carriers.
It preserves kernel computation when component equality identifies different representatives;
the pinned derived core decision otherwise inserts a blocking equality transport. This is
a local computational choice on native sums, with no competing global instance.

`AProp/Syntax.lean` owns arity-indexed raw diagrams with freely labelled generators.
`AProp/Semantics.lean` gives the direct tensor interpretation; `AProp/Graph.lean` gives the
actual graph interpretation, and `AProp/GraphSemantics.lean` proves supported agreement.
`AProp/Permutation.lean` certifies source output-order lists using the existing native
partial-equivalence API. `AProp/Reconstruct.lean` performs greedy frontier extraction;
`AProp/Checked.lean` independently certifies the result with T4 exact graph comparison.
The [APROP contract](contracts/AProp.md) owns their guarantees and partial failure behavior.

The pinned Mathlib `CategoryTheory/Monoidal/Free/Basic.lean` supplies coherence morphisms
between parenthesizations of a generating type, rather than executable arbitrary-arity
generators, symmetry and compact constructors. Its `CategoryTheory/Monoidal/Rigid/Basic.lean`
supplies semantic duality interfaces. Neither directly supplies this raw source syntax or
graph extraction algorithm, so those stay in TensorLean. The native finite-index, partial-map
and quotient APIs already provide their mathematical infrastructure. No new foundation
hierarchy is introduced by this layer.

`Graph/Context.lean` owns compact one-hole graphs, actual quotient plugging and its tensor
contraction bridge. The context's trailing input/output blocks face the hole in opposite
directions, supporting feedback as well as directed diagrams. Native quotient and contraction
APIs provide the mathematics; no categorical DPO hierarchy is introduced.

`Graph/Rewrite/Restrict.lean` constructs checked native subtype restrictions. `Cut.lean`
extracts the unmatched complement and checks dangling incidence at matched interior vertices.
`Decomposition.lean` separately retains source predecessor regions, interface cutsets and
bypass-based left/right proposals. `Graph/Rewriting.lean` certifies the whole reassembled graph
and the selected occurrence using canonical partial maps and the existing independent checker.
Shape certificates retain generator relations as obligations; exact-label promotion gives an
ordinary `Iso`. Discovery does not assume a pattern is a syntax subtree.

`AProp/Rewriting.lean` reconstructs checked contexts and replacement graphs, with a universal
semantic theorem consuming the local rule. Source-style surrounding terms share its
`SandwichContext` congruence and checked reconstruction adapters. Current guarantees and
partial failure behavior are in [rewriting](contracts/Rewriting.md).

`Theory/Scalar.lean` bridges the source's coefficient/variable-list expressions to native
`MvPolynomial`, generated `RingCon` quotients and their evaluation maps. `Theory/Signature.lean`
builds symbolic generator-entry polynomials and the supported scalar-congruence diagram
relation. `Theory/Interpretation.lean` constructs the quotient model, validates concrete
models and transports graph and context certificates. Native algebra supplies the general
free-scalar and quotient structures; signatures and selected-entry equations remain component
data. The [theory contract](contracts/Theory.md) states the preserved relation.

`Adapter.lean` contains explicit reflective data for an independent client's relation,
operations and tensor interpretation. Compositional quotation and recursive denotation share
that adapter; client rules propagate through client operation congruences. No reverse
implication from the client relation to exact tensor equality is installed.

`Tactic/Reify.lean` maps visible APROP constructors to a finite opaque-atom alphabet and
provides the supplied-map semantic bridge. `Tactic/SMC.lean` uses it for structural solving
and cleanup. `Tactic/RewriteData.lean` separates native proposals from occurrence/context/result
checking; `Tactic/Rewrite.lean` turns the latter's proofs into selected-side rule steps.
`Tactic/Adapter.lean` transfers quoted client goals and independently checks the original
source sandwich before client-congruence rewriting. `Tactic/Expr.lean` exposes the proved
constraint simplifier. Detailed proof-generation and failure contracts are in
[automation](contracts/Automation.md).

`Tactic/Congruence.lean` implements `tensor_subst` by explicit APROP syntax traversal and
the existing semantic composition/stacking congruences. Its syntactic occurrence order is
separate from graph matching, and it requires no finite graph construction or well-formedness.

`Adapter/VyZX/Indexing.lean` owns the complete Boolean domain, native argument transpose and
big-endian numeric matrix inverses. `Adapter/VyZX/Semantics.lean` supplies the actual complex
interpretation, exact reflective adapter and arity-polymorphic labels. `Adapter/VyZX.lean`
constructs the native primitive bundle and structural quotation of all native constructors.
It reuses native verified matrix universality only for noncanonical Hadamard/scalar arities;
ordinary spiders, the one-wire box and nullary scalar retain canonical native graphs.

`Tactic/VyZX.lean` quotes native syntax before calling the existing checked APROP engine.
Derived scalar/transport expressions have direct semantic quotation lemmas, so their
noncomputable native graph-synthesis choices need not be executed by proof generation.
These concrete entries depend on VyZX without reversing the semantic core's dependency.

`Examples/*` supplies separate source presentations and concrete clients. `Examples/Algebra.lean`
shares derived tensor-power constructions across Frobenius and Hopf presentations.
`Examples/ZX/Signature.lean` isolates the preserved abstract rules from their worked examples;
`Examples/ZXBoundary.lean` proves their semantic collapse and incompatibility with concrete
complex spiders. `Examples/VyZX.lean` uses the independently validated concrete adapter.
The `TensorLean.Examples` aggregate remains separate from `TensorLean` and `TensorLean.Tactic`.
Current boundaries are owned by the [example](contracts/Examples.md) and
[concrete VyZX](contracts/VyZX.md) contracts.
