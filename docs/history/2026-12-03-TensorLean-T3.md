# TensorLean T3 acceptance

This record covers boundary hypergraphs and their interpretation against the
[pinned TensorRocq source and plan](2026-12-03-TensorLean-Plan.md), building on the published
T1/T2 commit `225fc46be9b33e2102ee24aa013c35c6495a1267`. The local T1/T2 checkpoint has
the same Git tree, `d5436ab3dd65f504c06b73b9a8f53c37fa41fdce`.
Current guarantees and responsibility mapping live in
[Contracts](../../TensorLean/docs/Contracts.md#boundary-hypergraphs) and
[Source map](../../TensorLean/docs/SourceMap.md).

## Delivered scope

Directed labelled multihypergraphs have separate vertex and edge carriers, ordered edge
ports and arbitrary ordered boundaries. Their full vertex carrier retains isolated vertices;
parallel edges have independent identities. Finite disjoint union, stacking, actual quotient
identification, composition and contraction preserve the intended incidence information.
Identity, permutation, swap, cup, cap, generator and empty graphs have universal interpretation
theorems. Label maps, structural isomorphisms and supplied generator relations remain distinct.

The state sum weights supported assignments by raw domain multiplicities. Vertex/edge
isomorphism, stacking and graph-to-expression translation preserve tensors for raw domains.
Actual gluing and the primitive tensor laws use the source-appropriate duplicate-free premise.
Composition and contraction give pointwise equality of tensor functions; primitive laws give
supported equality. No injectivity or disjointness condition is imposed on boundaries.

The expression bridge retains every vertex binder, edge atom and boundary delta. Explicit
carrier equivalences extend the indexed translation to arbitrary finite carriers, including
quotients, without silently selecting names. Native finite matrices remain available through
the existing tensor bridge.

## Design and independent review

The source review checked that repeated boundary vertices, repeated edge ports and isolated
vertices are all intentional. In particular, a one-wire identity graph over `[a,a]` has
value `2`; counting each supported value once would change source semantics. Raw weighted
assignment sums were therefore proved equal to the original raw finite-power enumeration.
Regressions distinguish closed loops from the empty graph, scalar edges from isolated
vertices, edge order from boundary order, and semantic equality from structural isomorphism.

Native-reuse review moved the general generated-equivalence and cached-decision mathematics
into `ForMathlib/Order/Setoid/FiniteGenerated*.lean`. Its generated relation is proved equal
to native `Relation.EqvGen.setoid`; assignment factorization uses `Setoid.liftEquiv`.
Independent mathematical consumers import no TensorLean implementation. Boundary-pair
selection and graph semantics remain in TensorLean. The
[placement record](../../ForMathlib/docs/UpstreamPlacement.md#finite-generated-equivalence-relations)
records the search and decision.

An enumeration change exposed a proof-interface issue: the quotient-sum theorem originally
fixed one derived `Fintype` enumeration. It now abstracts the quotient enumeration, so the
cached executable instance and native sums compose without relying on identical enumeration
data. The public graph consumer suite exercises the resulting composition and contraction
theorems, including repeated interfaces.

The final fresh-coverage run also exposed repeated dependency traversal in the existing
audit: calling native `collectAxioms` separately discarded its traversal cache between
declarations. The audit now follows Lean's own export loop, sharing one native cache across
the same selected names. Imported cached entries, private-environment visibility and the
allowed-axiom check are unchanged. A separate comparison matched the old and shared results
for all 767 TensorLean declarations. External temporary modules also called the actual
modified audit: an ordinary theorem was accepted, and a forbidden axiom was rejected with
the expected `Unexpected axiom` error. The legacy coverage reporter retains its full import
view, including private test modules.

Some larger quotient-indexed numerical state sums do not reduce directly with kernel
`decide`, because the native finite-function enumeration retains dependent proof casts.
Those consumers use the universal interpretation theorem and the existing raw tensor
evaluator. Quotient equality and quotient enumeration themselves remain executable.
Graph matching and graph-to-term reconstruction are the next packages; source degree/fusion
helpers are explicitly accounted for in the source map rather than claimed as ported APIs.

## Performance evidence

The retained [benchmark](../../scripts/tensorlean/BenchmarkGluing.lean) runs through
`import TensorLean`. It constructs connected chains, enumerates the resulting native quotient
and checks that exactly one class remains. Final execution used the pinned toolchain, existing
imports/caches and the same host, with concurrent validation work:

| Identification pairs | Initial vertices | Recursive decision, ms | Cached decision, ms |
| ---: | ---: | ---: | ---: |
| 4 | 5 | 0 | 0 |
| 8 | 9 | 10 | 8 |
| 12 | 13 | 1,117 | 46 |
| 20 | 21 | Not run | 399 |
| 32 | 33 | Not run | 3,852 |

The cached relation tables and the quotient enumeration share intermediate results; membership
is proved equivalent to the original relation. The 12-pair workload improved by about 24 times.
This measures quotient execution, not graph matching, cold-build time or peak memory.
T4 still needs the planned comparison scale measurements.

## Validation

The public component and regression builds passed. Full default `lake build` passed with
10,114 jobs, including replayed cached components. The transitive audit checked 26,899
imported project declarations and allowed only `propext`, `Classical.choice` and `Quot.sound`.
No proof holes, new axioms, `native_decide` or raised resource limits were introduced.

The fresh coverage reporter loaded and selected all 977 discovered project source modules.
The generated wiring check, all 22 project Python regressions, public quotient benchmark,
changed documentation links and whitespace checks also passed. Commands are maintained in the
[component validation guide](../../TensorLean/docs/Validation.md) and
[whole-project validation](../Validation.md). Completion evidence refers to this T3 tree,
not to a cold build or a checked cross-language translation.
