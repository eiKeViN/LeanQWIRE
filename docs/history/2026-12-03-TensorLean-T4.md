# TensorLean T4 acceptance

This record covers checked graph comparison and matching against the
[pinned TensorRocq source and package plan](2026-12-03-TensorLean-Plan.md). It starts from
published T3 commit `dc61ab26e3f8f490d4d00ac65457f80832b3a999`, whose tree
`90a8ea20d9487aef62dcbeed01e04f2bbf15e816` matches the local T3 acceptance checkpoint.
The current guarantees are maintained in
[comparison and matching](../../TensorLean/docs/contracts/Comparison.md), with responsibility
correspondence in the [source map](../../TensorLean/docs/SourceMap.md).

## Delivered checkpoint

T4 supplies checked shape certificates, separate generator-label obligations, exact and
relation-valued comparison, partial-map candidate checking, bounded first-success search,
checked incidence embeddings and bounded distinct occurrence collection. Every accepted
candidate is independently checked against all finite vertices, edge identities, ordered
port lists and, for isomorphisms, ordered external boundaries.

Exact comparison returns an actual `Iso`. Its Boolean facade has a one-sided soundness
theorem and a raw tensor-preservation corollary. Shape-only search returns a finite multiset
of label obligations; it requires no decision procedure for semantic label equality.
Supplying those proofs gives the intended generator relation and tensor interpretation.
The checked-label path also supports a sound Boolean filter without assuming it completely
decides the relation.

The matching layer handles internal pattern boundaries, additional incident host edges and
independent parallel-edge occurrences. Its semantic theorem concerns the selected host-edge
product under valuation pullback. Valid rewrite-context reconstruction remains the T6
checkpoint. The source `graph_monos` has no corresponding soundness theorem; its isolated-count
gate is replaced by the explicit non-induced incidence-embedding contract. In particular,
an isolated pattern vertex may map to a host vertex incident to context edges.

## Design and review feedback

Native `PEquiv` already represents mutually inverse optional maps, so no separate `Piso`
structure was introduced. Consistent insertion and checked totalization extend the native
API in `ForMathlib/Basic/PEquiv.lean`. Success preserves old pairs and all requested constraints;
overwrites and target collisions are rejected. Totalization uses the stored inverse without
choice. Independent mathematical consumers distinguish an embedding from a total bijection.
The [placement record](../../ForMathlib/docs/UpstreamPlacement.md#compatible-partial-equivalences)
records native searches and this responsibility split.

A generic `Fintype` does not supply a chosen executable list: native `Finset.toList` is
noncomputable. Search therefore takes explicit per-graph `SearchOrder` lists, with standard
`Fin` and explicit-equivalence constructors. Quotient clients can supply representative
images directly. These orders guide search without being trusted completeness assumptions;
the final checker still quantifies over the entire finite carriers.

The search seeds boundary constraints, tries compatible edge pairs, propagates ordered port
constraints through the same partial bijection and completes unused vertices greedily.
It stops at the first checked candidate instead of constructing all edge permutations.
Occurrence collection restarts this engine with previous vertex/edge placements excluded;
each restart has its own step budget.

Independent source and implementation review found no result-as-premise, missing label check
or way for malformed orders/budgets to produce false acceptance. The 38 comparison and 41
matching consumer examples import only `TensorLean`. They exercise renamed graphs with
repeated ports and isolated vertices, changed labels/order/boundaries/multiplicity, generic
parameter labels, raw tensor preservation, internal boundary images, extra host edges,
selected-product semantics, distinct occurrences and budget exhaustion. Five additional
external adversarial examples checked duplicate traversal orders and shape acceptance versus
exact-label rejection. These are Lean/source-review results, not a checked Rocq-to-Lean translation.

An additional external consumer compared actual `compose (identity 2) (identity 2)` with
the two-wire identity. Explicit representative images, followed by duplicate removal, supplied
the four-vertex/two-class quotient order. Kernel `decide` checked search acceptance, and the
extracted `Iso` gave universal raw tensor equality. This exercises the multivertex quotient
path needed by prospective typed-diagram clients, without adding a chosen enumeration axiom.

## Early scale evidence

The retained [public workload script](../../scripts/tensorlean/BenchmarkComparison.lean)
passed all 38 result/exhaustion assertions; the complete
[CSV output](data/TensorLeanT4Comparison.csv) is retained with this record. Measurements used
the pinned toolchain with
existing imports and caches, with other validation work on the host. Vertex and edge
identifiers were independently reversed on the directed-chain family:

| Chain edges | Initial vertices | Pairing/check steps | Complete candidates | Search, ms | Supplied-map check, ms |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 9 | 37 | 1 | 2 | 1 |
| 16 | 17 | 137 | 1 | 3 | 1 |
| 32 | 33 | 529 | 1 | 13 | 1 |
| 64 | 65 | 2,081 | 1 | 61 | 1 |

At size 64, parallel and scalar positive families each used 65 steps and one complete
candidate, taking 4 and 5 ms respectively. A 64-isolated-vertex graph needed one completed
candidate and 4 ms. Changed labels and ordered ports rejected after 64 attempts without a
complete candidate; a changed edge count rejected before search.

A known isomorphic 64-edge chain exhausted a one-step budget. An ambiguous eight-scalar-edge
negative exhausted 1,000 steps in 5 ms. These cases demonstrate conservative failure and
remaining combinatorial ambiguity. An actual quotient-based cup/cap loop compared successfully
in one completed candidate (2 ms). Matching one internal edge of a renamed 64-edge chain took
two steps and one candidate (1 ms); collecting four occurrences checked four distinct host
edge identities in 5 ms.

The step count includes attempted edge pairings and completed-candidate checks; it is not a
wall-clock bound. Supplied-map and occurrence-list APIs do not report these counters, so
their CSV counter fields are zero. Zero-millisecond rows are below timer resolution.
The run measures execution, separately from elaboration, kernel checking, cold builds, peak
memory and search completeness. Later T6/T8 measurements remain in their owning packages.

## Validation

The public component, independent mathematical consumers and graph regression aggregate
compiled successfully. Full default `lake build` passed with 10,134 jobs, including replayed
cached components. Its transitive audit checked 27,200 imported project declarations, allowing
only `propext`, `Classical.choice` and `Quot.sound`.

All 22 project Python regressions, generated wiring checks and the 38-row public comparison
workload passed. The fresh coverage reporter loaded and selected all 987 discovered project
source modules. Changed documentation links and whitespace checks also passed. Procedures remain in
[component validation](../../TensorLean/docs/Validation.md) and
[whole-project validation](../Validation.md).
