# Checked graph comparison and matching

TensorLean searches finite graph incidence and independently checks each accepted candidate.
It supports both executable label comparison and structural candidates whose generator-label
conditions are proved afterward. Public entry: `import TensorLean`.

## Candidate checking and label obligations

[`IsoShape`](../../Graph/Comparison/Basic.lean) stores bijections of all vertices and edge
identities, with proofs that they preserve every ordered input/output edge-port list and
both ordered external boundaries. Isolated vertices and parallel edges are included.
It carries no label-equality assertion.

`LabelsRelated r` states the chosen relation on the labels of every matched edge. `labelPairs`
is a finite multiset of these obligations, retaining parallel-edge multiplicity without
choosing an order or requiring decidable equality on labels. `labelsRelated_iff` identifies
the two presentations. Once the obligations hold, `toRelIsomorphic` gives the T3 relation;
interpretation-compatible labels give pointwise tensor equality through `toTensor_eq`.
Exact label equality gives an ordinary `Iso` through `toIso`; existing `Iso` witnesses have
the reverse `toShape` bridge.

[`checkIsoShape`](../../Graph/Comparison/Check.lean) accepts supplied native `PEquiv` maps.
It checks totality in both directions before checking every incidence and boundary equation.
`checkIso` also checks all labels and returns an `Iso`. A partial, colliding or omitted map
cannot bypass these checks. The generic label path `checkLabels r test sound` checks a finite
Boolean test and requires only `test a b = true → r a b`. It does not require that the test
decide the entire intended relation or that the labels have executable semantic equality.

This separates two useful clients. `findIso` directly compares graphs with decidable exact
labels. `findIsoShape` returns finite structural data and label obligations for clients whose
labels contain parameters, including real or complex expressions. Those clients prove the
obligations before deriving graph or tensor equality.

## Search choices and acceptance

[`SearchOrder`](../../Graph/Comparison/Search.lean) supplies explicit vertex and edge lists
for each graph. `SearchOrder.fin` gives the ordinary indexed order; `ofEquivs` transports
explicit index equivalences to other carriers. Quotient clients may instead supply the
images of a finite representative list. This avoids extracting a chosen ordered list from
an unordered `Fintype`, which does not in general provide that executable choice.

The search first aligns the ordered boundaries, then chooses compatible edge pairs and
extends the same native partial vertex/edge bijections. Arity checks and position-by-position
port constraints reject inconsistent repeated vertices early. DFS explores one branch at a
time. Remaining vertices are paired greedily after the edge search; isomorphism search does
not enumerate every permutation of isolated vertices.

Orders are computational choices rather than trusted completeness certificates. Missing or
repeated edge entries can cause failure; final promotion and checking still range over the
entire finite carriers. `findIsoShapeBy*` uses the supplied Boolean label filter only to guide
shape search. The high-level [`findRelIsoBy*` and `findIso*`](../../Graph/Comparison.lean)
independently check all final label obligations before returning a proved result.

`SearchConfig.maxSteps` limits attempted edge pairings and completed-candidate checks.
`SearchReport` distinguishes the attempt count, completed-candidate count and budget
exhaustion. Boundary/cardinality rejection can occur before any counted attempt. This budget
does not measure elaboration, kernel reduction or total work inside one check.

`isoPartialTest_sound` proves acceptance implies exact graph isomorphism; its tensor corollary
holds even for raw domains with duplicates. For an accepted indexed comparison, a consumer
can use `isoPartialTest_sound g h {} accepted` to obtain `Isomorphic g h`.
There is no converse claim: false can result from a restrictive filter, order or budget,
and ambiguous negative searches can still require combinatorial exploration.

## Checked subgraph matches

[`EmbeddingShape`](../../Graph/Matching.lean) stores injective maps on every pattern vertex
and edge identity and checks every ordered edge-port list. The pattern and host may have
different external arities. `inputImages` and `outputImages` record the pattern boundary's
images as ordinary host vertices; they need not be host external ports.

This is a non-induced incidence embedding. The host may have additional edges incident to
the image, and an isolated pattern vertex may map to an incident host vertex. The separate
label obligations and their sound Boolean checking follow the isomorphism API. The universal
`selectedValue_eq` theorem identifies the product of the selected host edges with the pattern
product under supported valuation pullback. It does not equate the entire host tensor with
the pattern tensor.

[`findEmbedding*`](../../Graph/Matching/Search.lean) shares the bounded edge-search engine and
rechecks each returned embedding. `findEmbeddingShapesBy*` and `findEmbeddings*` return a
bounded list of distinct placements, comparing both vertex and edge images. Thus two parallel
host edges remain two possible occurrences. Collection restarts first-success search while
excluding prior placements; at most `maxMatches` searches run, each with its own `maxSteps`
budget. Greedy unused-vertex completion is retained, so this is not an enumeration-completeness
theorem for every possible vertex placement.

A successful match supplies incidence data for
[checked context rewriting](Rewriting.md). Context decomposition, dangling/interface conditions
and sound replacement require that separate whole-context and occurrence certificate.
TensorRocq's `graph_monos` is a heuristic candidate list without a
correctness theorem; its rewriting consumer also rechecks the complete reconstructed context.
The source's conservative isolated-count gate is replaced here by the stated checked
incidence-embedding contract.

## Evidence

Universal guarantees are the certificate construction and the semantic theorems linked above.
The independent [comparison](../../../Tests/TensorLean/Comparison.lean) and
[matching](../../../Tests/TensorLean/Matching.lean) consumers exercise positive and negative
checks, delayed labels, repeated ports, distinct occurrences and conservative budget failure.
[Validation](../Validation.md) owns executable workloads; measured runs belong in the dated
acceptance records. Finite benchmark outcomes do not establish search completeness.
