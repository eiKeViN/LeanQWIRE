# TensorLean T5 acceptance

This record covers typed APROPs, graph/tensor interpretation and checked partial graph-to-term
reconstruction against the [pinned source and package plan](2026-12-03-TensorLean-Plan.md).
It starts from published T4 commit `c9dab050829bb852a43153494b70294f387e2033`, whose tree
`7d3997ef230b17c5036e2efceb14df76355cb87a` matches local T4 checkpoint `6fd784d`.
Current guarantees live in the [APROP contract](../../TensorLean/docs/contracts/AProp.md);
the [source map](../../TensorLean/docs/SourceMap.md) owns responsibility correspondence.

## Delivered checkpoint

`AProp G n m` provides the seven source constructors with arity-indexed composition and
stacking. Generator labels retain independently chosen occurrence arities; the same label
can occur at different sizes, including zero. A native finite-equivalence permutation
constructor supports arbitrary wire permutations without choosing swap decompositions.
Label maps, casts, structural label relations and direct tensor interpretation are public.
The structural relation does not impose PROP equations or replace the later generated theory.

The graph interpretation uses actual disjoint sums and finite quotient gluing. A computational
`FiniteGraph` presentation retains carrier instances and explicit traversal lists, including
isolated vertices and closed quotient classes. The universal graph-to-direct-tensor theorem
covers every constructor and arbitrary boundaries, concluding supported equivalence under
duplicate-free selected-domain enumeration. Raw graph-isomorphism invariance remains pointwise
and permits duplicate-containing domains. Neither theorem silently assumes that the selected
domain exhausts the value carrier.

Source-order permutation decoding returns a native equivalence with an exact inverse/output
order certificate. It rejects wrong lengths, duplicate entries, out-of-range positions and
missing inputs. This is a deliberate adaptation of permissive source defaulting/clamping.
The source cycles `120`, `201` and `12043` are checked against the corresponding adjacent
swaps and block swap; the three- and five-wire inverse equations are also kernel-checked.

Graph-to-term reconstruction actually extracts ordered generators and bypass wires from the
supplied graph, without access to an original term. It greedily selects the first extractable
edge, consumes explicit fuel and finishes with a checked frontier permutation. The resulting
candidate is untrusted. A separate exact graph comparison returns a term together with an
`Iso` accounting for every vertex, edge, label, ordered port and boundary. Its public theorems
give graph preservation, raw graph-tensor equality and supported direct-tensor round trips.

Bare nonzero cups/caps, repeated frontiers and cycles can fail extraction. A graph containing
a closed isolated vertex can produce a false empty-wire candidate; the checker rejects it.
The actual quotient graph of a cup followed by a cap is tested separately. No reconstruction
completeness theorem is asserted, including for graphs arising from typed terms. Source
`GraphTerm.v` similarly treats reconstruction as a heuristic; quotation rechecks graph
isomorphism before trusting the result. Context rewriting remains T6.

## Consumer feedback and native reuse

Pinned Mathlib free monoidal syntax supplies coherence morphisms, rather than arbitrary-arity
generators and executable compact reconstruction. Rigid-category interfaces supply semantic
duality. TensorLean retains the raw source language and its bridges while reusing native
finite equivalences, partial equivalences, sums, quotients and the staged finite-generated
relation API. No second categorical hierarchy was introduced.

Independent consumers found a computational obstruction in the pinned derived core
`DecidableEq Sum`: positive component equality is eliminated by equality transport. Equal
quotient classes with different representatives therefore become stuck when tagged by a sum,
even though compiled execution succeeds. The named
[`Sum.decidableEq`](../../ForMathlib/Data/Sum/Basic.lean) avoids this transport using constructor
injectivity and `decidable_of_iff`. Presentation constructors select it explicitly; no competing
global instance is installed. Native product equality already uses a direct decision.
The [placement record](../../ForMathlib/docs/UpstreamPlacement.md#kernel-computable-sum-equality)
and nine graph-independent regressions cover this repair. Semantic bridges reconcile finite
and decision-instance choices by subsingleton equality, retaining their original premises.

The two public APROP/reconstruction suites contain 64 consumer examples. They cover arbitrary
labels and sizes, support/raw/empty distinctions, source permutations, actual serial and
parallel reconstruction, a mixed `2 → 3` graph and the source nullary-generator/bypass pattern.
Wrong labels, reversed serial wiring, final port swaps, omitted closed vertices, malformed
orders and restrictive fuel/budgets are exercised. Returned certificates close generic graph
and tensor theorems, rather than only Boolean assertions. These are source-review and Lean
results, not a checked Rocq-to-Lean translation. Direct label-map semantics is proved; no exact
dependent graph-map commuting lemma is claimed as a separately exported source theorem.

## Execution evidence and remaining scale limit

The unchanged [public workload script](../../scripts/tensorlean/BenchmarkReconstruction.lean)
passed all 45 phase/result assertions. Its exact
[CSV output](data/TensorLeanT5Reconstruction.csv) is retained. The run used existing imports
and caches on a host also performing whole-project validation:

| Family | Source/candidate nodes | Graph construction, ms | Raw candidate, ms | Checked reconstruction, ms |
| --- | ---: | ---: | ---: | ---: |
| Serial 2 edges | 5 / 3 | 2 | 1 | 2 |
| Serial 4 edges | 9 / 7 | 13 | 1 | 21 |
| Parallel 2 edges | 5 / 11 | 0 | 1 | 12 |
| Parallel 4 edges | 9 / 23 | 0 | 0 | 22,807 |
| Mixed arity, 3 edges | 9 / 15 | 122 | 2 | 3,464 |

Permutations of sizes 3, 5 and 8, the empty scalar and a nullary generator all passed.
Closed-loop false candidates, bare cups/caps, a directed cycle and zero fuel gave their
expected conservative failures. Checked timings include extraction, the candidate graph and
the complete exact isomorphism check. Zero milliseconds means below timer resolution.
These measurements do not include elaboration, kernel checking, cold builds or peak memory.

Development probes exposed repeated relation-table construction and unnecessary candidate
units. Quotient enumeration, equality and traversal deduplication now share a table. Identity
compositions, zero-wire identity factors and identity permutations are omitted from candidates;
the serial-two candidate shrank from 13 nodes to 3. A development checked run taking roughly
13 seconds became a small-millisecond case after these repairs. This is diagnostic evidence
across implementation changes, rather than an isolated controlled speedup experiment.

Deep nested quotient equality still recursively scans previous tables. A left-associated
eight-edge source graph exceeded 60 seconds during construction and the probe was stopped;
this is a performance observation, not a semantic rejection. `--extended` retains that case
after the default passing workloads. The expensive four-edge parallel case above also remains
visible. A proposed follow-up is a certified compact finite index for quotient classes, while
retaining native quotient carriers and semantic theorems. T5 does not claim scalable deep
reconstruction merely from T4's faster comparison of already indexed graphs.

## Validation

The final public implementation, 64 APROP/reconstruction consumers and nine independent
tagged-quotient consumers compiled. Full default `lake build` passed with 10,160 jobs. Its
transitive audit checked 27,474 imported project declarations, allowing only `propext`,
`Classical.choice` and `Quot.sound`. Generated audit wiring, 186 local documentation links
and whitespace checks passed.

The fresh coverage reporter loaded and selected all 1,000 discovered project source modules.
All 22 project Python regressions passed. All 45 public executable phase/result assertions
also passed; procedures remain in [component validation](../../TensorLean/docs/Validation.md)
and [whole-project validation](../Validation.md). No proof holes, new axioms, native proof
checking or raised resource budgets were introduced.
