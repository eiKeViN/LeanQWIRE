# TensorLean T6 acceptance

This record covers graph decomposition and checked rewriting against the
[pinned source and package plan](2026-12-03-TensorLean-Plan.md). PRs #28–#31 were merged into
`main` in order before T6. Main commit `59a97670abfc21118df6468508324fcf1f4ba452` has tree
`8246a116e592f43eab55f1db7c61419b70e01c7e`, identical to the verified T5 checkpoint.
Current guarantees live in [rewriting contracts](../../TensorLean/docs/contracts/Rewriting.md);
the [source map](../../TensorLean/docs/SourceMap.md) owns responsibility correspondence.

## Delivered checkpoint

Compact graph contexts expose an oppositely directed hole: a rule `i → j` fits a context
`n+j → m+i`. Plugging forms disjoint carriers and an actual finite quotient identifying every
ordered hole-boundary occurrence. Native quotient gluing retains every class, including
closed components. Repeated ports, shared input/output vertices and feedback are supported.
The universal graph interpretation theorem realizes this operation by tensor contraction
under a duplicate-free selected domain. Raw tensor plugging itself respects supported
equivalence without that premise.

Cut extraction removes exactly the selected edge identities and matched vertices that occur
at none of the pattern boundary positions. The native subtype context retains all other
vertices, including unmatched isolates. Its exact dangling guard checks all unmatched edge
ports and host external boundaries. No graph monogamy, boundary injectivity or input/output
disjointness is imposed. Matched internal isolates belong to the hole and are not duplicated.

The complete context is certified independently of extraction. Canonical partial maps are
built from the two inclusion maps, totalized and checked against all finite vertex and edge
identities, ordered ports and external boundaries. Explicit alignment checks tie the full
graph isomorphism to the requested occurrence. An automorphism exchanging equal-labelled
edges cannot silently substitute another occurrence.

Shape discovery leaves generator-label obligations unproved. Supplied interpretation-compatible
relations give the intended relational graph and tensor result without decidable label equality;
exact equality promotes to an ordinary `Iso`. A supplied local rule and the universal compact
plug congruence then prove supported equality of the entire host and its replacement. The
caller never supplies that final host conclusion as the advertised proof premise.

The typed helper reconstructs both the certified context and actual replacement graph.
Its result carries all three certificates, and its universal theorem consumes a direct
tensor rule. A second theorem identifies the returned term with its reconstructed context
filled by the replacement. Failure returns `none`; no arbitrary generator is substituted.
Caller-proposed compact terms can pass the same complete reconstruction checker when the
automatic frontier extractor fails. Optional explicit fuel is preserved, with `some 0`
distinguished from the default graph edge count.

## Source adaptations and independent review

Source predecessor traversal, selected/before/remaining edge regions, interface cutsets and
bypass wires are retained as executable graph proposals. Native `Relation.TransGen` gives
path soundness; partition and isolate-retention lemmas describe the data. The directed
`before ; (identity k ⊗ hole) ; after` syntax has raw tensor congruence. Checked reconstruction
of each source surround is available through `SandwichReconstruction`, while whole-host
and occurrence correctness remain separate certificates.

The source's unsafe literal reconstruction theorem is adapted to independent complete
reassembly checking. Generic compact contexts additionally permit feedback/nonconvex cuts
whose contacts are all exposed on the pattern boundary. This does not imply that every
source sandwich candidate or every automatic term reconstruction succeeds.

Source review distinguished substantive theorems from apparent assurance. The source
`graph_to_term_correctness` lemma assumes its own conclusion; `graph_to_term'` falls back to
an arbitrary generator. `term_rewrite_helper_correctness` discards the helper equation and
requires a separate whole-context relation. Those are not imported as evidence. The apparent
admitted decomposition experiments are commented out; no active admission was treated as a
theorem. The operational constructions do not claim categorical pushout universal properties.
Graph isomorphism, supplied generator relations, direct tensor equality and the later free
theory congruence remain distinct.

Native reuse inspection included Mathlib `Logic/Equiv/{Sum,Set}`, `Order/Setoid/Basic`, finite
subtype products and `CategoryTheory/Limits/Types/Pushouts`. Existing native subtypes,
equivalences, transitive closure and the staged finite-generated quotient already supply
the needed mathematics. No generic foundation or categorical DPO hierarchy was added.
The component retains its chosen incidence representation, cut discovery and certificates.

Independent source/semantic review found no missing local rule, whole-host check or selected
occurrence connection. An external kernel consumer additionally selected edges `[0,2]` in
a three-edge chain, accepted the valid nonconvex context, proved those exact edge images and
used the certificate for universal raw original-graph preservation.

## Public consumers and execution evidence

The [public regression suite](../../Tests/TensorLean/Rewriting.lean) contains 40 examples.
It exercises the source pattern `(H ⊗ identity); swap; (identity ⊗ H)` with the two `H` boxes
matched across syntax constructors. A concrete Boolean bitflip interpretation proves
`H;H = identity` by four kernel cases; the accepted rewrite and checked swap reconstruction
then prove the closed crossing equation. This is a concrete involution consumer, not the
later T9 quantum Hadamard instantiation.

Other consumers cover two sequential applications, distinct occurrence choices, rejection of
an unrelated full-graph automorphism, relation-labelled shapes, source predecessor/bypass
surrounds, internal dangling rejection, valid nonconvex cuts, repeated/shared boundaries,
isolates, empty graphs, nullary generators and retained closed classes. A raw duplicate-domain
example distinguishes the actual closed graph value `2` from the raw tensor contraction value
`16`, demonstrating the need for the graph-gluing bridge's well-formedness premise.

The [public workload script](../../scripts/tensorlean/BenchmarkRewriting.lean) passed all
99 phase/result assertions; exact [CSV output](data/TensorLeanT6Rewriting.csv) is retained.
Measurements used existing imports/caches with other validation work on the host:

| Family | Incidence match, ms | Complete supplied-occurrence context check, ms | Selected-occurrence pipeline, ms |
| --- | ---: | ---: | ---: |
| Indexed serial 2 edges | 1 | 4 | 2 |
| Indexed serial 4 edges | 0 | 3 | 4 |
| Indexed serial 8 edges | 0 | 13 | 14 |
| Valid nonconvex selected edges `[0,2]` | See CSV | 9 | See CSV |

The actual crossed source term took 4 ms to construct its graph, 1 ms to match, 1 ms to cut,
36 ms for complete supplied-occurrence checking, 11 ms to build the replacement, 1 ms to
reconstruct the context and 13 ms to reconstruct the result. The full typed helper took
56 ms. Each phase is measured directly; no timing is obtained by subtraction.

Occurrence rows assert the selected host edge positions, not merely `isSome`. An actual
quotient cup/cap loop retains one closed class. Automatic reconstruction of a context with
a retained scalar can fail; supplied `swap ⊗ loop` and `identity ⊗ loop` terms passed the
same complete checker in 1 ms. No closed component is discarded to make reconstruction pass.

Indexed scale rows start from explicit finite host graphs and do not benchmark deep source
construction. They do not establish a speedup for T5's slow left-associated source family.
Timings include forced results, carrier counts and assertions; zero means below timer
resolution. They do not measure elaboration, kernel checking, cold builds, peak memory or
matching completeness. The default step budget limits matching attempts, not total work in
one quotient or checker operation. Local graph bundles and replacement graphs are shared to
avoid repeating table construction.

## Validation

Full default `lake build` passed with 10,174 jobs. Its transitive audit checked 27,798 imported
project declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`.
The public component and 40 new consumers compiled; the retained 99-row executable workload
passed. Generated wiring, local documentation paths/anchors and whitespace checks passed.
The fresh reporter loaded and selected all 1,007 discovered project source modules; all
22 project Python regressions passed. Procedures remain in
[component validation](../../TensorLean/docs/Validation.md) and
[whole-project validation](../Validation.md). No proof holes, new axioms, native proof
checking or raised resource budgets were introduced.
