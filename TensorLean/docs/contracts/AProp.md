# Typed APROP diagrams and checked reconstruction

This contract covers raw typed diagrams, their direct tensor and finite-graph interpretations,
checked source-order permutations, and partial graph-to-term reconstruction. The public entry
is `import TensorLean`. The [source map](../SourceMap.md) owns upstream correspondence and
[validation](../Validation.md) owns execution procedures.

## Raw typed syntax and direct interpretation

[`AProp G n m`](../../AProp/Syntax.lean) has input and output sizes in its type. Its source
constructors are `identity`, `swap`, `cup`, `cap`, `compose`, `stack` and `generator`.
Composition connects equal intermediate sizes and reads left to right. Stacking puts the
left term's ports before the right term's ports. A swap exchanges complete ordered blocks;
cups and caps correlate two equally sized blocks in the same within-block order.

The label carrier is an arbitrary `G : Type u`, rather than an arity-indexed signature.
`AProp.generator label n m` chooses its arities at each occurrence: the same label may occur
at unrelated input and output sizes, including zero. Constructing, relabelling and interpreting
terms requires no decidable equality on labels, so labels may include mathematical parameters.
The native `permutation` extension is described below.

[`AProp.mapLabels`](../../AProp/Syntax.lean) preserves every constructor and boundary size.
`mapLabels_id` and `mapLabels_comp` give its functorial equations. `AProp.cast` transports
boundary sizes along equalities; `mapLabels_cast` and `size_cast` expose its interaction with
relabelling and the syntax-node count `size`. A cast supplies no diagram equation beyond the
given equality of sizes.

[`AProp.Related r`](../../AProp/Syntax.lean) relates corresponding labels in terms with the
same constructor structure and structural data. It has reflexivity and reversal results
when the label relation permits them. It does not identify differently associated composites,
remove identity constructors, impose compact equations, or construct a PROP quotient. A term's
syntax equality, this structural relation, graph isomorphism and tensor semantic equality are
distinct relations.

[`AProp.eval`](../../AProp/Semantics.lean) takes an explicit selected domain `d : Domain A`
and label interpretation `I : G → List A → List A → R`. It requires `[DecidableEq A]` and
`[Semiring R]`. A generator supplies its ordered input and output values as `List.ofFn`
lists; list lengths therefore record the occurrence's chosen arities. Every structural
constructor reuses the corresponding native tensor operation. The `eval_*` constructor lemmas,
`eval_mapLabels` and `eval_cast` provide the public computation and transport equations.

Direct evaluation is defined for raw domains, including empty lists and repeated values.
Sequential contraction counts repeated intermediate assignments repeatedly. In particular,
two one-wire identities composed over `[a, a]` have value `2` at the selected boundary in
natural-number scalars. A zero-wire intermediate register still has one empty assignment,
even when the selected domain is empty.

[`AProp.SemanticEq`](../../AProp/Semantics.lean) is exactly `Tensor.EqOn d` of the two direct
interpretations: it observes only supported external boundary assignments. It has reflexivity,
symmetry and transitivity. `Related.eval_eqOn` proves semantic preservation when related labels
have equal interpretations on lists whose elements are supported by `d`. That theorem needs
no duplicate-free enumeration or completeness of the selected domain in `A`.

## Native permutations and checked source output order

`AProp.permutation (e : Fin n ≃ Fin m)` is a native extension to the seven source constructors.
It retains an explicit port equivalence without selecting a decomposition into swaps. It
supports arbitrary wire permutations in reconstruction and has direct tensor and finite-graph
interpretations alongside the original constructors. It is still a raw constructor, so a
permutation and a composite of swaps remain different syntax terms.

The equivalence runs from input positions to output positions. Source permutation lists use
the opposite reading convention: each output lists the input position it reads. Thus
`[1, 2, 0]` sends output values to inputs `1`, `2`, `0`, and describes the inverse of the native
equivalence. This orientation matters for a three-cycle, whose inverse is different.

[`decodePermutation`](../../AProp/Permutation.lean) checks a list against a requested size and
returns an equivalence with the certificate
`List.ofFn (fun j => (e.symm j).val) = order`. It checks length, bounds, compatible pair
insertion and totality using native partial equivalences, then verifies the exact supplied
order. Malformed lists receive no repaired or default ordering.

The same module supplies the following public guarantees:

| Interface | Guaranteed result |
| --- | --- |
| `decodePermutation_eq_some_order` | An accepted equivalence retains the exact source output order. |
| `decodePermutation_eq_some_valid` | An accepted list has the requested length, has no duplicates and contains exactly the in-range positions. |
| `decodePermutation_eq_none_of_length_ne`, `decodePermutation_eq_none_of_not_nodup`, `decodePermutation_eq_none_of_mem_ge`, `decodePermutation_eq_none_of_missing` | Wrong lengths, repeats, out-of-range entries and omitted positions are rejected. |
| `permutationOfList` and `permutationOfList_eq_some_iff` | Raw permutation syntax is returned only through a successful certified decode. |
| `eval_permutation_outputOrder` and `eval_permutationOfList` | The output boundary is `v ∘ e.symm`; the tensor is `1` for that ordered assignment and `0` otherwise. |

The empty order at size zero is valid. These are permutation decoding and semantic guarantees,
not a theorem that every valid list is accepted or a generic equation solver for swap terms.

## Finite graph interpretation and its semantic premise

[`FiniteGraph G n m`](../../Graph/Presentation.lean) bundles chosen finite vertex and edge
carriers, their finite and decidable-equality structures, the incidence graph, and explicit
vertex/edge traversal lists. `FiniteGraph.ofGraph` accepts independently supplied incidence
data and traversal choices. Traversal lists guide executable search; they are not proof fields
asserting complete or duplicate-free enumeration. Malformed choices can cause conservative
search failure, while acceptance remains separately checked.

[`AProp.toGraph`](../../AProp/Graph.lean) computes such a presentation for every typed term.
Its constructor equations are exposed as `toGraph_*` lemmas. Primitive graphs retain ordered
ports, distinct generator-edge identities and all vertices. Stacking separates vertex and
edge namespaces with sum carriers. Sequential composition separates the carriers and then
uses the actual finite quotient identifying each left output vertex with the corresponding
right input vertex. It does not merely append equality constraints to a retained disjoint
carrier. The chosen vertex traversal maps representative images to quotient classes and
removes repeated classes; the edge traversal preserves both components' edge identities.

The entire vertex carrier belongs to the graph, including isolated vertices and quotient
classes that become closed after gluing. Graph interpretation sums assignments to all of
those vertices, including boundary vertices. An isolated vertex contributes the raw domain
length. Direct interpretation instead supplies external boundary values directly and sums
only the intermediate registers introduced by syntax composition.

Consequently, the universal bridge
[`AProp.toGraph_toTensor`](../../AProp/GraphSemantics.lean) requires `[CommSemiring R]`,
`[DecidableEq A]` and `hd : d.WellFormed`, and concludes
`Tensor.EqOn d (t.toGraph.toTensor d I) (AProp.eval d I t)`. `WellFormed` means duplicate-free
enumeration; it does not require that the selected values exhaust `A`. The theorem applies to
arbitrary labels, boundary sizes and terms, including cups, caps and closed components.

Both qualifications are observable. On the raw domain `[a, a]`, the one-wire identity graph
has value `2` at boundary `(a, a)`, while direct identity has value `1`. On `[a]`, the graph
identity is zero at an external value outside the selected support, whereas direct identity
can be `1` there. Neither unrestricted function equality nor removal of `WellFormed` is the
graph-to-direct interpretation contract.

This does not weaken raw graph isomorphism preservation.
[`Hypergraph.Iso.toTensor_eq`](../../Graph/Semantics.lean) proves pointwise equality of graph
tensors for any raw domain, including duplicate-containing or empty domains. Its certificate
bijects all vertices and edge identities and preserves labels, ordered incidence and
boundaries. This graph-to-graph theorem needs no `WellFormed` premise.

## Partial candidates and independent acceptance

[`reconstructCandidate`](../../AProp/Reconstruct.lean) proposes syntax from a finite graph.
`Reconstruction.fromFrontier` starts with the ordered graph inputs and repeatedly selects the
first remaining edge whose input ports can be exposed by a frontier permutation. It stacks
that generator with identities on bypass wires, updates the frontier to the edge outputs
followed by the bypass wires, and continues. The terminal no-edge case proposes a permutation
between the current frontier and the graph outputs. `Reconstruction.permutationBetween`
matches equal vertex names using first matches and checks that this proposal is a total
partial equivalence.

Extraction is greedy: it does not backtrack over edge orders. Each selected edge consumes one
unit of fuel, with the default fuel equal to the supplied edge-order length. Unsupported graph
shapes, repeated frontier names, incomplete traversal data or insufficient fuel may return
`none`. There is no general reconstruction completeness theorem, including for graphs already
known to arise from APROP terms.

Candidate construction omits sequential identity units, zero-wire identity stack factors and
identity permutations. This avoids needless quotient nesting when the candidate is translated
back to a graph. These are optimizations of a proposal; acceptance still uses the same complete
graph check. Computed size equalities supply the candidate's boundary transports.

A raw `some t` is only a proposal. In particular, the no-edge case examines the two boundary
frontiers, so it can propose an empty wire term for a graph containing an isolated closed
vertex. The actual quotient graph of `compose (cup 1) (cap 1)` also retains such a vertex.
Dropping it would drop a dimension factor, even though there are no generator edges or
external ports to expose the mistake during extraction.

[`checkReconstruction`](../../AProp/Checked.lean) takes any candidate, independently of its
origin, and invokes the checked graph-isomorphism search against the entire original graph.
With `[DecidableEq G]`, success returns `Reconstruction p`, containing both a typed `term` and
`iso : Hypergraph.Iso p.graph term.toGraph.graph`. The check accounts for every vertex,
including isolates, every edge identity and exact label, all ordered edge ports and both
boundaries. The false empty-permutation candidates above are therefore rejected. Search
orders and `Hypergraph.Comparison.SearchConfig` affect discovery, not the content of a returned witness.
The [comparison contract](Comparison.md) owns the checker and bounded-search guarantees.

`reconstruct` runs candidate extraction and then this independent check. Failure at either
stage returns `none` and establishes no nonexistence result. A restrictive comparison budget
can reject a good candidate. Conversely, a caller may supply a candidate directly to
`checkReconstruction`; acceptance does not trust the frontier algorithm.

[`Reconstruction`](../../AProp/Checked.lean) exposes the resulting guarantees in three layers:

| Declaration | Premise and conclusion |
| --- | --- |
| `Reconstruction.isomorphic` | Every result contains an exact-label graph-isomorphism witness. No domain is involved. |
| `Reconstruction.graph_toTensor_eq` | The candidate graph and original graph have pointwise equal tensors for any raw domain; no `WellFormed` premise is needed. |
| `Reconstruction.toTensor_eqOn` | On a well-formed selected domain, the original graph and returned term's direct interpretation agree on supported boundaries. |
| `Reconstruction.roundTrip_semanticEq` | A checked reconstruction of a term's graph preserves that original term's direct interpretation under the same well-formed-domain premise. |

The certificate structure itself does not require decidable label equality. That requirement
belongs to the current exact-label executable acceptance interfaces, rather than to raw syntax
or either interpretation.

## Current limits and later packages

The full typed language and its graph/tensor bridges include compact structure. The current
frontier extractor is narrower: bare nonempty cups and caps fail its terminal bijection, and
a closed directed cycle with no available input frontier has no first edge to select. Closed
vertices can yield the raw false candidates described above. Fuel is not a remedy for these
structural limitations. Independent checking protects returned results; it does not turn the
extractor into a complete compact-diagram reconstruction algorithm.

Graph presentation construction shares one generated-relation table across quotient enumeration,
equality and traversal deduplication. Deeply nested quotient equality still performs recursive
table lookups. Small graph size alone therefore does not imply cheap reconstruction; the
retained workloads measure this separately from search and from proof checking.

The subsequent packages in the [implementation plan](../../../docs/history/2026-12-03-TensorLean-Plan.md)
retain separate responsibilities:

- T6 owns context decomposition, interface and dangling conditions, replacement, and semantic
  preservation of rewriting in an independently reconstructed context. A checked term or
  subgraph occurrence alone does not provide those conditions.
- T7 owns abstract rule theories, generated diagram relations and sound concrete instantiation.
  The current structural `AProp.Related` is not that generated relation or a PROP quotient.
- T8 owns reification/quotation, generic client adapters, equation solving, cleanup and rule
  application by direction and occurrence. Current permutation decoding and reconstruction
  supply checked building blocks, rather than those tactics or a generic rewriting procedure.

## Evidence

The interpretation and certificate guarantees above are universal Lean theorems. Independent
public consumers in [AProp](../../../Tests/TensorLean/AProp.lean) and
[Reconstruction](../../../Tests/TensorLean/Reconstruction.lean) distinguish arbitrary occurrence
arities, ordered swaps and source permutation cycles, raw multiplicity, support restrictions,
compact structure, greedy extraction and failed candidates. Those finite examples exercise
the public interfaces; they do not establish reconstruction or search completeness. The
[regression coverage index](../../../Tests/TensorLean/docs/Coverage.md) owns the test inventory.
