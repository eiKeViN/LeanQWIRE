# Graph contexts and checked rewriting

This contract covers occurrence-specific graph cuts, compact plugging, source-style
decomposition candidates and checked typed rewrites. The public entry is `import TensorLean`.
The [source map](../SourceMap.md) owns responsibility correspondence;
[validation](../Validation.md) owns commands and measured evidence.

## Compact contexts and actual gluing

[`GraphContext G n m i j`](../../Graph/Context.lean) abbreviates a finite graph with an
oppositely directed hole interface:

| Graph | Inputs | Outputs |
| --- | --- | --- |
| Hole | `i` | `j` |
| Context | `n + j` | `m + i` |
| Plugged graph | `n` | `m` |

The trailing context inputs receive the hole outputs; its trailing outputs feed the hole
inputs. `GraphContext.plug` separates the two vertex and edge namespaces, reorders the
closing boundary blocks and identifies every corresponding ordered occurrence using the
existing finite-generated quotient. It retains all quotient classes, including isolated
and closed components. Repeated ports, repeated boundaries, shared input/output vertices
and feedback through the hole are allowed. No graph monogamy condition is imposed.

`contextVertex` and `holeVertex` map the original vertices into the quotient; these maps need
not be injective. `contextEdge` and `holeEdge` retain independent edge identities in the two
sum branches. The public boundary and incidence lemmas describe the actual gluing maps.
This is an operational quotient construction, not a claimed categorical pushout universal
property. An accepted occurrence still satisfies the injective embedding contract inherited
from [comparison and matching](Comparison.md).

`Tensor.plug` in the same module contracts both hole interfaces against the selected-domain
enumeration. `Tensor.plug_congr` respects supported equality even for raw domains with
duplicates. `GraphContext.toTensor_plug` identifies actual graph gluing with this tensor
contraction under `Domain.WellFormed`; `GraphContext.plug_congr` consequently transports a
supported graph rule into any compact graph context under the same premise. These graph
theorems use `[DecidableEq A]` and `[CommSemiring R]`; the tensor congruence only needs a
semiring. `WellFormed` means duplicate-free enumeration, not completeness in `A`.

The distinction is material: graph interpretation counts boundary vertices while direct
tensor contraction supplies boundary values. Raw graph-semantic equality alone need not
remain equal after quotient gluing. Exact graph isomorphism and interpretation-compatible
label relations continue to preserve raw graph tensors without `WellFormed`.

## Cutting a selected occurrence

[`EmbeddingShape.cut?`](../../Graph/Rewrite/Cut.lean) starts with a checked incidence embedding
of the pattern into its host. Matching is independent of the original syntax tree; the
selected edges can cross stacking, composition and permutation constructors.

The context keeps exactly the host edge identities outside the matched edge image. It removes
matched internal vertices: a pattern vertex is internal precisely when it occurs at none of
the pattern's input or output positions. Every other host vertex remains, including unmatched
isolates. A matched internal isolate belongs to the hole rather than being duplicated in the
context. Ordered images of the hole outputs and inputs become the extra context boundaries.

The finite `Dangling` guard checks that unmatched edge ports and external host boundaries
never use a removed matched interior. Additional incidence at an exposed pattern boundary is
permitted. `cut?_isSome` proves that this guard exactly characterizes cut extraction success;
it assumes neither injective boundary maps nor disjoint input/output images.

The shared [`FiniteGraph.restrict?`](../../Graph/Rewrite/Restrict.lean) checks port and boundary
closure before constructing a graph on native vertex/edge subtypes. Its inclusion maps retain
labels and every ordered incidence occurrence. Traversal lists are filtered from the host's
chosen order; they guide computation and are not trusted completeness proofs.

A cut is still candidate data. Its guard and edge partition do not by themselves establish
that plugging the pattern reconstructs the entire host.

## Whole-context and occurrence certificates

[`GraphRewrite.checkContextShapeAt`](../../Graph/Rewriting.lean) proposes canonical partial
maps from the context inclusions and the selected pattern embedding. The independent checker
then verifies total bijectivity, every edge identity and ordered port list, and both external
boundaries against the entire finite carriers. It also rechecks `Aligned`: the resulting
vertex and edge bijections send every hole element to that particular occurrence's image.
An isomorphism realizing some other occurrence is insufficient.

| Interface | Acceptance guarantee |
| --- | --- |
| `decomposeShapeAt`, `decomposeShapeBy` | A `Shape` containing the whole-context incidence/boundary certificate and selected-occurrence alignment. Generator labels remain obligations. |
| `Shape.toDecomposition`, `Shape.checkLabels` | Exact label proofs promote the checked shape to a `Decomposition` with an actual `Iso`. Only the executable exact-label path requires `[DecidableEq G]`. |
| `decomposeAt`, `decompose` | Checked exact-label decomposition of a specified embedding or a bounded selected occurrence. |
| `Decomposition.replace` | Actual quotient plugging of the replacement into the same certified context. |

`Shape.relIsomorphic` preserves a supplied generator relation, and `Shape.original_toTensor`
requires its interpretation compatibility on supported port lists. Thus delayed mathematical
parameters need no executable equality. `Shape.replace_semanticEq` combines those local label
obligations with a proved local rule. It does not redefine the relation as exact label equality.

For exact decompositions, `Decomposition.original_toTensor` proves raw pointwise equality
between the host and its certified original plug. `Decomposition.replace_semanticEq` requires
a supported rule between the two open graph tensors and a well-formed selected domain, then
proves supported equality between the whole host and the replacement graph. The host relation
comes from the checked `Iso`; the caller is not asked to assume that final semantic conclusion.

Occurrence numbering follows the bounded distinct placements produced by matching. Missing
occurrences, restrictive search budgets, incomplete traversal lists or rejected cuts can
return `none`. No rejection, extraction-completeness or equivalence-decision claim follows.

## Source predecessor regions and bypass wires

[`Hypergraph.Decomposition`](../../Graph/Rewrite/Decomposition.lean) retains the source's
directed sandwich proposal. A bounded predecessor traversal divides edge identities into
selected, before and remaining regions. Returned predecessors have native
`Relation.TransGen` dependency paths. The regions are disjoint and cover the supplied host
edge traversal; this is separate from a reachability-completeness theorem.

`analyze` records the source input/output cutsets and the bypass vertices connecting both
surrounding regions outside the selected edge region. Host isolates are retained in
the right region. `sandwichCandidate` constructs checked restrictions with boundaries
`before : n → k+i` and `after : k+j → m`, retaining every supplied mapped pattern boundary
occurrence. The cutset and partition theorems describe this data, not a whole-host certificate.

[`AProp.SandwichContext`](../../AProp/Rewriting.lean) plugs syntax as
`before ; (identity k ⊗ hole) ; after`. Its direct tensor congruence works even on raw domains.
This directed source subfamily is narrower than the compact context API above; neither the
candidate regions nor this congruence proves that a proposed sandwich is the target graph.
`checkSandwich` and `reconstructSandwich` return a `SandwichReconstruction` certifying both
individual surrounding graphs. Those two local certificates still supply no whole-host or
occurrence relation; that remains the independent decomposition certificate's responsibility.

The source helper likewise requires an independent complete-context relation. Its
`graph_to_term_correctness` lemma takes its own conclusion as a premise, and its fallback
`graph_to_term'` inserts an arbitrary generator after failed reconstruction. Those behaviors
are not used as correctness evidence here; failed checked reconstruction returns `none`.

## Typed rewriting and its premises

[`AProp.rewrite`](../../AProp/Rewriting.lean) selects and certifies a graph occurrence, then
reconstructs both the extracted context and the actual replacement graph. `RewriteResult`
contains all three certificates: the original whole-host decomposition, a checked context
reconstruction and a checked result reconstruction. The replacement term is not assumed to
be a syntax-subtree update.

`checkRewrite` accepts caller-proposed context/result terms through the same complete graph
checks; `reconstructRewrite` uses the partial frontier extractor. Both remain conservative
when compact structure, repeated frontiers, cycles or closed components obstruct that extractor.
There is no automatic reconstruction completeness guarantee.

`RewriteResult.plug_semanticEq` relates the returned term to the reconstructed context filled
with the replacement. `RewriteResult.semanticEq` additionally consumes the direct supported
rule and concludes direct supported equality of the original and returned terms. Its
`WellFormed` premise discharges the T5 graph/direct bridges as well as graph gluing.
These semantic theorems themselves require no decidable equality on generator labels.

Structural graph equivalence, label relations, direct tensor equality and the
[generated scalar-theory relation](Theory.md) remain distinct. The theory's quotient model
transports abstract rules through these same checked rewrite certificates.
[Automation and reflective adapters](Automation.md) add quotation and tactic control while
retaining the caller's chosen relation. Finding a graph occurrence does not prove its local rule.

The public [rewriting consumers](../../../Tests/TensorLean/Rewriting.lean) exercise these
interfaces and their failure distinctions. Universal guarantees come from the linked Lean
theorems; finite examples and workload timings establish neither matching completeness nor a
categorical DPO theorem.
