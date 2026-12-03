# TensorLean implementation plan

This plan records the source inspection, initial scope and work-package estimates made on
2026-12-03. TensorLean will be a component of the existing LeanQWIRE repository, with
implementation under `TensorLean/`, public entry `import TensorLean`, and regressions under
`Tests/TensorLean/`. The repository remains LeanQWIRE. Implementation has not started in
this planning record.

## Source and baseline

- Source: [inQWIRE/TensorRocq](https://github.com/inQWIRE/TensorRocq), pinned to
  [`b572f6f8d1d3551def05527692177806fb48317b`](https://github.com/inQWIRE/TensorRocq/tree/b572f6f8d1d3551def05527692177806fb48317b).
- LeanQWIRE baseline:
  [`e3f27e71b8643703d654773b31eeb980db9e10b4`](https://github.com/eiKeViN/LeanQWIRE/tree/e3f27e71b8643703d654773b31eeb980db9e10b4),
  after ViCAR C8 acceptance.
- Reuse follows the pinned dependency versions in the baseline manifest, the
  [Lean code-quality guide](../LeanCodeQuality.md),
  [foundation placement](../FoundationPlacement.md), and
  [documentation standard](../Documentation.md).

Counts below are physical lines, including comments and blank lines, from a local checkout
of the pinned source. Proof endings include `Qed` and `Defined`; they are inventory data,
not a measure of distinct theorem statements or proof difficulty.

| Source group | Rocq files | Physical lines | Proof endings | Responsibility |
| --- | ---: | ---: | ---: | --- |
| `theories/Auxillary/` | 4 | 8,674 | 643 | Finite maps/sets, lists, vectors, positive identifiers and relations |
| `theories/Tensors/` | 15 | 13,831 | 555 | Scalar algebra, selected finite summation, tensors and tensor-expression syntax/semantics |
| `theories/Hypergraphs/` | 12 | 9,793 | 444 | Directed labelled hypergraphs, interfaces, operations, semantics and isomorphism testing |
| `theories/Props/` | 5 | 2,844 | 117 | Typed APROP syntax, free theories and interpretations |
| `theories/Translation/` | 6 | 4,782 | 216 | Quotation, graph/term conversion, graph decomposition and rewriting |
| `Examples/` | 10 | 3,610 | 258 | Frobenius, Hopf, Boolean, Clifford+T, abstract ZX, VyZX and support bridges |
| **Total** | **52** | **43,534** | **2,233** | |

The library itself has 42 files and 39,924 lines. Removing auxiliary infrastructure from
the total leaves 34,860 lines across the main domain development and examples. Much of the
auxiliary material is a reuse opportunity; this does not imply a proportional reduction
in the graph algorithms and their semantic proofs.

## Scope and implementation decisions

The initial goal is to cover the active source responsibilities: generic tensor semantics,
tensor expressions and normalization, typed diagrams, boundary hypergraphs, checked graph
comparison, context decomposition/replacement, abstract rule signatures, concrete semantic
interpretations, proof-producing tactics, and all six example families. Existing results
may discharge a responsibility through a proved bridge. Source correspondence will record
that reuse rather than reproduce every source helper or proof script.

The most important semantic distinctions identified during inspection are:

1. **Summation uses selected data.** Source `Summable` stores a finite list; it does not
   require the entire type to be finite or the list to enumerate all values. `WFSummable`
   adds duplicate-freedom. Tensor equivalence is restricted to supported boundary values.
   The Lean design must preserve these domains. A full `Fintype` specialization is useful,
   but cannot replace the generic contract. T1 will settle the native list/finite-set
   representation and the status of duplicate-containing raw enumerations.
2. **Structural and semantic equality differ.** Literal graph equality, renaming/isomorphism,
   generator equivalence, abstract theory equality and tensor equality have different
   contracts. In particular, isolated vertices, closed loops, repeated ports and scalar
   factors cannot be discarded by a structural normalization.
3. **The graph test is one-sided.** The exported
   `graph_iso_partial_test_correct` proves that acceptance implies the intended graph
   equivalence. It does not assert that every rejected pair is inequivalent. The first
   Lean tactic contract will preserve that distinction; coverage of the source examples
   is a separate acceptance obligation.
4. **Candidate generation can remain heuristic.** The source `graph_to_term` is partial,
   and rewriting rechecks reconstructed contexts with the proved isomorphism test. The
   Lean implementation can use candidate search plus a sound checker. A total or complete
   graph-to-term algorithm is not needed to justify a successful checked rewrite.
5. **Source DPO names describe operational constructions.** `DoublePushout` and its variants
   build decomposed contexts and replacements. T6 will preserve the actual constructions,
   premises and semantic conclusions. A general categorical pushout universal property
   would be an additional result, not something established by retaining that name.
6. **Concrete integrations need reflection.** The source `APROPlike` interface includes the
   implication from equality of interpreted tensors to the client's chosen relation.
   Merely preserving composition/tensor is insufficient to close client goals. VyZX's
   source adapter uses exact equality (`proportional_by_1`); projective examples additionally
   use explicit scalar arguments. The Lean adapter must retain these distinctions.

Native reuse candidates inspected in the pinned dependencies include Mathlib's `CommSemiring`,
finite sums/products, `Fin`/vectors, polynomial evaluation, `MvPolynomial` and `RingCon`.
They should replace suitable source algebra, free-semiring and congruence infrastructure.
The exact representation and bridges remain T1/T7 design work.

The pinned Mathlib `Hypergraph` is undirected, uses unordered sets as edges and excludes
repeated edges. TensorRocq needs labelled directed hyperedges, ordered input/output ports,
edge identities and boundary data. Its computational representation therefore needs its
own component implementation, built on existing finite structures.

ViCAR's categorical interfaces, native matrix interpretation, explicit tensor selection
and existing VyZX exact/projective models are reuse candidates at the adapter boundary.
Its coherence and foliation tactics do not supply TensorRocq's graph matching and context
replacement engine. TensorLean core will not depend on VyZX or ViCAR. Adapter modules may
import them; existing components will not acquire a reverse dependency as part of this port.
Public core and adapter imports should be separately usable.

## Work packages and acceptance

A round below means one focused implementation, repair and validation cycle of roughly the
size of an ordinary package in the previous ports. It is not a fixed number of hours, tokens,
or conversation turns. Each package has an acceptance checkpoint against its completed
dependencies; a large package may need more than one round before that checkpoint.

| Package | Scope and source correspondence | Concrete acceptance checkpoint | Estimated rounds |
| --- | --- | --- | ---: |
| **T1: Native foundations and tensor semantics** | Package wiring; selected summation; scalar relations/quotients; tensor operations, permutations, cups, caps and contraction. Sources: `Auxillary/*` as needed, `Tensors/Algebra/*`, `Tensors/Summable/*`, `Tensors/Tensor/*`. | Public tensor API with operation/congruence laws and finite-matrix bridges; non-full support and empty support examples; loop/scalar and boundary-order examples. Record native reuse and representation choices. | 1 |
| **T2: Tensor-expression language and semantics** | Bound/free variables, renaming, substitution, scope/well-formedness, flattening to tensor lists, delta simplification and semantic preservation. Sources: `Tensors/Syntax/*`; graph-specific bridge work belongs to T3. | Universal preservation lemmas for the selected transformations, not just evaluations of examples; tests distinguish bound/free variables, capture, shared indices and scalar loops. | 2 |
| **T3: Boundary hypergraphs and interpretation** | Directed labelled multihypergraphs, ordered interfaces, renaming, disjoint union, stacking, composition, loops, morphisms, equivalences and expression/tensor interpretation. Sources: `Hypergraphs/HyperGraph/*`, `Hypergraphs/CospanHyperGraph/*`, `Tensors/Syntax/Cospans.v`. | Operations preserve the chosen well-formedness conditions and interpretation; invariance under the intended renamings; tests for repeated ports, parallel edges, isolated vertices and closed components. | 2 |
| **T4: Checked graph comparison and matching** | Partial bijections, isomorphism candidate enumeration, label comparisons and subgraph matches. Sources: `Hypergraphs/Isomorphism/*`. | Soundness of the executable acceptance path; false candidates cannot yield equivalence proofs; renamed positive cases and changed-label/order/multiplicity negative cases; early scale measurements. | 1–2 |
| **T5: Typed APROPs and graph/term bridges** | Typed identity/swap/cup/cap/generator syntax, composition/tensor, graph and tensor interpretations, graph-to-term candidate construction and checked round trips. Sources: `Props/AProp/AProp.v`, `Translation/GraphTerm.v`, relevant `Translation/Quote.v` responsibilities. | Interpretation preserves all constructors and operations; successful checked reconstruction preserves the graph relation and tensor semantics; arbitrary boundary sizes and source permutation cases are covered. | 1 |
| **T6: Graph decomposition and sound rewriting** | Context extraction, interfaces, path/edge decomposition, source DPO-style constructions, subgraph replacement and term-rewrite helper. Sources: `Translation/GraphRewriting.v`, `Props/Free/AProp/FreeAPropAux.v` and the corresponding helper responsibilities in `FreeAProp.v`. | A successful replacement by a proved equal rule preserves semantics in the reconstructed context. Tests exercise matches crossing tensor/composition syntax, bypass wires, multiple occurrences and failed decomposition. | 2–3 |
| **T7: Abstract theories and concrete instantiation** | Signatures, rule lists, free scalar theories/congruences, generated diagram relation, interpretations and rule validity. Sources: `Props/Free/FreeSemiRing.v`, non-tactic responsibilities in `Props/Free/AProp/FreeAProp.v`. | Rules hold in the constructed theory; sound instantiation into a concrete tensor model; abstract reasoning works without choosing concrete matrix entries. Preserve the source relation rather than replacing it by a stronger convenient equality. | 1 |
| **T8: Lean tactics and generic client adapter** | Reification/denotation, diagram adapter with semantic reflection, equation solving, cleanup and rewriting by side, direction and occurrence. Sources: `Translation/AbstractTensorQuote.v`, `Translation/Quote.v`, `Translation/SemanticRewriting.v`, `Translation/AbstractReasoning.v`, `Props/AProp/APropLike.v`, tactic parts of `FreeAProp.v`. | Kernel-checked proofs for SMC equations, cleanup and rule application modulo graph equivalence; generic client exercised separately from APROP syntax; unsupported or unproved cases fail cleanly; atoms with real/complex parameters do not require executable full semantic equality. | 2–3 |
| **T9: Source examples and VyZX integration** | Frobenius, Hopf, Boolean, Clifford+T and abstract ZX examples; tensor/matrix, phase and VyZX bridges; concrete VyZX tactic wrapper. Sources: all ten `Examples/*.v` and `Examples/ZX/*.v` files. | The active example responsibilities are mapped and proved, including teleportation, bialgebra/Hopf and CNOT/swap examples. The concrete proofs actually exercise TensorLean automation; exact and scalar/projective relations remain distinct. Reuse existing VyZX results through the adapter. | 1–2 |
| **T10: Integration and final acceptance** | Source ledger closure, public exports, build/audit registration, source examples, regression coverage, semantic/trust review, performance evidence and documentation. | Focused and whole-project checks pass; no implementation holes or new unproved assumptions; source ledger accounts for every active responsibility; public clients work through documented imports; expensive examples have measured time/memory records. | 1 |

The initial total is **14–18 ordinary rounds across ten packages**. The estimate is based
on responsibility and dependency inspection, not a trial implementation. T2's binding and
delta proofs, T3's interface semantics, T6's decomposition and T8's dependent reification
dominate the uncertainty. Re-estimate after T1/T2 and again after the first T4/T6 scale run;
if these reveal substantial missing foundations, allow a further 2–4 repair rounds.

## Order and feedback

The main dependency order is T1 → T2 → T3. T4 and the representation part of T5 consume T3;
T6 consumes their checked comparison and translation interfaces. T7 can develop once the
tensor/APROP interfaces are stable. T8 combines T5–T7, T9 exercises the concrete integration,
and T10 closes the complete development. Package labels specify ownership and checkpoints;
they do not require all source imports to be preserved in the same direction.

The first implementation session should take **T1 and T2** together as far as their complete
checkpoints permit. T2's real use of sums, supported values and delta contractions will
provide immediate feedback on the T1 API. Start a small Frobenius or Boolean public consumer
during that session, then retain it as regression evidence as the graph backend develops.

Performance and client feedback start before final acceptance. T4 should measure comparison
on generated families of renamed diagrams; T6 should measure context matching and candidate
checking; T8 should separately observe search, elaboration and kernel checking. The selected
source examples and a few scaled variants should guide repairs. Enumerating all concrete
matrix entries is suitable for small semantic cross-checks, not the generic rewriting engine.

Every package updates its own semantic contracts, source correspondence and focused validation
evidence. Keep current guidance in `TensorLean/README.md` and `TensorLean/docs/{SourceMap,
Contracts,Validation}.md`, with Architecture/topic pages when needed. Dated acceptance records
belong in this history directory. Use the existing repository audit and CI structure when
wiring the component; a documentation-only planning change does not need a full Lean build.

## Open design choices for T1/T2

- Native representations for selected support, boundary vectors and scalar congruences;
  decide data versus typeclass registration from actual inference and consumer needs.
- A finite map/identifier representation that supports both tractable proofs and executable
  graph matching. Positive-integer source encodings are not a public compatibility requirement.
- Which native mathematical additions belong in `ForMathlib/`, and which computational
  graph/syntax APIs remain in TensorLean. Shared CS foundations require a demonstrated fit
  with CSlib before placement in `ForCSlib/`.
- Public facade layout for core, tactics and the VyZX/ViCAR adapters, keeping the core usable
  without importing the concrete clients.

The evidence for this plan is source inspection and searches in the pinned Lean dependencies.
The original Rocq build, Lean implementation and runtime comparisons are not results of this
planning stage; their relevant checks are assigned above.
