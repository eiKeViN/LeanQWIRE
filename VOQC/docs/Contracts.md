# VOQC contracts

This page specifies the shared representations, transformation guarantees, input domains and
trust boundaries of VOQC. Use the [source map](SourceMap.md) to review upstream correspondence,
the [architecture](Architecture.md) to locate modules, and the
[validation guide](Validation.md) to select execution procedures.

## Representations and semantic conventions

Intrinsic bounded operands and bijective layouts replace natural-index padding and extrinsic
well-typing. Raw checks precede transformations. Widening a circuit has an explicit
tensor/padding bridge.

Matrix equality retains every scalar. NOT/Hadamard and general one-qubit optimizations use
an explicit unit global scalar and prove equal density channels. Phase equivalence does not
commute with adding a coherent quantum control. Cancellation and rotation merging retain
exact matrices; measured-program passes retain exact linear channels on all complex matrices.

Routing returns a final logical-to-physical layout. Its equation is
`output * initialLayout = finalLayout * input`; optimization can additionally contribute a
witnessed unit scalar. Discarding the final frame is not a circuit-equivalence theorem.

| Evidence or interface | What it establishes |
| --- | --- |
| Universal Lean theorem | The stated transformation guarantee for every input satisfying its hypotheses; precise types and theorem statements in Lean are authoritative. |
| Checked executable interface | Acceptance produces an output covered by its soundness theorem; success for every input requires a separate domain/totality theorem. |
| Independent numerical fixtures | Finite evidence about actual emitted lists under the [documented metric and tolerance](Validation.md#numerical-interpretation), supplementing universal proofs. |
| Source correspondence | The [responsibility mapping](SourceMap.md) and explicit adaptations; a Lean circuit theorem does not establish machine-checked Coq/Lean equivalence. |

The following capability tables summarize the owning Lean results. They do not turn a
conditional callback contract into unconditional success, or finite numerical evidence into
a universal theorem. [Rational cancellation](contracts/GateCancellation.md) has a detailed
API and rule contract.

## Gate representations and conversion

| Capability and implementation entry | Guaranteed behavior and critical premises |
| --- | --- |
| [`GateSet`](../GateSet/Basic.lean) | Generic arity-indexed named applications; raw operand checking; actual native lowering, locality, sound matching and operand-map naturality; tensor embeddings. |
| [`FullGateSet`](../FullGateSet/Basic.lean) | All 21 named constructors, explicit native decompositions, total exact IBM conversion, phase/H realization, and a sound partial rational conversion replacing the false source assumption below. |
| [`IBMGateSet`](../IBMGateSet.lean) | U1/U2/U3/CX, checked operands, concrete native semantics and exact Full/IBM bridges. |
| [`RzQGateSet`](../RzQGateSet.lean) | H/X/rational-phase/CX; exact normalization, phase addition/inversion and named Full conversion. |
| [`ChangeRotationBasis`](../ChangeRotationBasis.lean) | Deterministic all-real Euler/YZY synthesis into actual U3 parameters, with its exact unit global scalar and singular cases; actual phase/H words. |

## Circuit traversal and optimization

| Capability and implementation entry | Guaranteed behavior and critical premises |
| --- | --- |
| [`UnitaryListRepresentation`](../UnitaryListRepresentation/Basic.lean) | First-reference searches, disjoint gaps, prefix/suffix removal, equality and replacement, operand blacklisting, and an actual LCR loop optimizer with correctness for every iteration count ≥ 2. |
| [`GateCancellation`](contracts/GateCancellation.md) | All nine named propagation families, phase fusion, inverse cancellation, exact channel/matrix preservation, directed connectivity and checked raw entry points; the generic cancellation baselines retain their separate contracts. |
| [`NotPropagation`](../NotPropagation/Basic.lean) | Complete pending-X frame: H flush, phase negation with scalar, control-to-target propagation, final frame emission; phase/channel correctness and directed-edge preservation. |
| [`HadamardReduction`](../HadamardReduction/Basic.lean) | All four ordered/gapped source rules and the optional double-H CNOT reversal, with guards, priority, phase correctness and directed-edge preservation for `hadamardReduction`; `hadamardReductionDnpm` may reverse CNOT orientation. |
| [`RotationMerging`](../RotationMerging/Basic.lean) | Adaptive active-cone extraction and affine GF(2) parities; actual forward/backward rotation fusion, H blockers, exact X offsets, matrix/channel/cost/edge contracts, and independent H-free polynomial factorization. |
| [`Optimize1qGates`](../Optimize1qGates/Basic.lean) | General U3 merging across untouched gates, CNOT barriers and source simplification branches; actual U3/U1/U2 output, explicit global phase, nonincreasing native count and unchanged ordered CNOT trace. |

[`hadamardReduction`](../HadamardReduction/Basic.lean) preserves any directed CNOT-edge
predicate satisfied by its input. The optional `hadamardReductionDnpm` variant inserts the
double-H/CNOT reversal rule and has no general directed-edge preservation theorem. Both
variants preserve the channel through an explicit unit scalar and do not increase gate count.

## Boolean computation

| Capability and implementation entry | Guaranteed behavior and critical premises |
| --- | --- |
| [`BooleanCompilation`](../BooleanCompilation/Basic.lean) | Source Boolean expressions, eager workspace allocation and AND bound; actual X/CX/15-instruction-CCX compute/uncompute, target action, clean scratch restoration and complete-register matrix/channel correspondence. |

The oracle action requires clean scratch. For `Expr.compile`, inputs occupy `0,…,n-1`,
the target is `n`, scratch starts at `n+1` and the register width is `n+1+e.ancillae`.
[`Expr.compile_column`](../BooleanCompilation/Basic.lean) assumes `CleanFrom (n+1) f`:
every bit from that index onward is false. The target may start with either value; it
becomes its original value XOR the source expression, and every other bit is unchanged.

The general [`compileAt_column`](../BooleanCompilation/Native.lean) uses target `i` and
workspace start `j`, with `n ≤ i`, `i < j`, `j + e.ancillae ≤ dim` and `CleanFrom j f`.
The separate complete-register matrix/channel theorems describe the actual network's
permutation on every input, including dirty scratch; they do not give the clean-scratch
oracle action on those dirty inputs.

## Measured programs

| Capability and implementation entry | Guaranteed behavior and critical premises |
| --- | --- |
| [`NonUnitaryListRepresentation`](../NonUnitaryListRepresentation.lean) | Generic nested unitary-block/measurement lists, true-first decoding, CP/TP denotation, block-map congruence; rational canonicalization and first-measurement search with exact reconstruction/freshness certificates. |
| [`PropagateClassical`](../PropagateClassical/Basic.lean) | Known-bit propagation through unitary blocks and nested measurements, selected-branch removal, equal/disagreeing branch knowledge and reset continuation; unconditional whole-program channel correctness. |
| [`RemoveZRotationBeforeMeasure`](../RemoveZRotationBeforeMeasure/Basic.lean) | Actual first-phase/next-measurement search through independent commands and branches; one candidate per unitary block, recursive branch optimization and exact arbitrary-matrix channel preservation. |

The reusable [`Classical.through_correct`](../PropagateClassical/Basic.lean) contract is
a selected-channel equation after `Measurement.branch q b`: its known-bit premise cannot
be dropped. The closed whole-program `Classical.track_correct` and `track_apply` theorems
obtain that premise from actual measurements and preserve the channel on every complex
input matrix, with no initial classical-state assumption.

## Layouts, connectivity and mapping

| Capability and implementation entry | Guaranteed behavior and critical premises |
| --- | --- |
| [`Layouts`](../Layouts/Basic.lean) | Logical-to-physical bijections, checked raw layout lists, inverse/round-trip laws, physical swaps and their actual register-permutation matrices. |
| [`ConnectivityGraph`](../ConnectivityGraph/Basic.lean) | Directed edges and undirected adjacency; checked paths, complete shortest-path search, line/ring/grid/all-to-all connectivity, and deterministic distance-ranked preferences. |
| [`GreedyLayout`](../GreedyLayout/Mapping.lean) | Actual source-order interaction allocation, preservation of assigned wires, safe completion of missing preferences and a total bijective layout. |
| [`MappingGateSet`](../MappingGateSet/Basic.lean) | Generic unary payloads plus explicit CX/SWAP; actual full-register semantics and Full/native adapters. |
| [`MappingConstraints`](../MappingConstraints/Basic.lean) | Executable directed/undirected checks with reflection and preservation through lowering, conversion, optimization and decomposition. |
| [`SwapRoute`](../SwapRoute/Totality.lean) | Actual path-to-SWAP/layout recursion, support-scanned cleanup, 3/7-gate directed SWAP and reverse-CX decompositions; exact framed semantics, hardware-edge contracts and connected-graph success. |
| [`MappingValidation`](../MappingValidation/Basic.lean) | Independent SWAP elimination into permutation frames and comparison through disjoint reorderings; sound acceptance using a proved unary matcher. |

## Public workflows

| Capability and implementation entry | Guaranteed behavior and critical premises |
| --- | --- |
| [`Main`](../Main/PipelineTotality.lean) | All named counters/arity partitions and Clifford counting, checked cast/padding, actual Nam/light/IBM/LCR pipelines, raw entry points, layout/routing/validation wrappers, connected-graph workflow totality and combined optimization/mapping with output frames. |

For a graph with `graph.toSimpleGraph.Preconnected`,
[`optimizeAndMap_isSome`](../Main/PipelineTotality.lean) makes strict workflow success
equivalent to `Full.RationalDomain`. The separate `optimizeAndMapAvailable_total` theorem
gives an actual output for every Full real-angle circuit on that graph, together with the
witnessed scalar, final layout frame and directed hardware-edge guarantee.

## Exact rational conversion domain

`FullGateSet.v:583–585` postulates a function converting every real angle to a rational
coefficient of π while preserving the angle exactly. The angle `sqrt(2) * pi` is a counterexample.
[`VOQC.no_total_exact_rational_angle_conversion`](../FullGateSet/ExactRationalAngles.lean) formally proves that no such
function exists. That postulate is not imported or replaced with rounding.
The upstream comment already identifies this as a temporary mathematically invalid assumption
intended for floating-point extraction. The Lean theorem formalizes that acknowledged obstruction,
and the implementation supplies an explicit safe replacement.

`Full.toRzQ` succeeds exactly on `Full.RationalDomain`, the rationality of its emitted phase word,
and proves the accepted conversion up to its explicit unit scalar. Named/rational gates retain
their exact coefficients. Full→IBM and general Euler optimization cover arbitrary real angles.
`Main.optimize` and the strict Nam wrappers report the rational-domain boundary with `Option`.
`Main.optimizeAvailable` supplies a total mathematically sound IBM fallback, and
`Main.optimizeAndMapAvailable` uses it before and after physical routing.

## Checked paths and algorithmic adaptations

Checked routing callbacks reject malformed endpoints, repeated vertices and unavailable paths.
The separate source-path checker permits repeated non-target vertices, as in the source;
generated shortest routes are simple. Connected-graph totality uses the proved generated
path finder, or an oracle satisfying the stronger checked-path contract. See
[checked routing](../SwapRoute/Checked.lean), [path checking](../ConnectivityGraph/Checking.lean)
and [connected-graph totality](../SwapRoute/Totality.lean).

Greedy placement preserves the source interaction-allocation responsibilities, with documented
deterministic preferences. Path search is a verified length-bounded exhaustive search with
exponential worst-case cost. Source tie order, runtime complexity and performance parity are
not claimed.

The rewrite traversal, affine-X extension, source-prefix placement during SWAP cleanup,
canonicalization and Euler parameter choices need not produce identical source lists.
Correctness concerns the actual emitted Lean lists.

## Execution and trust boundaries

Rational gate optimizers and finite graph/layout checkers are executable. Arbitrary-real
synthesis uses exact `ℝ`, complex argument and inverse trigonometric functions and may be
noncomputable. It is not an extracted floating-point implementation.

The [source map](SourceMap.md) records excluded packaging, execution and performance scope.
Helper-lemma names, source tactics and machine-checked Coq/Lean equivalence are not claimed.

Regressions are indexed by [behavior](../../Tests/VOQC/docs/Coverage.md); focused builds and
independent actual-output checks are in [validation](Validation.md). Dated review findings,
including the totality and padding interfaces found during review, remain in the
[VOQC source review](../../docs/history/SourceReviews.md#remaining-voqc-completion-review-2026-11-22).
