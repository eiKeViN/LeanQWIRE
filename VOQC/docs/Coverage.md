# VOQC contracts and source correspondence

The reference is the **23 Coq files** in
[`inQWIRE/SQIR/VOQC@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/VOQC).
This ledger records mathematical and algorithmic responsibilities. OCaml/Dune packaging,
floating-point execution, benchmark datasets and hardware performance are outside this scope.

## Source responsibility ledger

| Source | Lean implementation | Established capability |
| --- | --- | --- |
| `GateSet.v` | `GateSet/*` | Generic arity-indexed named applications; raw operand checking; actual native lowering, locality, sound matching and operand-map naturality; tensor embeddings. |
| `FullGateSet.v` | `FullGateSet/*`; foundation `ForPhyslib/QuantumInfo/States/Pure/RotationBasis` | All 21 named constructors, explicit native decompositions, total exact IBM conversion, phase/H realization, and a sound partial rational conversion replacing the false source assumption below. |
| `IBMGateSet.v` | `IBMGateSet` | U1/U2/U3/CX, checked operands, concrete native semantics and exact Full/IBM bridges. |
| `RzQGateSet.v` | `RzQGateSet`, existing SQIR rational phases | H/X/rational-phase/CX; exact normalization, phase addition/inversion and named Full conversion. |
| `ChangeRotationBasis.v` | `ChangeRotationBasis`; foundation `ForPhyslib/QuantumInfo/States/Pure/EulerAngles` | Deterministic all-real Euler/YZY synthesis into actual U3 parameters, with its exact unit global scalar and singular cases; actual phase/H words. |
| `UnitaryListRepresentation.v` | `UnitaryListRepresentation/*` | First-reference searches, disjoint gaps, prefix/suffix removal, equality and replacement, operand blacklisting, and an actual LCR loop optimizer with correctness for every iteration count ≥ 2. |
| `GateCancellation.v` | `GateCancellation/*` | All nine named propagation families, phase fusion, inverse cancellation, exact channel/matrix preservation, directed connectivity and checked raw entry points; the generic cancellation baselines retain their separate contracts. |
| `NotPropagation.v` | `NotPropagation/*` | Complete pending-X frame: H flush, phase negation with scalar, control-to-target propagation, final frame emission; phase/channel correctness and directed-edge preservation. |
| `HadamardReduction.v` | `HadamardReduction/*` | All four ordered/gapped source rules and the optional double-H CNOT reversal, with guards, priority, phase correctness and the appropriate connectivity contract. |
| `BooleanCompilation.v` | `BooleanCompilation/*` | Source Boolean expressions, eager workspace allocation and AND bound; actual X/CX/15-instruction-CCX compute/uncompute, target action, clean scratch restoration and complete-register matrix/channel correspondence. |
| `RotationMerging.v` | `RotationMerging/*` | Adaptive active-cone extraction and affine GF(2) parities; actual forward/backward rotation fusion, H blockers, exact X offsets, matrix/channel/cost/edge contracts, and independent H-free polynomial factorization. |
| `Optimize1qGates.v` | `Optimize1qGates/*`; foundation `ForPhyslib/QuantumInfo/States/Pure/RotationSimplification` | General U3 merging across untouched gates, CNOT barriers and source simplification branches; actual U3/U1/U2 output, explicit global phase, nonincreasing native count and unchanged ordered CNOT trace. |
| `NonUnitaryListRepresentation.v` | `NonUnitaryListRepresentation` | Generic nested unitary-block/measurement lists, true-first decoding, CP/TP denotation, block-map congruence; rational canonicalization and first-measurement search with exact reconstruction/freshness certificates. |
| `PropagateClassical.v` | `PropagateClassical/*` | Known-bit propagation through unitary blocks and nested measurements, selected-branch removal, equal/disagreeing branch knowledge and reset continuation; unconditional whole-program channel correctness. |
| `RemoveZRotationBeforeMeasure.v` | `RemoveZRotationBeforeMeasure/*` | Actual first-phase/next-measurement search through independent commands and branches; one candidate per unitary block, recursive branch optimization and exact arbitrary-matrix channel preservation. |
| `Layouts.v` | `Layouts/*` | Logical-to-physical bijections, checked raw layout lists, inverse/round-trip laws, physical swaps and their actual register-permutation matrices. |
| `ConnectivityGraph.v` | `ConnectivityGraph/*` | Directed edges and undirected adjacency; checked paths, complete shortest-path search, line/ring/grid/all-to-all connectivity, and deterministic distance-ranked preferences. |
| `GreedyLayout.v` | `GreedyLayout/*` | Actual source-order interaction allocation, preservation of assigned wires, safe completion of missing preferences and a total bijective layout. |
| `MappingGateSet.v` | `MappingGateSet/*` | Generic unary payloads plus explicit CX/SWAP; actual full-register semantics and Full/native adapters. |
| `MappingConstraints.v` | `MappingConstraints/*` | Executable directed/undirected checks with reflection and preservation through lowering, conversion, optimization and decomposition. |
| `SwapRoute.v` | `SwapRoute/*` | Actual path-to-SWAP/layout recursion, support-scanned cleanup, 3/7-gate directed SWAP and reverse-CX decompositions; exact framed semantics, hardware-edge contracts and connected-graph success. |
| `MappingValidation.v` | `MappingValidation/*` | Independent SWAP elimination into permutation frames and comparison through disjoint reorderings; sound acceptance using a proved unary matcher. |
| `Main.v` | `Main/*`; facade `Main` | All named counters/arity partitions and Clifford counting, checked cast/padding, actual Nam/light/IBM/LCR pipelines, raw entry points, layout/routing/validation wrappers, connected-graph workflow totality and combined optimization/mapping with output frames. |

Names in this table are relative to `VOQC/` unless a full staging path is given.
`X/*` denotes all Lean implementation files under `X/`, including subdirectories, rather than
documentation or the sibling `X.lean` facade. Partial-directory correspondences retain explicit filenames.
`VOQC/FullGateSet/RotationBasis.lean` and
`ForPhyslib/QuantumInfo/States/Pure/RotationBasis.lean` are different files;
the YZY conversion directly reuses the staged `EulerAngles` API. Production and regression
aggregates are imported by the default whole-project axiom audit. The [validation guide](Validation.md)
gives check commands and links to dated results.

## Source groups and dependencies

The table covers all **82 pre-grouping production modules** at their current homes across
23 source responsibilities. Multi-file groups have an `X.lean` public import facade and an
`X/` implementation directory. `Main` has ten implementation leaves and its existing facade;
the four singleton groups remain `IBMGateSet`, `RzQGateSet`, `ChangeRotationBasis` and
`NonUnitaryListRepresentation`. Foundations retain their separate upstream staging paths.

Folders identify maintenance ownership, not independent dependency layers. Implementation
imports must target concrete leaves, such as `VOQC.FullGateSet.Basic`, rather than whole-group
facades. The leaf graph is acyclic, while collapsing it to source groups produces these cycles:

- `GateCancellation`, `HadamardReduction`, `UnitaryListRepresentation`.
- `FullGateSet`, `GreedyLayout`, `Main`, `MappingConstraints`, `MappingGateSet`,
  `MappingValidation`, `Optimize1qGates`, `RzQGateSet`, `SwapRoute`.

For example, `FullGateSet/RotationBasis` uses `RzQGateSet`, which imports `FullGateSet/Basic`;
importing the full `FullGateSet` facade there would create a real module cycle. Keep shared
helpers in one home and import those leaves from other source groups.

## A source assumption that cannot be ported

`FullGateSet.v:583–585` postulates a function converting every real angle to a rational
coefficient of π while preserving the angle exactly. The angle `sqrt(2) * pi` is a counterexample.
`VOQC.no_total_exact_rational_angle_conversion` formally proves that no such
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

## Semantic and representation boundaries

- Rational gate optimizers and finite graph/layout checkers are executable. Arbitrary-real
  synthesis uses exact `ℝ`, complex argument and inverse trigonometric functions and may be
  noncomputable. It is not an extracted floating-point implementation.
- Matrix equality retains every scalar. NOT/Hadamard and general one-qubit optimizations use
  an explicit unit global scalar and prove equal density channels. Phase equivalence does not
  commute with adding a coherent quantum control. Cancellation and rotation merging retain
  exact matrices; measured-program passes retain exact linear channels on all complex matrices.
- Routing returns a final logical-to-physical layout. Its equation is
  `output * initialLayout = finalLayout * input`; optimization can additionally contribute a
  witnessed unit scalar. Discarding the final frame is not a circuit-equivalence theorem.
- Checked callbacks reject malformed endpoints, repeated vertices and unavailable paths.
  The separate source-path checker permits repeated non-target vertices, as in the source;
  generated shortest routes are simple. Connected-graph totality uses the proved generated
  path finder, or an oracle satisfying the stronger checked-path contract.
- Intrinsic bounded operands/bijections replace natural-index padding and extrinsic well-typing.
  Raw checks precede transformations. Widening a circuit has an explicit tensor/padding bridge.
- Greedy placement preserves the source interaction-allocation responsibilities, with documented
  deterministic preferences. Path search is a verified length-bounded exhaustive search with
  exponential worst-case cost. Source tie order, runtime complexity and performance parity are
  not claimed.
- The rewrite traversal, affine-X extension, source-prefix placement during SWAP cleanup,
  canonicalization and Euler parameter choices need not produce identical source lists.
  Correctness concerns the actual emitted Lean lists. Helper-lemma names, source tactics,
  machine-checked Coq/Lean equivalence and external extraction packaging are not claimed.

Independent reviews checked the actual transforms and specifications. Review found and closed
missing totality and padding interfaces, rather than treating successful examples or conditional
soundness alone as completion of those capabilities.
