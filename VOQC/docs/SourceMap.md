# VOQC source map

The reference is the **23 Coq files** in
[`inQWIRE/SQIR/VOQC@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/VOQC).
This map records included mathematical and algorithmic responsibilities. OCaml/Dune packaging,
floating-point execution, benchmark datasets and hardware performance are outside this scope.

Use the linked [contracts](Contracts.md) for guarantees and premises, the
[architecture](Architecture.md) for public entries and dependencies, and
[validation](Validation.md) for checks and evidence interpretation.

## Source responsibility ledger

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| [`GateSet.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/GateSet.v) | `GateSet/*` | [Contract](Contracts.md#gate-representations-and-conversion) | Intrinsic operands; explicit native and tensor bridges. |
| [`FullGateSet.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/FullGateSet.v) | `FullGateSet/*`; explicit reuse: `ForPhyslib/QuantumInfo/States/Pure/RotationBasis` | [Contract](Contracts.md#gate-representations-and-conversion) | [Partial exact rational domain](Contracts.md#exact-rational-conversion-domain) replaces the impossible source postulate; explicitly reuses staged rotation-basis infrastructure. |
| [`IBMGateSet.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/IBMGateSet.v) | `IBMGateSet` | [Contract](Contracts.md#gate-representations-and-conversion) | Concrete exact Full/native bridges. |
| [`RzQGateSet.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/RzQGateSet.v) | `RzQGateSet`; explicit reuse: `SQIR/Syntax/Basic.lean`, `SQIR/UnitarySem/Basic.lean` | [Contract](Contracts.md#gate-representations-and-conversion) | Explicit reuse of SQIR rational phase semantics. |
| [`ChangeRotationBasis.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/ChangeRotationBasis.v) | `ChangeRotationBasis`; explicit reuse: `ForPhyslib/QuantumInfo/States/Pure/EulerAngles` | [Contract](Contracts.md#gate-representations-and-conversion) | Actual U3 parameters and scalar; explicitly reuses staged Euler synthesis; [parameter/execution boundaries](Contracts.md#execution-and-trust-boundaries). |
| [`UnitaryListRepresentation.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/UnitaryListRepresentation.v) | `UnitaryListRepresentation/*` | [Contract](Contracts.md#circuit-traversal-and-optimization) | Actual Lean traversal; LCR theorem requires iteration count ≥ 2. |
| [`GateCancellation.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/GateCancellation.v) | `GateCancellation/*` | [Contract](contracts/GateCancellation.md) | [Complete family checklist](contracts/GateCancellation.md#gatecancellation-responsibility-checklist); generic baselines stay separate. |
| [`NotPropagation.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/NotPropagation.v) | `NotPropagation/*` | [Contract](Contracts.md#circuit-traversal-and-optimization) | Explicit scalar and final pending-X frame. |
| [`HadamardReduction.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/HadamardReduction.v) | `HadamardReduction/*` | [Contract](Contracts.md#circuit-traversal-and-optimization) | `hadamardReduction` preserves directed edges; the optional dnpm reversal may change CNOT orientation and has no general directed-edge preservation theorem. |
| [`BooleanCompilation.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/BooleanCompilation.v) | `BooleanCompilation/*` | [Contract](Contracts.md#boolean-computation) | Eager clean workspace and native compute/uncompute realization. |
| [`RotationMerging.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/RotationMerging.v) | `RotationMerging/*` | [Contract](Contracts.md#circuit-traversal-and-optimization) | Affine-X extension and independent H-free factorization; [list boundary](Contracts.md#checked-paths-and-algorithmic-adaptations). |
| [`Optimize1qGates.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/Optimize1qGates.v) | `Optimize1qGates/*`; explicit reuse: `ForPhyslib/QuantumInfo/States/Pure/RotationSimplification` | [Contract](Contracts.md#circuit-traversal-and-optimization) | Exact-real synthesis and explicit scalar; CNOT trace retained. |
| [`NonUnitaryListRepresentation.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/NonUnitaryListRepresentation.v) | `NonUnitaryListRepresentation` | [Contract](Contracts.md#measured-programs) | True-first branches and canonical unitary blocks. |
| [`PropagateClassical.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/PropagateClassical.v) | `PropagateClassical/*` | [Contract](Contracts.md#measured-programs) | Guarded local knowledge; whole-program correctness discharges the guard. |
| [`RemoveZRotationBeforeMeasure.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/RemoveZRotationBeforeMeasure.v) | `RemoveZRotationBeforeMeasure/*` | [Contract](Contracts.md#measured-programs) | First-phase search, one candidate per block and branch recursion. |
| [`Layouts.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/Layouts.v) | `Layouts/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | Intrinsic bijections replace extrinsic well-typing. |
| [`ConnectivityGraph.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/ConnectivityGraph.v) | `ConnectivityGraph/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | [Stronger checked routing paths and exhaustive search](Contracts.md#checked-paths-and-algorithmic-adaptations); separate source-path checker. |
| [`GreedyLayout.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/GreedyLayout.v) | `GreedyLayout/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | [Deterministic preferences](Contracts.md#checked-paths-and-algorithmic-adaptations); source tie order/performance parity not claimed. |
| [`MappingGateSet.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/MappingGateSet.v) | `MappingGateSet/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | Full/native adapters expose actual emitted gates. |
| [`MappingConstraints.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/MappingConstraints.v) | `MappingConstraints/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | Checked predicates with reflection. |
| [`SwapRoute.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/SwapRoute.v) | `SwapRoute/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | [Explicit final layout frames](Contracts.md#representations-and-semantic-conventions); cleanup placement may differ from the source. |
| [`MappingValidation.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/MappingValidation.v) | `MappingValidation/*` | [Contract](Contracts.md#layouts-connectivity-and-mapping) | Independent permutation-frame comparison; soundness uses a proved unary matcher. |
| [`Main.v`](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/Main.v) | `Main/*`; facade `Main` | [Contract](Contracts.md#public-workflows) | [Strict rational domain and total all-real fallback](Contracts.md#exact-rational-conversion-domain); final layout frames remain explicit. |

Names in the Lean-home column are relative to `VOQC/` unless a full `ForPhyslib/` or `SQIR/`
path is given. `X/*` denotes all Lean implementation files under `X/`, including
subdirectories, excluding documentation and the sibling `X.lean` facade. Partial-directory
correspondences retain explicit filenames.

`VOQC/FullGateSet/RotationBasis.lean` and
`ForPhyslib/QuantumInfo/States/Pure/RotationBasis.lean` are different files.
The YZY conversion directly reuses the staged `EulerAngles` API. Shared foundations keep
their own maintenance homes rather than becoming duplicated VOQC infrastructure.

The [representation and trust boundaries](Contracts.md) state what correspondence does and
does not establish. Dated independent review findings belong to the
[VOQC review record](../../docs/history/SourceReviews.md#remaining-voqc-completion-review-2026-11-22).
