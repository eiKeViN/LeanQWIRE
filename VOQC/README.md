# VOQC optimization, compilation and mapping

Lean counterparts to the 23 Coq modules in the pinned upstream `VOQC/` directory. The library
includes rational and general real-angle gate optimization, Boolean compilation, measured-program
simplification, checked layouts, routing and independent mapping validation.

| Area | Main modules and contracts |
| --- | --- |
| Gate bases and conversion | `GateSet`, `FullGateSet`, `IBMGateSet`, `RzQGateSet`, `RotationBasis`: all 21 Full names, actual native lowering and operand-map laws, total IBM conversion and explicit exact rational domain. |
| Circuit optimizers | `NotPropagation`, `HadamardReduction`, `FullCancellation`, `RotationMerging`: complete source families, gapped matching, actual output lists, exact matrix or witnessed phase contracts and appropriate graph preservation. |
| General one-qubit gates | `ChangeRotationBasis`, `Optimize1qGates`, `Simplify1qGates`: all-real Euler synthesis into actual U3 parameters, nonlocal fresh-gap merging and every source simplification branch. |
| Boolean compilation | `BooleanCompilation`: source expressions, eager clean workspace, actual X/CX/native CCX network and exact compute/uncompute matrix/channel contracts. |
| Measured programs | `NonUnitaryListRepresentation`, `PropagateClassical`, `RemoveZRotationBeforeMeasure`: true-first branches, canonical blocks, guarded classical knowledge and exact arbitrary-matrix channels. |
| Layout and graph | `LayoutIO`, `GraphChecking`, `GraphShapes`, `GraphPreferences`, `GreedyMapping`: executable bijections, raw checks, complete shortest-path search, four standard topologies and actual greedy placement. |
| Mapping | `MappingTotality`, `FullMappingAdapter`, `MappingValidation`: path-to-SWAP/layout tracking, directed decompositions and cleanup, connected-graph success, independent validator and actual native output. |
| Public workflows | `Main`: source Nam/light/IBM/LCR composition, counters, raw checks, widening/tensor bridge, optimization/routing with final layout frames and a sound arbitrary-real fallback. |

See the [23-file source ledger](../docs/VOQCCompletion.md) for precise correspondence, review
findings and representation boundaries. Import `VOQC`; run `lake build VOQC VOQCTests`.
The default build also runs the whole-project transitive axiom audit.

## Rational cancellation entry points

Import `VOQC` and call `VOQC.cancelGates` on a `SQIR.Circuit n`, or
`VOQC.cancelGatesRaw n` on an external natural-indexed `SQIR.RawCircuit`. The latter checks the
entire input before simplifying it; malformed zero phases and aliased CNOTs are rejected.

| API | Contract |
| --- | --- |
| `cancelGates` | Normalize phases, cancel single-qubit gates, cancel CNOTs, then repeat single-qubit cleanup. |
| `cancelSingleQubitGates` | All H/X/phase cancellation and the three Rz propagation families. |
| `cancelTwoQubitGates` | CNOT cancellation and all five CNOT propagation families. |
| `cancelGates_matrix`, `cancelGates_channel` | Exact complex amplitude and density-channel equality on arbitrary inputs, including coherences and global phase. |
| `cancelGates_length_le` | Primitive gate count never increases. |
| `cancelGates_respects` | Every directed CNOT-connectivity predicate satisfied by the input remains satisfied by the output. |
| `cancel` / `cancelRaw` | Separate conservative inverse-cancellation baseline; it retains its stronger output-sublist contract. |

Phases use `diag(1, exp(iπa))` for rational `a`. Parameters normalize to `[0,2)`; equal-wire phases
combine by addition modulo two, and zero phases disappear. Z is converted to phase coefficient
one in the complete pass. T followed by T becomes S; it is never treated as an involution.

## GateCancellation responsibility checklist

Reference: [inQWIRE/SQIR at 134fb942265091baa3e3972f78f72da41827351f](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f),
[GateCancellation.v](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/GateCancellation.v)
and [RzQGateSet.v](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/RzQGateSet.v).

| Source family | Lean matching/cancellation | Exact matrix equation |
| --- | --- | --- |
| `Rz_cancel_rule` and `combine_rotations` | `phaseFinish`, `phaseList` | Rational phase addition, periodic normalization and zero identity. |
| `Rz_commute_rule1` | `phaseHRule` / `SourceMove.phaseH` | A target phase commutes across H–CNOT–H. |
| `Rz_commute_rule2` | `phaseCRule` / `SourceMove.phaseC` | A target phase commutes across CNOT–phase–CNOT. |
| `Rz_commute_rule3` | `phaseControlRule` / `SourceMove.phaseControl` | A control phase commutes with CNOT. |
| `H_cancel_rule` | `inverseFinish` | H inverse cancellation through unrelated gates. |
| `X_cancel_rule`, `X_commute_rule` | `inverseFinish`, `xTargetRule` | X inverse cancellation and target-X/CNOT commutation. |
| `CNOT_cancel_rule` | `inverseFinish` | Equal oriented CNOT pairs cancel through gates touching neither operand. |
| `CNOT_commute_rule1` | `cnotPhaseRule` / `SourceMove.cnotPhase` | Pull a control phase before CNOT. |
| `CNOT_commute_rule2` | `cnotTargetRule` / `SourceMove.cnotTarget` | CNOTs sharing their target commute. |
| `CNOT_commute_rule3` | `cnotControlRule` / `SourceMove.cnotControl` | CNOTs sharing their control commute. |
| `CNOT_commute_rule4` | `cnotHRule` / `SourceMove.cnotH` | CNOT commutes across the guarded target-H/CNOT/H pattern. |
| `CNOT_commute_rule5` | `cnotSwapRule` / `SourceMove.cnotSwap` | Two target phases swap around a CNOT pair. |
| `propagate_*`, one-/two-qubit cancellation | `propagate`, `runPass` | Deterministic length-bounded propagation; a move is committed only when cancellation/fusion succeeds. |
| Directed mapping constraints | `FullResult.respects` | Exact source-family movement plus cancellation introduces no forbidden CNOT edge. |

`Matching.lean` checks the first instruction referencing a wire. `SourceMatching.lean` constructs
rule certificates with all source gap conditions. `SourceMoveSemantics.lean` proves the full
interleaved rules from the primitive register equations. `Rewrite.lean` composes exact certificates;
`PhaseCancellation.lean` and `FullCancellation.lean` implement the executable passes. The generic
involution-only `Cancellation.lean` remains separate; `InverseCancellation.lean` supports true
adjoints without the false assumption that every phase is self-inverse.

Run `lake build VOQC VOQCTests` from the repository root. The default build includes these
[regressions](../VOQCTests/README.md) and the whole-project axiom audit.

## Coverage boundaries

The cancellation checklist above records the earlier GateCancellation increment. All remaining
source module responsibilities are now covered by the [completion ledger](../docs/VOQCCompletion.md).
NOT/Hadamard and general one-qubit optimization retain an explicit global scalar and prove equal
channels; they do not claim exact matrix equality. Phase equivalence cannot be substituted inside
a later coherent quantum control.

The upstream total exact real-to-rational conversion postulate is mathematically false;
`ExactRationalAngles` proves its impossibility. `Full.toRzQ` and strict Nam wrappers expose the
proved `Full.RationalDomain` with `Option`. `Main.optimizeAvailable` and
`Main.optimizeAndMapAvailable` retain a sound total IBM fallback for arbitrary real angles.
Exact-real synthesis is mathematical and may be noncomputable; no floating-point extractor or
runtime-performance parity is claimed.

Layouts map logical to physical positions. Routing preserves the equation
`output * initialLayout = finalLayout * input`, with a scalar witness when combined with phase
optimizers. The final layout is part of the returned result. Generic generated routing succeeds
on connected graphs; custom callbacks must pass the stronger checked simple-path contract.
The graph search is verified but has exponential worst-case complexity. Greedy preference tie
order and exact emitted traversal output may differ from the source.

Malformed external operands, layout lists and paths are rejected before transformations. A
separate source-style path checker permits repeated non-target vertices; generated routes are
simple. Source helper names, machine-checked Coq/Lean equivalence, OCaml packaging, benchmarks
and hardware cost bounds are outside the completion claim.
