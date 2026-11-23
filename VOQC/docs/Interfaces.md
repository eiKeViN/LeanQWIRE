# VOQC optimization, compilation and mapping

Module paths below are relative to `VOQC/`.
Public callers may import `VOQC` or a source-group facade such as `VOQC.RotationMerging`.
Implementation imports use concrete leaves such as `VOQC.RotationMerging.Matching`; source
folders express [ownership, not independent dependency layers](Coverage.md#source-groups-and-dependencies).

Lean counterparts to the 23 Coq modules in the pinned upstream `VOQC/` directory. The library
includes rational and general real-angle gate optimization, Boolean compilation, measured-program
simplification, checked layouts, routing and independent mapping validation.

| Area | Main modules and contracts |
| --- | --- |
| Gate bases and conversion | `GateSet/Basic`, `FullGateSet/Basic`, `IBMGateSet`, `RzQGateSet`, `FullGateSet/RotationBasis`: all 21 Full names, actual native lowering and operand-map laws, total IBM conversion and explicit exact rational domain. |
| Circuit optimizers | `NotPropagation/Basic`, `HadamardReduction/Basic`, `GateCancellation/FullCancellation`, `RotationMerging/Basic`: complete source families, gapped matching, actual output lists, exact matrix or witnessed phase contracts and appropriate graph preservation. |
| General one-qubit gates | `ChangeRotationBasis`, `Optimize1qGates/Basic`, `Optimize1qGates/Simplify`: all-real Euler synthesis into actual U3 parameters, nonlocal fresh-gap merging and every source simplification branch. |
| Boolean compilation | `BooleanCompilation/Basic`: source expressions, eager clean workspace, actual X/CX/native CCX network and exact compute/uncompute matrix/channel contracts. |
| Measured programs | `NonUnitaryListRepresentation`, `PropagateClassical/Basic`, `RemoveZRotationBeforeMeasure/Basic`: true-first branches, canonical blocks, guarded classical knowledge and exact arbitrary-matrix channels. |
| Layout and graph | `Layouts/IO`, `ConnectivityGraph/Checking`, `ConnectivityGraph/Shapes`, `ConnectivityGraph/Preferences`, `GreedyLayout/Mapping`: executable bijections, raw checks, complete shortest-path search, four standard topologies and actual greedy placement. |
| Mapping | `SwapRoute/Totality`, `MappingGateSet/FullAdapter`, `MappingValidation/Basic`: path-to-SWAP/layout tracking, directed decompositions and cleanup, connected-graph success, independent validator and actual native output. |
| Public workflows | `Main`: source Nam/light/IBM/LCR composition, counters, raw checks, widening/tensor bridge, optimization/routing with final layout frames and a sound arbitrary-real fallback. |

See the [23-file source ledger](Coverage.md) for precise correspondence, review
findings and representation boundaries. Import `VOQC`; run `lake build VOQC +Tests.VOQC`.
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

`UnitaryListRepresentation/Matching.lean` checks the first instruction referencing a wire. `GateCancellation/SourceMatching.lean` constructs
rule certificates with all source gap conditions. `GateCancellation/SourceMoveSemantics.lean` proves the full
interleaved rules from the primitive register equations. `UnitaryListRepresentation/Rewrite.lean` composes exact certificates;
`GateCancellation/PhaseCancellation.lean` and `GateCancellation/FullCancellation.lean` implement the executable passes. The generic
involution-only `GateCancellation/Cancellation.lean` remains separate; `GateCancellation/InverseCancellation.lean` supports true
adjoints without the false assumption that every phase is self-inverse.

Run `lake build VOQC +Tests.VOQC` from the repository root. The default build includes these
[regressions](../../Tests/VOQC/README.md) and the whole-project axiom audit.

For conversion, phase, mapping and execution boundaries, see the [source contracts](Coverage.md).
