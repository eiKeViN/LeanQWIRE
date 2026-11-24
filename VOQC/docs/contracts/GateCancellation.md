# Rational gate cancellation contracts

This page specifies the rational H/X/phase/CNOT cancellation passes, their public APIs,
source-rule correspondences and exact semantic, gate-count and connectivity guarantees.
The [shared contracts](../Contracts.md) explain phase, operand and execution boundaries.

## Public entry points

Import `VOQC` and call [`VOQC.cancelGates`](../../GateCancellation/FullCancellation.lean) on a `SQIR.Circuit n`, or
[`VOQC.cancelGatesRaw n`](../../GateCancellation/Frontend.lean) on an external natural-indexed `SQIR.RawCircuit`. The latter checks the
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

The [pinned source map](../SourceMap.md) owns the full reference and source scope.
This checklist details the `GateCancellation.v` rules and their rational-phase semantics.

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

[`UnitaryListRepresentation/Matching.lean`](../../UnitaryListRepresentation/Matching.lean) checks the first instruction referencing a wire. [`GateCancellation/SourceMatching.lean`](../../GateCancellation/SourceMatching.lean) constructs
rule certificates with all source gap conditions. [`GateCancellation/SourceMoveSemantics.lean`](../../GateCancellation/SourceMoveSemantics.lean) proves the full
interleaved rules from the primitive register equations. [`UnitaryListRepresentation/Rewrite.lean`](../../UnitaryListRepresentation/Rewrite.lean) composes exact certificates;
[`GateCancellation/PhaseCancellation.lean`](../../GateCancellation/PhaseCancellation.lean) and [`GateCancellation/FullCancellation.lean`](../../GateCancellation/FullCancellation.lean) implement the executable passes. The generic
involution-only [`GateCancellation/Cancellation.lean`](../../GateCancellation/Cancellation.lean) remains separate; [`GateCancellation/InverseCancellation.lean`](../../GateCancellation/InverseCancellation.lean) supports true
adjoints without the false assumption that every phase is self-inverse.

## Regressions and validation

The [cancellation regression responsibility](../../../Tests/VOQC/docs/Coverage.md#regression-responsibilities)
covers actual outputs, literal/gapped rules, blockers and malformed inputs. Run the
[focused build and independent cancellation check](../Validation.md#independent-cancellation-check).
