# VOQC gate cancellation

Executable, verified single- and two-qubit cancellation for the [SQIR](../SQIR/README.md)
fixed-register language. The complete named propagation families of the pinned upstream
`GateCancellation.v` are implemented, including rational phase combination and the overlapping
CNOT identities. Matching retains the source's first-reference gap guards.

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

## Source responsibility checklist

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

The checklist concerns the named rules, cancellation, typing and directed-connectivity
responsibilities of `GateCancellation.v`. Other VOQC modules, including RotationMerging,
HadamardReduction, NotPropagation, placement/routing and extraction, remain separate work.
The Lean traversal is tail-first and includes final unary cleanup; output order and performance
need not match the Coq implementation. Rational normalization uses a proved canonical remainder.
Full-pass outputs are not generally sublists because phase parameters combine and instructions
commute. The sublist theorem applies to the separate inverse-cancellation baseline only.
No machine-checked Coq-to-Lean equivalence or runtime-performance parity is claimed.
