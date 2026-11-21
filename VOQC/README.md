# VOQC gate cancellation

An executable cancellation pass over the [SQIR](../SQIR/README.md) fixed-register gate list.
The pass cancels matching H, X, Z and CNOT gates across an intervening sequence of gates with
disjoint operand sets. It processes the tail first, so inner cancellations can expose outer
pairs. Every retained gate keeps its original operands and relative order.

| Component | Main modules | Checked contract |
| --- | --- | --- |
| Matching scan and tail-first pass | `Cancellation.lean` | Exact product preservation for involutions and a sound Boolean commutation test; successful scans delete exactly one gate. |
| Indexed circuit optimizer | `GateCancellation.lean` | Exact complex matrix equality, nonincreasing gate count, and output is a sublist of the input. |
| Checked external entry point | `Frontend.lean` | Rejects malformed inputs before optimization, preserves acceptance iff well formed, and exports only a sublist of source instructions. |
| Executable regressions | [VOQCTests](../VOQCTests/README.md) | Nonadjacent and cascading cancellations, CNOT pairs, blocked overlapping gates, and width-zero identity. |

Import `VOQC`, then apply `VOQC.cancel` to a `SQIR.Circuit n`. Use `VOQC.cancel_matrix` to rewrite
its full unitary matrix; `cancel_preserves` transports every per-gate property, including a
hardware-connectivity predicate. `VOQC.cancelRaw n` checks and optimizes a natural-indexed
`SQIR.RawCircuit`, returning `none` on invalid operands. Run `lake build VOQC VOQCTests` from the repository root.

## Source correspondence and coverage

Reference: [inQWIRE/SQIR at 134fb942265091baa3e3972f78f72da41827351f](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f),
particularly [GateCancellation.v](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/GateCancellation.v)
and [UnitaryListRepresentation.v](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/VOQC/UnitaryListRepresentation.v).
The original matching helpers skip instructions that do not reference the scanned operands;
this pass implements that cancellation mechanism with intrinsic operand typing. The Lean
implementation also includes Z as an exact involution.

This is an independently proved subset, with its own tail-first traversal. The upstream optimizer
also combines rational-angle rotations and commutes some gates with overlapping operands,
including CNOTs sharing controls or targets and multi-gate identities. Those rules, phase gates,
other VOQC passes, extraction, and performance parity are outside this implementation. The
quadratic worst-case scan is intended as a transparent verified baseline. Matrix equality is
proved in Lean; no machine-checked Coq-to-Lean equivalence is claimed.
