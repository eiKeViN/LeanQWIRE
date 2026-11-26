# Initial unitary and GateCancellation scope

These are dated development snapshots, not the current capability specification.
Use the implementation READMEs for current contracts and local validation guides for commands.
Numerical counts and statements about then-remaining work belong to their recorded stage.

This initial completion increment covers the capabilities previously marked partial, against
[`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).
The scope is the unitary gate language, unitary circuit operations and the GateCancellation
family. The subsequent [SQIR core completion](../../SQIR/docs/SourceMap.md) extends this to measurement,
general programs, gate decompositions and the extraction gate set. The subsequent [VOQC completion](../../VOQC/docs/SourceMap.md) covers the remaining optimization passes
and hardware mapping. Algorithm case studies and external extraction packaging remain separate.

The [completion review recorded on 2026-11-22](SourceReviews.md#unitary-and-gatecancellation-completion-review-2026-11-22)
reports the implementation evidence for this historical scope and checklist.

## Unitary language and operations

| Responsibility | Required implementation and contract |
| --- | --- |
| Exact named phase gates | Rational multiples of π, S/T and inverse aliases, exact matrix entries, addition and inverse, executable canonical normalization to `[0,2)`, periodicity and semantic preservation. |
| General single-qubit gates | Real-angle source U3 matrix, explicit entries, unitarity and exact inverse; arbitrary-position register embedding. |
| Genuine circuit adjoint | Reverse execution and invert every primitive, with amplitude and channel inverse laws; existing H/X/Z/CNOT behavior retained. |
| Checked external inputs | Bounds and distinctness checks before all simplification, including rejection of invalid zero phases; exact export/check round-trip. |
| Structural operations | Parallel and repeated programs, register extension and wire relabeling, with explicit basis correspondence and semantic laws. |
| Coherent control | Correct false/true control blocks, controlled composition, and native controlled-gate emission with checked correspondence. A semantic control constructor alone does not discharge the native-emission obligation. |
| Gate equivalences | Every local equation consumed by the nine named GateCancellation propagation families below, on arbitrary complete register matrices. |

The all-real semantic program layer and the executable rational-angle optimizer layer have
different purposes: real-angle equality is not used as a runtime gate-matching decision.

## GateCancellation propagation checklist

The source's literal rule names define the checklist. Intervening gaps retain their
first-reference and noninterference guards, rather than being silently assumed empty.

| Source rule | Capability |
| --- | --- |
| `Rz_commute_rule1` | Phase through target-H/CNOT/H. |
| `Rz_commute_rule2` | Phase through CNOT/phase/CNOT. |
| `Rz_commute_rule3` | Phase through a CNOT controlled by the phase coordinate. |
| `X_commute_rule` | X through a CNOT targeting the X coordinate. |
| `CNOT_commute_rule1` | CNOT through a control-coordinate phase. |
| `CNOT_commute_rule2` | CNOT through another CNOT with a shared target. |
| `CNOT_commute_rule3` | CNOT through another CNOT with a shared control. |
| `CNOT_commute_rule4` | CNOT through the guarded H/CNOT/H pattern. |
| `CNOT_commute_rule5` | CNOT through the guarded phase/CNOT/phase swap. |

These propagators feed deterministic single-qubit and two-qubit cancellation passes, including
phase addition and identity removal. The combined entry point must be a runnable optimizer,
with exact matrix and channel preservation and a nonincreasing total gate count. Gate fusion
creates new parameters, so the deletion-only sublist theorem belongs to the separate inverse
cancellation baseline. Source/target widths, valid operands and the permitted CNOT connections
must remain explicit invariants for the full pass.

## Acceptance evidence

Each capability needs an imported Lean theorem and regression exercising the actual implementation.
The final default build includes the whole-project transitive axiom audit. Independent numerical
checks consume actual Lean-produced optimizer outputs, compare amplitudes directly, and include
negative and periodic angles, overlapping blockers, nonadjacent operations, every named source
propagation family and malformed external inputs. Source responsibility correspondence does not
claim identical Coq/Lean internal representations or identical optimizer traversal output.
