# SQIR tests

Tests for the [fixed-register core](../SQIR/README.md).

| Module | Responsibility |
| --- | --- |
| `Frontend.lean` | Accept valid nonadjacent operands; reject out-of-range operands and aliased CNOT; preserve empty and zero-width boundary behavior; round-trip every typed circuit. |
| `Relabel.lean` | Actual operand rewrites, moved phase/CNOT amplitudes, checked export, and a non-involutory cycle direction fixture. |
| `Phases.lean` | Rational operand reflection, named true adjoints, S amplitudes and coherent entries, T²=S, non-involution rejection, and exact normalization. |
| `Semantics.lean` | Independently stated register assignments, nonadjacent CNOT matrix action, coherence, and execution-order checks. |
| `PhaseEquivalence.lean` | X–S–X and S† induce equal channels while their exact matrices remain unequal; phase witnesses are explicit. |
| `UnitaryProgram.lean` | Arbitrary real angles, true U3 adjoints, parallel amplitudes and both coherent control branches. |
| `NativeCU.lean` | Six-instruction controlled U3; true/false and cross-control blocks; essential π control phase and spectators. |
| `NativeToffoli.lean` | The exact fifteen instructions, nonadjacent reordered controls and imaginary off-diagonal coherence. |
| `NativeLowering.lean` | A nested sequence/parallel/rename/control program really emits twenty-one bounded U3/CNOT gates, with independently stated operand order. |
| `NativeControlAt.lean` | A nonleading existing control wire, enabled/disabled operators, spectator freshness and exact 27-gate emission at unchanged register width. |
| `ProgramControlAt.lean` | Same-width control of a full structured program, with its native emission and exact row-branch operator connected to the program semantics. |

Run `lake build SQIRTests` from the repository root. The default project build also runs these
regressions and audits the transitive axiom dependencies of imported project declarations.
