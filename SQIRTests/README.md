# SQIR tests

Tests for the [fixed-register implementation](../SQIR/README.md).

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
| `Measurement.lean` | Bell-state branch weights and dephasing, PSD/normalized input, impossible outcomes, and reset transferring imaginary spectator coherence. |
| `Program.lean`, `DensitySemantics.lean` | True-first unequal branch weights, exact reset/set, finite repeat/while, skip cutoff and spectator coherence. |
| `NondeterministicSemantics.lean` | Impossible branches, unnormalized complex amplitudes, zero-input rules, and duplicate reset paths retaining total density weight two. |
| `CoreEquivalences.lean` | Nonadjacent SWAP routing, X control correction, selected real phases, exact disabled control blocks and selected CNOT target toggles. |
| `GateDecompositions.lean`, `RotationXDecompositions.lean`, `MultiControlled.lean`, `MultiControlledRotations.lean`, `FourControlledDecomposition.lean` | Literal optimized instruction counts and exact scalar-sensitive controlled-gate amplitudes, permutations and spectators. |
| `ExtractionGateSet.lean` | All fourteen names, native counts, arity/bounds/alias rejection, genuine inverse phase, decomposition stages and control-fuel success/failure. |
| `ExtractionParallelTensor.lean` | All five unary names, independent tensor powers, physical H, zero-width identity, product amplitudes and accumulated complex phases. |

Algorithm/QEC regressions cover the literal adjacent GHZ cascade and spectator zeros; all four
Deutsch oracle words and their exact global signs; arbitrary-width BV with concrete noncontiguous
secret bits and width-zero cases; actual three-qubit correction words, syndrome order, imaginary
logical coherence and complete logical density recovery. A negative double-flip example proves
the supported error model cannot be silently widened. See [the example ledger](../docs/SQIRExamples.md).

Run `lake build SQIRTests` from the repository root. The default project build also runs these
regressions and audits the transitive axiom dependencies of imported project declarations.

The remaining non-Shor examples are checked by `DeutschJozsa`, `Superdense`, `Teleport`,
`Simon`, `Wiesner`, `NineQubitCode`, `NineQubitUnitary`, `QFT`, `QPE`, `Grover` and
`GroverPadded`. Coverage includes concrete nonpromise DJ inputs, physical teleportation
branches, actual hidden-period CNOT oracles, all generalized code error families, arbitrary
unitary syndrome normalization, executable SWAP operand lists, finite-binary QPE and the
source Grover reflection sign. The example ledger centralizes source correspondence.
