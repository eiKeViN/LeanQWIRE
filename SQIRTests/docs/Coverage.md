# SQIR tests

Module names below are relative to `SQIRTests/`.

Tests for the [fixed-register implementation](../../SQIR/README.md).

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
the supported error model cannot be silently widened. See [the example ledger](../../SQIR/Examples/docs/Coverage.md).

Run `lake build SQIRTests` from the repository root. The default project build also runs these
regressions and audits the transitive axiom dependencies of imported project declarations.

The remaining non-Shor examples are checked by `DeutschJozsa`, `Superdense`, `Teleport`,
`Simon`, `Wiesner`, `NineQubitCode`, `NineQubitUnitary`, `QFT`, `QPE`, `Grover` and
`GroverPadded`. Coverage includes concrete nonpromise DJ inputs, physical teleportation
branches, actual hidden-period CNOT oracles, all generalized code error families, arbitrary
unitary syndrome normalization, executable SWAP operand lists, finite-binary QPE and the
source Grover reflection sign. The example ledger centralizes source correspondence.

Shor mathematical foundations are exercised by `ShorOrder`, `ShorRegisters`,
`ShorSamplingGrid`, `ShorContinuedFraction`, `ShorPostprocess`, `ShorProbability` and
`ShorMathIntegration`. They cover source-shaped modular order, endian and valid-subspace
interfaces, non-dyadic nearest samples, logarithmic candidate budgets, noncoprime phase
failures, source/optimized gcd extraction, actual QPE Born/PMF sampling and independent
retry bounds. The integration theorem returns factor seven of 21 from the nearest
eight-bit `1/6` sample through the actual classical consumer, including its bit-register adapter.

`ShorTotient`, `ShorOrbit`, `ShorQPEApproximation`, `ShorClassicalBody`,
`ShorGoodBases` and `ShorAbstractOrderFinding` additionally exercise quantitative density,
actual modular-multiplier native circuits, coherent Fourier eigenstates, non-dyadic general-QPE
bounds, computed widths/gcd prechecks and complete native-QPE/Born/postprocessor consumers.
The abstract-order-finding regression proves actual success at least `1/16` for the nine-CNOT
multiplier at `N=15,a=2`, without an eigenvector or probability oracle.
`ShorGoodBaseCounting` checks the exact source half-count and the failure of arbitrary
involution pairing; `ShorOrbitPowers` checks a true native replacement with different
off-orbit action and identical full physical measurement law.

The constructed Shor stage adds `ShorReversible*`, `ShorRipple`, `ShorModularAdd`,
`ShorModularSum`, `ShorEndian`, `ShorModularMultiply`, `ShorConstructedCircuit`, `ShorOrderRecovery`,
`ShorSymbolicQPE`, `ShorResources`, `ShorAssembly`, `ShorExecution` and `ShorAlgorithm`.
These check actual reversible/native circuits, complete scratch cleanup, the generic all-zero
Shor constructor, executable exact-angle realization, actual emitted resource bounds and the
final success/retry/output statements without an implementation premise. See
[ShorCompletion.md](../../SQIR/Shor/docs/Implementation.md) for the independent exported-program validation.
