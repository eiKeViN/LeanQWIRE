# SQIR tests

Module names below are relative to `Tests/SQIR/`.

Tests for the [fixed-register implementation](../../../SQIR/README.md).
Paths mirror implementation families; public test namespaces need not match these paths.
Each integration regression keeps one owner even when it exercises several source contracts.

| Module | Responsibility |
| --- | --- |
| `Syntax/Frontend.lean` | Accept valid nonadjacent operands; reject out-of-range operands and aliased CNOT; preserve empty and zero-width boundary behavior; round-trip every typed circuit. |
| `UnitaryOps/Relabel.lean` | Actual operand rewrites, moved phase/CNOT amplitudes, checked export, and a non-involutory cycle direction fixture. |
| `UnitarySem/Phases.lean` | Rational operand reflection, named true adjoints, S amplitudes and coherent entries, T²=S, non-involution rejection, and exact normalization. |
| `UnitarySem/Basic.lean` | Independently stated register assignments, nonadjacent CNOT matrix action, coherence, and execution-order checks. |
| `UnitarySem/PhaseEquivalence.lean` | X–S–X and S† induce equal channels while their exact matrices remain unequal; phase witnesses are explicit. |
| `UnitarySem/ProgramPhaseEquivalence.lean` | Arbitrary-real phase equivalence, exact Rz equations and the channel bridge; a coherent-control counterexample protects the relative-phase boundary. |
| `UnitarySem/Program.lean` | Arbitrary real angles, true U3 adjoints, parallel amplitudes and both coherent control branches. |
| `UnitaryOps/NativeCU.lean` | Six-instruction controlled U3; true/false and cross-control blocks; essential π control phase and spectators. |
| `UnitaryOps/NativeToffoli.lean` | The exact fifteen instructions, nonadjacent reordered controls and imaginary off-diagonal coherence. |
| `UnitaryOps/NativeLowering.lean` | A nested sequence/parallel/rename/control program really emits twenty-one bounded U3/CNOT gates, with independently stated operand order. |
| `UnitaryOps/NativeControlAt.lean` | A nonleading existing control wire, enabled/disabled operators, spectator freshness and exact 27-gate emission at unchanged register width. |
| `UnitaryOps/ProgramControlAt.lean` | Same-width control of a full structured program, with its native emission and exact row-branch operator connected to the program semantics. |
| `UnitaryOps/ProgramOperations.lean` | Actual support under structured dagger, freshness and control/inverse/repetition compatibility. |
| `DensitySem/Measurement.lean` | Bell-state branch weights and dephasing, PSD/normalized input, impossible outcomes, and reset transferring imaginary spectator coherence. |
| `DensitySem/Commands.lean`, `DensitySem/Program.lean` | True-first unequal branch weights, exact reset/set, finite repeat/while, skip cutoff and spectator coherence. |
| `NDSem.lean` | Impossible branches, unnormalized complex amplitudes, zero-input rules, and duplicate reset paths retaining total density weight two. |
| `Equivalences/Core.lean` | Nonadjacent SWAP routing, X control correction, selected real phases, exact disabled control blocks and selected CNOT target toggles. |
| `GateDecompositions/Basic.lean`, `GateDecompositions/RotationX.lean`, `GateDecompositions/MultiControlled.lean`, `GateDecompositions/MultiControlledRotations.lean`, `GateDecompositions/FourControlled.lean` | Literal optimized instruction counts and exact scalar-sensitive controlled-gate amplitudes, permutations and spectators. |
| `ExtractionGateSet/Basic.lean` | All fourteen names, native counts, arity/bounds/alias rejection, genuine inverse phase, decomposition stages and control-fuel success/failure. |
| `ExtractionGateSet/ParallelTensor.lean` | All five unary names, independent tensor powers, physical H, zero-width identity, product amplitudes and accumulated complex phases. |

Use the [SQIR validation guide](../../../SQIR/docs/Validation.md) for component builds and
independent export checks, and [whole-project validation](../../../docs/Testing.md) for final
acceptance and the project audit.

## Algorithm and QEC regressions

| Modules | Responsibility |
| --- | --- |
| `Examples/GHZ.lean` | Literal adjacent-CNOT cascade, arbitrary prefixes and untouched spectator zeros. |
| `Examples/Deutsch.lean` | All four concrete oracle words with exact global signs. |
| `Examples/BernsteinVazirani.lean` | Hidden strings with noncontiguous bits and width-zero behavior. |
| `Examples/DeutschJozsa/Basic.lean` | Promise/count/placement bridges and a concrete nonpromise input. |
| `Examples/Superdense.lean` | All four classical messages through the actual protocol. |
| `Examples/Teleport.lean` | Physical coherent and measured/reset programs, branch weights and density/ND correspondence. |
| `Examples/ThreeQubitCode/Basic.lean`, `Examples/ThreeQubitCode/PhaseFlip.lean`, `Examples/ThreeQubitCode/Channel.lean` | Actual correction words, syndrome order, imaginary logical coherence and complete logical density recovery; a negative double-flip case protects the error model. |
| `Examples/NineQubitCode/Basic.lean`, `Examples/NineQubitCode/Unitary.lean` | Generalized supported error families, arbitrary local unitary errors, syndrome normalization and logical-state recovery. |
| `Examples/QPE/QFT.lean`, `Examples/QPE/Basic.lean` | Executable reversal operands, conventional Fourier semantics and finite-binary QPE with actual controlled powers. |
| `Examples/Grover/Basic.lean`, `Examples/Grover/Padded.lean` | Rotation/success formulas, the source reflection sign and physical padded-oracle cleanup/marginal. |
| `Examples/Simon.lean` | Concrete hidden-period CNOT oracles and their sampling law. |
| `Examples/Wiesner/Basic.lean` | Encoding/decoding, mismatch probabilities and the actual measured program. |

The [example ledger](../../../SQIR/Examples/docs/Coverage.md) records source correspondence,
oracle promises and error-model boundaries.

## Shor regressions

The following paths are relative to `Tests/SQIR/Shor/` and retain their declaration namespaces.

| Modules | Responsibility |
| --- | --- |
| `NumTheory`, `Registers`, `QPEGeneral/Grid`, `ContFrac/Basic`, `Reduction/Postprocess`, `Probability`, `ContFrac/Integration` | Source-shaped modular order, endian and valid-subspace interfaces, non-dyadic nearest samples, logarithmic candidate budgets, noncoprime phase failures, source/optimized gcd extraction, actual QPE Born/PMF sampling and independent retry bounds. Integration returns factor seven of 21 from the nearest eight-bit `1/6` sample through the actual classical consumer and bit-register adapter. |
| `EulerTotient`, `OrderFinding/Orbit`, `QPEGeneral/Approximation`, `Main/ClassicalBody`, `Reduction/GoodBases`, `OrderFinding/Abstract` | Quantitative density, actual modular-multiplier native circuits, coherent Fourier eigenstates, non-dyadic general-QPE bounds, computed widths/gcd prechecks and complete native-QPE/Born/postprocessor consumers. Abstract order finding proves success at least `1/16` for the nine-CNOT multiplier at `N=15,a=2`, without an eigenvector or probability oracle. |
| `Reduction/Counting` | Exact source half-count and the failure of arbitrary involution pairing. |
| `OrderFinding/OrbitPowers` | A native replacement with different off-orbit action and identical full physical measurement law. |
| `RCIR/Native`, `RCIR/Optimized`, `Arithmetic/Ripple`, `Arithmetic/ModularAdd`, `Arithmetic/ModularSum`, `Arithmetic/Endian`, `Arithmetic/ModularMultiply`, `OrderFinding/ConstructedCircuit`, `OrderFinding/OrderRecovery` | Actual reversible/native arithmetic, complete scratch cleanup and the generic all-zero Shor constructor and order-recovery path. |
| `ExtrShor/SymbolicQPE`, `Resources`, `ExtrShor/Assembly`, `Main/Execution`, `Main/Algorithm` | Executable exact-angle realization, actual emitted resource bounds and final success/retry/output statements without an implementation premise. |
| `Main/SourceBounds` | The smallest logarithmic boundary for `sourceKappa ≤ 1/8`, the source-rate lower bound for the constructed sampler at `N=15`, and axiom reports for the source constant and legacy success/retry bounds. |

Use [Shor validation](../../../SQIR/Shor/docs/Validation.md) for focused build targets and
independent exported-program checks. The [implementation ledger](../../../SQIR/Shor/docs/Implementation.md)
records the current circuit and execution contracts.
