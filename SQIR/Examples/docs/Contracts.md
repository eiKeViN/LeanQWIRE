# Algorithm and QEC contracts

These contracts concern actual SQIR gate and measurement programs. They reuse `Circuit`,
`UnitaryProgram`, native lowering, coordinate gates and matrix-map semantics. The
[source map](SourceMap.md) owns the pinned reference and source correspondence; shared
register, phase, measurement and execution-order conventions are defined by the
[SQIR contracts](../../docs/Contracts.md#representations-and-conventions).

The tables describe universal Lean results under the stated oracle, initialization and error
premises. Generic oracle promises remain hypotheses; the listed concrete gate-level realizations
supply separate closed cases. Exported finite numerical checks supplement these theorems and
do not establish cross-language equivalence.

## GHZ, Deutsch, BV and three-qubit recovery

| Case / canonical implementation | Input premises and guaranteed result |
| --- | --- |
| [GHZ](../GHZ.lean) | Actual adjacent-CNOT GHZ circuit, prefix width bounded by a larger zero-initialized register, exact complex state and actual native lowering. |
| [Deutsch](../Deutsch.lean) | Explicit Boolean-oracle action; constant/balanced output with its exact global sign; four concrete executable Boolean oracles and native lowering. |
| [Bernstein–Vazirani](../BernsteinVazirani.lean) | Arbitrary-width hidden-string phase-oracle contract, actual Hadamard/oracle/Hadamard circuit and exact hidden-string output; concrete gate-level realization. |
| [Three-qubit code](../ThreeQubitCode.lean) | Literal five-wire coherent syndrome extraction/correction, actual decomposed Toffoli instructions, exact bit/phase-flip recovery for arbitrary complex logical amplitudes; complete logical matrix recovery after tracing ancillas. |

## Other algorithm and QEC contracts

These case-study contracts use actual SQIR gate/measurement programs, not separately assumed ideal circuits.

| Case / canonical implementation | Input premises and guaranteed result |
| --- | --- |
| [Deutsch–Jozsa](../DeutschJozsa.lean) | Complete Boolean-oracle promise, exact zero-output probability `(1-2k/2^n)^2`, constant/balanced decisions; source leading/trailing target placement and inductive truth-table/count/block certificates connected by proved semantic bridges. |
| [Superdense coding](../Superdense.lean) | Actual Bell/X/Z/decoding circuit and exact communication of both classical message bits. |
| [Teleportation](../Teleport.lean) | Coherent teleportation circuit and measured/reset program transport arbitrary complex input matrices; nonzero pure inputs have four equal-weight unnormalized histories and exact nondeterministic outputs, with probability `1/4` per history for normalized inputs. Zero input has no reachable measured branch. |
| [Nine-qubit code](../NineQubitCode.lean) | Actual block/tensor encoder and decomposed-Toffoli decoder, arbitrary same-block Z words and at most one X per block; arbitrary local 2x2 complex errors, unitary syndrome normalization, Born weights and mixed logical-state recovery after genuine ancilla partial trace. |
| [QFT and QPE](../QPE.lean) | Actual H/controlled-phase cascade, deterministic SWAP output reversal, exact conventional Fourier matrix and inverse; synthesized controlled powers, exact finite-binary eigenphase recovery and variable-power eigenvector equivalence. |
| [Grover](../Grover.lean) | Actual recursively controlled reflection, normalized good/bad subspaces, exact alternating-sign iteration and `sin^2((2i+1)theta)` success; full padded Boolean oracle with physical kickback target, clean workspace and ancillary marginal. |
| [Simon](../Simon.lean) | Exact joint amplitudes and collision-sum marginal; injective uniform distribution and hidden-period distribution supported on zero binary inner product, with probability `1/2^(n-1)`. |
| [Wiesner](../Wiesner.lean) | Actual tensor X/H encoding and basis decoding; arbitrary-width exact amplitudes, matching-basis recovery and mismatch probability `2^(-d)`, including the measured program. |

## State, oracle and error boundaries

Basis coordinate zero is explicitly the least significant bit in external numerical fixtures;
Fourier integer labels and estimator adapters use their stated proved conversions. Exact state
equations retain global phase.

The three-qubit codes cover identity and a single matching X or Z error. Their arbitrary-complex
logical-amplitude and logical-matrix results retain the stated initialized ancillas and trace
those ancillas in the logical recovery theorem. The nine-qubit code additionally covers arbitrary
single-qubit complex linear errors at the state-factorization level; normalized syndrome and
Born/mixed-state recovery require a unitary physical error. Its supported discrete family permits
arbitrary same-block Z words and at most one X per block. Neither code is a fault-tolerant
syndrome-extraction implementation. The double-flip regression protects the three-qubit error boundary.

Simon establishes the sampling law under the injective or hidden-period promise and does not
include classical hidden-string postprocessing. Wiesner establishes encoding, decoding and
matching/mismatching basis probabilities; it does not claim general unforgeability.

QPE here gives exact finite-binary eigenphase recovery and the variable-power eigenvector bridge.
General-eigenphase approximation bounds belong to the separate Shor `QPEGeneral.v` scope; its
[mathematical contracts](../../Shor/docs/contracts/Mathematics.md) record the proved `1/4` counterpart.
Grover's exact iteration/success theorem retains normalized good/bad subspace premises; the full
padded-oracle contract additionally requires its physical kickback target and clean workspace.

## Source correspondence and external execution

The proofs establish Lean circuit contracts against fixed source responsibilities, not
machine-checked Coq/Lean equivalence or file-by-file helper-lemma parity. Shor's constructed
arithmetic, exact order recovery, full algorithm, emitted resource bounds and executable
export/receipt processing are covered by its separate [contracts](../../Shor/docs/Contracts.md).
External platform conformance remains an execution boundary there.

[Regressions](../../../Tests/SQIR/docs/Coverage.md#algorithm-and-qec-regressions) index independent
cases and counterexamples. The shared [validation guide](../../docs/Validation.md) specifies
commands, numerical metrics and links to revision-bound evidence.
