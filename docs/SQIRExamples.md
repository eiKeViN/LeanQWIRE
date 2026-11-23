# SQIR algorithm and error-correction examples

Reference: [`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/examples).
This scope is separate from the eight-file [SQIR core](SQIRCoreCompletion.md) and
23-file [VOQC](VOQCCompletion.md) ledgers. Excluding extraction helper directories,
the upstream examples contain 27 Coq files; the Shor stack accounts for 12 of them.

## Completed first increment

| Source | Lean implementation | Acceptance contract |
| --- | --- | --- |
| `ghz/GHZ.v` | `SQIR/Examples/GHZ.lean` | Actual adjacent-CNOT GHZ circuit, arbitrary prefix width within a larger zero-initialized register, exact complex state and actual native lowering. |
| `examples/Deutsch.v` | `SQIR/Examples/Deutsch.lean` | Explicit Boolean-oracle action; constant/balanced output with its exact global sign; four concrete executable Boolean oracles and native lowering. |
| `examples/BernsteinVazirani.v` | `SQIR/Examples/BernsteinVazirani.lean` | Arbitrary-width hidden-string phase-oracle contract, actual Hadamard/oracle/Hadamard circuit and exact hidden-string output; concrete gate-level realization. |
| `error-correction/Common.v`, `ThreeQubitCode.v` | `SQIR/Examples/ThreeQubitCode.lean`, `ThreeQubitPhaseFlip.lean`, `ThreeQubitChannel.lean` | Literal five-wire coherent syndrome extraction/correction, actual decomposed Toffoli instructions, exact bit/phase-flip recovery for arbitrary complex logical amplitudes; complete logical matrix recovery after tracing ancillas. |

The code uses the existing `Circuit`, `UnitaryProgram`, native lowering, coordinate gates,
and matrix-map semantics. This increment adds implementation-specific case studies without
introducing a parallel circuit semantics or new foundational staging modules.

## Non-Shor mathematical examples

The second increment completes the remaining non-Shor mathematical case-study responsibilities.
Definitions and proofs use actual SQIR gate/measurement programs, not separately assumed ideal circuits.

| Source | Lean implementation | Established contract |
| --- | --- | --- |
| `examples/Utilities.v`, `DeutschJozsa.v` | `DeutschJozsa`, `DeutschJozsaPlacement`, `DeutschJozsaInductive` | Complete Boolean-oracle promise, exact zero-output probability `(1-2k/2^n)^2`, constant/balanced decisions; source leading/trailing target placement and inductive truth-table/count/block certificates connected by proved semantic bridges. |
| `examples/Superdense.v`, `Teleport.v` | `Superdense`, `Teleport` | Actual superdense Bell/X/Z/decoding circuits; teleportation coherent circuit, measured/reset program, arbitrary complex density matrices, four equiprobable unnormalized branches and exact nondeterministic outputs. |
| `error-correction/NineQubitCode.v` | `NineQubitBlock`, `NineQubitPhaseWords`, `NineQubitCode`, `NineQubitLocalErrors`, `NineQubitUnitary`, `NineQubitUnitaryChannel` | Actual block/tensor encoder and decomposed-Toffoli decoder, arbitrary same-block Z words and at most one X per block; arbitrary local 2x2 complex errors, unitary syndrome normalization, Born weights and mixed logical-state recovery after genuine ancilla partial trace. |
| `examples/QPE.v` | `QFT`, `QFTReversal`, `QPEState`, `QPEPowers`, `QPE` | Actual H/controlled-phase cascade, deterministic SWAP output reversal, exact conventional Fourier matrix and inverse; synthesized controlled powers, exact finite-binary eigenphase recovery and variable-power eigenvector equivalence. |
| `examples/Grover.v` | `Grover`, `GroverAngle`, `GroverRotation`, `GroverSearch`, `GroverPadded` | Actual recursively controlled reflection, normalized good/bad subspaces, exact alternating-sign iteration and `sin^2((2i+1)theta)` success; full padded Boolean oracle with physical kickback target, clean workspace and ancillary marginal. |
| `examples/Simon.v` | `Simon` | Exact joint amplitudes and collision-sum marginal; injective uniform distribution and hidden-period distribution supported on zero binary inner product, with probability `1/2^(n-1)`. |
| `examples/Wiesner.v` | `Wiesner`, `WiesnerMeasured` | Actual tensor X/H encoding and basis decoding; arbitrary-width exact amplitudes, matching-basis recovery and mismatch probability `2^(-d)`, including the measured program. |

Names in the implementation column are relative to `SQIR/Examples/`. The default aggregates
include all production and regression modules. Source helper lemmas are reused or reorganized
rather than copied by name. Independent checks exercise actual emitted U3/CNOT lists and the
actual nested measurement program; details belong to [Validation.md](Validation.md).

## Shor stack

The [mathematical interfaces](ShorMathematics.md) and
[constructed implementation](ShorCompletion.md) are implemented. The complete algorithm now
derives its native-circuit sampling law and success guarantee from actual reversible arithmetic;
no modular implementation premise is supplied by the caller. The responsibilities below have
counterparts with the explicitly documented representation/resource refinements.

| Package | Source | Required contract |
| --- | --- | --- |
| Reversible modular arithmetic | `shor/RCIR.v`, `ModMult.v` | Typed/fresh reversible IR, inverse/control, actual SQIR lowering, add/compare/modular arithmetic/multiplication and scratch cleanup. |
| Approximate phase estimation | `shor/QPEGeneral.v` | Output probability bounds for arbitrary, not necessarily exactly representable eigenphases. |
| Continued fractions | `shor/ContFrac.v` | Executable bounded expansion and Legendre-style recovery from error below `1/(2q^2)`. |
| Number-theoretic reduction | `shor/NumTheory.v`, `EulerTotient.v`, `Reduction.v` | Orders, modular inverses, CRT, prime powers, totient bounds and random-base factorization reduction; reuse Mathlib. |
| Order-finding correctness | `shor/Shor.v` | Connect circuits, QPE, continued fractions and number theory; source success lower bound `kappa/(log2 N)^4`, `kappa = 4 exp(-2)/pi^2`. |
| End-to-end algorithm | `shor/ExtrShor.v`, `Main.v` | Extraction-gate circuit correspondence, execution/measurement/postprocessing/retries; returned factors are nontrivial and retry failure has the stated exponential bound under explicit input assumptions. |
| Resource bounds | `shor/Resource.v`, `ResourceShor.v` | Count actual emitted gates; source polynomial constants cannot be transferred if the decomposition strategy changes. |

Shor's external-execution counterparts are executable exact-angle/OpenQASM generation, a backend
adapter and checked receipt processing. Source OCaml/Dune files are not copied into a Lean package;
the external I/O/parser/backend boundary is documented in the implementation ledger. The source scan found no literal admitted
proofs or axioms in the 27 main files; this is not a transitive audit of their Coq dependencies.

## Correspondence boundaries

The first increment proves Lean circuit contracts against fixed source responsibilities, not
machine-checked Coq/Lean equivalence or file-by-file helper-lemma parity. Basis coordinate zero
is explicitly the least significant bit in external numerical fixtures. Exact state equations
retain global phase. The three-qubit codes cover identity and a single matching X or Z error;
the nine-qubit code additionally covers arbitrary single-qubit unitary errors. Neither is a
fault-tolerant syndrome-extraction implementation. Simon does not include classical hidden-string
postprocessing; Wiesner does not claim general unforgeability. General-eigenphase approximation
bounds belong to the separate Shor `QPEGeneral.v` scope; the mathematics ledger records its
proved `1/4` counterpart. General arithmetic circuits and Shor's executable export/runner interface
are implemented; external platform conformance remains the execution boundary.

Validation commands and results are recorded in [Validation.md](Validation.md).
Shor's separate ledger records the constructed algorithm, actual emitted resource bounds and
the exact source-domain/external-execution limits.
