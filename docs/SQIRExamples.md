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

## Remaining mathematical work packages

These rows are a roadmap, not completion claims. Existing QWIRE examples can inform reuse,
but do not discharge SQIR-specific circuit and semantic obligations.

| Package | Source | Required contract |
| --- | --- | --- |
| Deutsch–Jozsa | `examples/Utilities.v`, `DeutschJozsa.v` | Oracle promise and counting; zero-output probability `(1 - 2k/2^n)^2`; constant/balanced decision; explicitly account for the source inductive oracle representation. |
| Communication protocols | `examples/Superdense.v`, `Teleport.v` | Classical decoding of superdense messages; actual teleportation under unitary, density and nondeterministic semantics, including measurement branches. |
| Nine-qubit Shor code | `error-correction/NineQubitCode.v` | Actual encoding/recovery/decoding, structural multi-error families and arbitrary single-qubit unitary errors; logical state and Born-probability preservation. Discrete Pauli enumeration alone is insufficient. |
| QFT and exact QPE | `examples/QPE.v` | Actual QFT and reversal, Fourier semantics, controlled powers, exact finite-bit eigenphase recovery and variable-power circuit equivalence. |
| Grover | `examples/Grover.v` | Actual diffusion circuit and two-dimensional good/bad evolution; success probability `sin^2((2i+1)theta)`, retaining padded oracle contracts and nonempty good/bad assumptions. |
| Simon | `examples/Simon.v` | Injective uniform distribution; hidden-string output distribution supported on `s dot x = 0`. The source does not prove classical postprocessing recovers the hidden string. |
| Wiesner | `examples/Wiesner.v` | Tensor encoding/decoding; correct probability one for matching bases and `2^(-d)` for `d` mismatches. No general unforgeability claim. |

## Shor stack

| Package | Source | Required contract |
| --- | --- | --- |
| Reversible modular arithmetic | `shor/RCIR.v`, `ModMult.v` | Typed/fresh reversible IR, inverse/control, actual SQIR lowering, add/compare/modular arithmetic/multiplication and scratch cleanup. |
| Approximate phase estimation | `shor/QPEGeneral.v` | Output probability bounds for arbitrary, not necessarily exactly representable eigenphases. |
| Continued fractions | `shor/ContFrac.v` | Executable bounded expansion and Legendre-style recovery from error below `1/(2q^2)`. |
| Number-theoretic reduction | `shor/NumTheory.v`, `EulerTotient.v`, `Reduction.v` | Orders, modular inverses, CRT, prime powers, totient bounds and random-base factorization reduction; reuse Mathlib. |
| Order-finding correctness | `shor/Shor.v` | Connect circuits, QPE, continued fractions and number theory; source success lower bound `kappa/(log2 N)^4`, `kappa = 4 exp(-2)/pi^2`. |
| End-to-end algorithm | `shor/ExtrShor.v`, `Main.v` | Extraction-gate circuit correspondence, execution/measurement/postprocessing/retries; returned factors are nontrivial and retry failure has the stated exponential bound under explicit input assumptions. |
| Resource bounds | `shor/Resource.v`, `ResourceShor.v` | Count actual emitted gates; source polynomial constants cannot be transferred if the decomposition strategy changes. |

`ghz/ExtrGHZ.v`, GHZ/Shor extraction helpers, OCaml/Dune/QASM packaging and runtime performance
remain a separate external-execution work package. The source scan found no literal admitted
proofs or axioms in the 27 main files; this is not a transitive audit of their Coq dependencies.

## Correspondence boundaries

The first increment proves Lean circuit contracts against fixed source responsibilities, not
machine-checked Coq/Lean equivalence or file-by-file helper-lemma parity. Basis coordinate zero
is explicitly the least significant bit in external numerical fixtures. Exact state equations
retain global phase. The three-qubit codes cover identity and a single matching X or Z error;
they do not correct arbitrary single-qubit errors or constitute a fault-tolerant syndrome-extraction
implementation. Larger algorithm, nine-qubit-code and Shor packages above remain open.

The default build checks all six production and six regression modules in this increment.
Validation commands and results are recorded in [Validation.md](Validation.md).
Suggested next increment: Deutsch–Jozsa and SQIR communication protocols; then nine-qubit
QEC and QFT/QPE, with Shor number theory and continued fractions independently parallelizable.
