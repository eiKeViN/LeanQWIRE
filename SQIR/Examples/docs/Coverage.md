# SQIR algorithm and error-correction examples

Reference: [`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/examples).
This scope is separate from the eight-file [SQIR core](../../docs/Core.md) and
23-file [VOQC](../../../VOQC/docs/Coverage.md) ledgers. Excluding extraction helper directories,
the upstream examples contain 27 Coq files; the Shor stack accounts for 12 of them.

## GHZ, Deutsch, BV and three-qubit recovery

| Source | Lean implementation | Acceptance contract |
| --- | --- | --- |
| `ghz/GHZ.v` | `GHZ` | Actual adjacent-CNOT GHZ circuit, arbitrary prefix width within a larger zero-initialized register, exact complex state and actual native lowering. |
| `examples/Deutsch.v` | `Deutsch` | Explicit Boolean-oracle action; constant/balanced output with its exact global sign; four concrete executable Boolean oracles and native lowering. |
| `examples/BernsteinVazirani.v` | `BernsteinVazirani` | Arbitrary-width hidden-string phase-oracle contract, actual Hadamard/oracle/Hadamard circuit and exact hidden-string output; concrete gate-level realization. |
| `error-correction/Common.v`, `ThreeQubitCode.v` | `ThreeQubitCode/Basic`, `ThreeQubitCode/PhaseFlip`, `ThreeQubitCode/Channel` | Literal five-wire coherent syndrome extraction/correction, actual decomposed Toffoli instructions, exact bit/phase-flip recovery for arbitrary complex logical amplitudes; complete logical matrix recovery after tracing ancillas. |

The code uses the existing `Circuit`, `UnitaryProgram`, native lowering, coordinate gates,
and matrix-map semantics. These cases are implementation-specific and do not require
a parallel circuit semantics or new foundational staging modules.

## Other algorithm and QEC contracts

These case-study contracts use actual SQIR gate/measurement programs, not separately assumed ideal circuits.

| Source | Lean implementation | Established contract |
| --- | --- | --- |
| `examples/Utilities.v`, `DeutschJozsa.v` | `DeutschJozsa/Basic`, `DeutschJozsa/Placement`, `DeutschJozsa/Inductive` | Complete Boolean-oracle promise, exact zero-output probability `(1-2k/2^n)^2`, constant/balanced decisions; source leading/trailing target placement and inductive truth-table/count/block certificates connected by proved semantic bridges. |
| `examples/Superdense.v` | `Superdense` | Actual Bell/X/Z/decoding circuit and exact communication of both classical message bits. |
| `examples/Teleport.v` | `Teleport` | Coherent teleportation circuit, measured/reset program, arbitrary complex density matrices, four equiprobable unnormalized branches and exact nondeterministic outputs. |
| `error-correction/NineQubitCode.v` | `NineQubitCode/Block`, `NineQubitCode/PhaseWords`, `NineQubitCode/Basic`, `NineQubitCode/LocalErrors`, `NineQubitCode/Unitary`, `NineQubitCode/UnitaryChannel` | Actual block/tensor encoder and decomposed-Toffoli decoder, arbitrary same-block Z words and at most one X per block; arbitrary local 2x2 complex errors, unitary syndrome normalization, Born weights and mixed logical-state recovery after genuine ancilla partial trace. |
| `examples/QPE.v` | `QPE/QFT`, `QPE/Reversal`, `QPE/State`, `QPE/Powers`, `QPE/Basic` | Actual H/controlled-phase cascade, deterministic SWAP output reversal, exact conventional Fourier matrix and inverse; synthesized controlled powers, exact finite-binary eigenphase recovery and variable-power eigenvector equivalence. |
| `examples/Grover.v` | `Grover/Basic`, `Grover/Angle`, `Grover/Rotation`, `Grover/Search`, `Grover/Padded` | Actual recursively controlled reflection, normalized good/bad subspaces, exact alternating-sign iteration and `sin^2((2i+1)theta)` success; full padded Boolean oracle with physical kickback target, clean workspace and ancillary marginal. |
| `examples/Simon.v` | `Simon` | Exact joint amplitudes and collision-sum marginal; injective uniform distribution and hidden-period distribution supported on zero binary inner product, with probability `1/2^(n-1)`. |
| `examples/Wiesner.v` | `Wiesner/Basic`, `Wiesner/Measured` | Actual tensor X/H encoding and basis decoding; arbitrary-width exact amplitudes, matching-basis recovery and mismatch probability `2^(-d)`, including the measured program. |

Names in the implementation column are relative to `SQIR/Examples/`. The default aggregates
include all production and regression modules. Source helper lemmas are reused or reorganized
rather than copied by name. Independent checks exercise actual emitted U3/CNOT lists and the
actual nested measurement program; details belong to [Validation.md](../../docs/Validation.md).

The multi-file `DeutschJozsa`, `ThreeQubitCode`, `NineQubitCode`, `QPE`, `Grover` and `Wiesner`
families each have a same-name `.lean` import facade. Their implementation leaves import each
other directly. QFT/reversal belong to the source `QPE.v` group but remain reusable without
importing the complete QPE facade. Single-file cases remain single files. Public namespaces
such as `SQIR.Examples.QFT` and `SQIR.Examples.Grover` are unchanged by these module paths.
Tests mirror the case families under `SQIRTests/Examples/`; integration regressions keep one
home rather than being copied for every source responsibility they exercise.

## Shor stack

Shor has its own [mathematical interfaces](../../Shor/docs/Mathematics.md) and
[constructed implementation](../../Shor/docs/Implementation.md). These cover the twelve source Shor files,
including actual arithmetic, exact order recovery, the full algorithm, resource bounds and
executable export/receipt processing. See those local documents for the quantitative contracts.

## Correspondence boundaries

The proofs establish Lean circuit contracts against fixed source responsibilities, not
machine-checked Coq/Lean equivalence or file-by-file helper-lemma parity. Basis coordinate zero
is explicitly the least significant bit in external numerical fixtures. Exact state equations
retain global phase. The three-qubit codes cover identity and a single matching X or Z error;
the nine-qubit code additionally covers arbitrary single-qubit unitary errors. Neither is a
fault-tolerant syndrome-extraction implementation. Simon does not include classical hidden-string
postprocessing; Wiesner does not claim general unforgeability. General-eigenphase approximation
bounds belong to the separate Shor `QPEGeneral.v` scope; the mathematics ledger records its
proved `1/4` counterpart. General arithmetic circuits and Shor's executable export/runner interface
are implemented; external platform conformance remains the execution boundary.

The [validation guide](../../docs/Validation.md) gives commands and links to dated results.
Shor's separate ledger records the constructed algorithm, actual emitted resource bounds and
the exact source-domain/external-execution limits.
