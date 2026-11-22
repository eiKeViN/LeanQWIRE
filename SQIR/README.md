# SQIR unitary circuits

Fixed-register quantum circuits with exact complex matrix semantics. The executable named layer
supports H/X/Z, rational phase gates, S/T and their adjoints, and CNOT. The general-angle layer
supports the source's full real-angle U3 primitive, coherent control and structural operations,
with a checked lowering to native one-qubit U3/CNOT instruction lists.

| Component | Modules | Checked contract |
| --- | --- | --- |
| Named syntax and external checking | `Syntax.lean`, `Frontend.lean` | Bounded operands, distinct CNOT positions, exact rational parameters, all-or-nothing input checking, lossless export/check round-trip and genuine adjoints. |
| Matrix and density semantics | `Semantics.lean`, `Register.lean` | Actual arbitrary-position gate matrices; full-register CNOT basis permutation; disjoint commutation; execution order; exact inverses; CP and trace-preserving channels. |
| Canonical phases | `ForPhyslib/.../RationalPhase.lean` | `diag(1,exp(iπa))`, exact addition/inverse/period, normalization to `[0,2)`, and S/T/Z correspondence. |
| Gate equations and phase equivalence | `Equivalences.lean`, `HadamardDuality.lean`, `PhaseEquivalence.lean` | All local identities used by GateCancellation; exact versus global-phase equivalence; phase-equivalent operators induce equal channels. |
| Actual wire relabeling | `Relabel.lean` | Rewrite every named operand; preserve support, freshness, disjointness, adjoints and gate count; exact matrix equivariance. |
| General real-angle programs | `UnitaryProgram.lean` | Explicit U3/CNOT leaves, sequential/parallel composition, controls, relabeling, register extension, repetition and dagger; full amplitude and channel contracts. |
| Native syntax and embeddings | `NativeSyntax.lean`, `NativeEmbedding.lean`, `RegisterSplit.lean` | Only bounded U3/CNOT leaves; exact bridge from named circuits; actual coordinate injection for parallel blocks and relabeling, including untouched spectator registers. |
| Native control synthesis | `NativeCU.lean`, `NativeToffoli.lean`, `NativeLowering.lean` | Six-gate controlled-U3 and fifteen-gate Toffoli; instruction-by-instruction control synthesis and lowering of complete structured programs, with exact matrix/channel correspondence. |
| Existing fresh control positions | `NativeControlAt.lean` | Control an existing native circuit at an unused register coordinate, preserving register width and the exact control-branch operator. |

Import `SQIR`. Run `lake build SQIR SQIRTests` from the repository root. The default build also
runs the [whole-project axiom audit](../ProjectTests/README.md).

For named inputs, use `RawCircuit.check n` and the [VOQC cancellation pass](../VOQC/README.md).
For general real-angle programs, use `UnitaryProgram` and its `lower` function;
`UnitaryProgram.lower_correct` connects the emitted native list to the structured program's
actual unitary matrix. Native control emission produces one-qubit/CNOT instructions, retaining
the control-phase factor required for exact U3 semantics.

## Source correspondence

Reference: [`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).

| Source responsibility | Lean counterpart |
| --- | --- |
| `SQIR/SQIR.v`: unitary syntax, U_R and standard gate shorthands, operand well-formedness | The named `Gate`/`RawGate` layer and the general-angle `UnitaryProgram`/`NativeGate` layer. |
| `SQIR/UnitarySem.v`: unitary denotation, exact equivalence and `uc_cong` | `Gate.matrix`, `Circuit.matrix`, `UnitaryProgram.matrix`, `PhaseEquivalence` and the density-channel bridge. |
| `SQIR/UnitaryOps.v`: inversion, control, iteration, mapping, cast/parallel | Genuine dagger, native CU/Toffoli control synthesis, `repeat`, actual native operand mapping, register extensions and structural lowering. |
| `SQIR/Equivalences.v`: gate propagation and cancellation identities | `Equivalences`, `HadamardDuality`, `PhaseEquivalence`, consumed by all named VOQC GateCancellation rule families. |

Foundations reuse Mathlib's matrices, finite equivalences and unitary groups and Physlib's
standard gates and matrix channels. General matrix transport/embedding lemmas are staged in
`ForMathlib`; phase, U3 and controlled-U3 facts are staged in `ForPhyslib`. The implementation
and regressions quantify over arbitrary register width and arbitrary complex input matrices,
including off-diagonal coherences and correlated spectators.

## Coverage and representation boundaries

The completed scope is the unitary language, the structural/native unitary operations, and the
GateCancellation equations documented in [CapabilityCompletion.md](../docs/CapabilityCompletion.md).
Measurement, reset, general classical control flow, unrelated multi-control gate decompositions,
extraction tooling and algorithm libraries are separate work packages.

Internal positions are `Fin n`; CNOT operands carry a separation proof. Invalid named external
inputs are rejected before simplification, rather than assigned the source's zero-matrix
padding semantics. An empty list is identity even at width zero; source unitary `SKIP = ID 0`
is not well-typed there. Basis indices are labeled Boolean assignments, without an assumed
conversion to the source's integer-bit-order representation.

The rational named checker and optimizer are executable. General real-angle synthesis is an
exact mathematical Lean function using `ℝ`, and is marked `noncomputable` where real arithmetic
requires it. It is not a floating-point extractor. Matrix equality retains global phase; the
separate phase-equivalence relation records the unit-modulus scalar explicitly. Source
responsibility correspondence does not claim identical internal syntax, every source helper
lemma by name, or a machine-checked Coq-to-Lean equivalence.
