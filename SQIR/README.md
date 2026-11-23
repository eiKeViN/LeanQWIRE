# SQIR programs and extraction gates

Fixed-register quantum circuits with exact complex matrix semantics. The executable named layer
supports H/X/Z, rational phase gates, S/T and their adjoints, and CNOT. The general-angle layer
supports the source's full real-angle U3 primitive, coherent control and structural operations,
with a checked lowering to native one-qubit U3/CNOT instruction lists. General programs add
measurement, classical branches, reset/set, finite repetition and bounded loops. Density and
nondeterministic pure-state semantics are linked by an exact branch-sum theorem.

| Component | Modules | Checked contract |
| --- | --- | --- |
| Named syntax and external checking | `Syntax.lean`, `Frontend.lean` | Bounded operands, distinct CNOT positions, exact rational parameters, all-or-nothing input checking, lossless export/check round-trip and genuine adjoints. |
| Matrix and density semantics | `Semantics.lean`, `Register.lean` | Actual arbitrary-position gate matrices; full-register CNOT basis permutation; disjoint commutation; execution order; exact inverses; CP and trace-preserving channels. |
| Canonical phases | `ForPhyslib/.../RationalPhase.lean` | `diag(1,exp(iπa))`, exact addition/inverse/period, normalization to `[0,2)`, and S/T/Z correspondence. |
| Gate equations and phase equivalence | `Equivalences.lean`, `HadamardDuality.lean`, `PhaseEquivalence.lean`, `ProgramPhaseEquivalence.lean`, `CoreEquivalences.lean` | Propagation/cancellation, SWAP routing and projector equations; exact versus global-phase equivalence; phase-equivalent operators induce equal channels. |
| Actual wire relabeling | `Relabel.lean` | Rewrite every named operand; preserve support, freshness, disjointness, adjoints and gate count; exact matrix equivariance. |
| General real-angle programs | `UnitaryProgram.lean`, `ProgramOperations.lean` | Explicit U3/CNOT leaves, sequential/parallel composition, controls, relabeling, register extension, repetition and dagger; full amplitude and channel contracts. |
| Native syntax and embeddings | `NativeSyntax.lean`, `NativeEmbedding.lean`, `RegisterSplit.lean` | Only bounded U3/CNOT leaves; exact bridge from named circuits; actual coordinate injection for parallel blocks and relabeling, including untouched spectator registers. |
| Native control synthesis | `NativeCU.lean`, `NativeToffoli.lean`, `NativeLowering.lean` | Six-gate controlled-U3 and fifteen-gate Toffoli; instruction-by-instruction control synthesis and lowering of complete structured programs, with exact matrix/channel correspondence. |
| Existing fresh control positions | `NativeControlAt.lean`, `ProgramControlAt.lean` | Control an existing native circuit at an unused register coordinate, preserving register width and the exact control-branch operator. |
| Measurement and general programs | `Measurement.lean`, `Program.lean`, `DensitySemantics.lean` | Full-register projectors; true-first unnormalized branches; CP/TP program channels; exact reset/set and bounded-loop semantics, retaining spectator coherence. |
| Nondeterministic branches | `NondeterministicSemantics.lean` | Nonzero projected-vector guards, relational equivalence, complete finite path enumeration and exact density sum with duplicate-path multiplicities. |
| Native named decompositions | `GateDecompositions.lean`, `RotationXDecompositions.lean`, `MultiControlledDecompositions.lean`, `MultiControlledRotations.lean`, `FourControlledDecomposition.lean` | Optimized CH/CU1/CU2/CU3/CCU1/CSWAP/CCZ, C3X/RC3X, RTX/CRTX, C3SQRTX/C4X; actual gate words with exact phases. |
| Shor algorithm | `Shor/` | Constructed reversible modular arithmetic, efficient variable-power QPE, actual native/Born factor recovery and retries, polynomial resources, executable exact-angle/QASM generation and checked external receipts; [implementation ledger](../docs/ShorCompletion.md). |
| Algorithm and QEC case studies | `Examples/` | GHZ, Deutsch/DJ/BV, communication protocols, Simon, Wiesner, physical QFT/exact QPE, full padded Grover and three-/nine-qubit correction; actual native/measurement semantics and explicit oracle contracts. |
| Extraction gate set | `ExtractionGateSet.lean` | Fourteen arity-indexed named gates; lossless operand checking; inverse, control, maps, parallel repetition and both native decomposition stages, with verified mathematical semantics. |

Import `SQIR`. Run `lake build SQIR SQIRTests` from the repository root. The default build also
runs the [whole-project axiom audit](../ProjectTests/README.md).

For named inputs, use `RawCircuit.check n` and the [VOQC cancellation pass](../VOQC/README.md).
For general real-angle programs, use `UnitaryProgram` and its `lower` function;
`UnitaryProgram.lower_correct` connects the emitted native list to the structured program's
actual unitary matrix. Native control emission produces one-qubit/CNOT instructions, retaining
the control-phase factor required for exact U3 semantics.

For measurement-based programs use `Program` and `Program.denote`. Its `.measure q t f`
constructor executes `t` on outcome true and `f` on false. `Program.Evaluates` gives reachable
unnormalized pure branches; `Program.outcomes` retains each path for its exact density sum.
For the extraction language use `Extraction.Source.check n`, then the `Extraction.Checked`
operations. Its default control computes a proved sufficient fuel bound.

## Source correspondence

Reference: [`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).

| Source responsibility | Lean counterpart |
| --- | --- |
| `SQIR/SQIR.v`: unitary syntax, U_R and standard gate shorthands, operand well-formedness | The named `Gate`/`RawGate` layer and the general-angle `UnitaryProgram`/`NativeGate` layer. |
| `SQIR/UnitarySem.v`: unitary denotation, exact equivalence and `uc_cong` | `Gate.matrix`, `Circuit.matrix`, `UnitaryProgram.matrix`, `PhaseEquivalence` and the density-channel bridge. |
| `SQIR/UnitaryOps.v`: inversion, control, iteration, mapping, cast/parallel | Genuine dagger, native CU/Toffoli control synthesis, `repeat`, actual native operand mapping, register extensions and structural lowering. |
| `SQIR/Equivalences.v`: gate propagation and cancellation identities | `Equivalences`, `HadamardDuality`, `PhaseEquivalence`, `CoreEquivalences`; consumed by the VOQC rule families and measurement proofs. |
| `SQIR/DensitySem.v`, `SQIR/NDSem.v`: general program semantics | `Program`, `DensitySemantics`, `NondeterministicSemantics`, and coordinate `Measurement` projectors. |
| `SQIR/GateDecompositions.v`: optimized named controlled gates | Native gate words and their exact arbitrary-register contracts, including the RC3X relative phase. |
| `SQIR/ExtractionGateSet.v`: extended gate IR and transforms | Checked arity-indexed extraction syntax, native lowering, inverse, control, operand maps and two decomposition stages. |

Foundations reuse Mathlib's matrices, finite equivalences and unitary groups and Physlib's
standard gates and matrix channels. General matrix transport/embedding lemmas are staged in
`ForMathlib`; phase, U3 and controlled-U3 facts are staged in `ForPhyslib`. The implementation
and regressions quantify over arbitrary register width and arbitrary complex input matrices,
including off-diagonal coherences and correlated spectators.

## Coverage and representation boundaries

The core covers the eight files of the pinned upstream `SQIR/` directory, recorded in the
[SQIR core ledger](../docs/SQIRCoreCompletion.md). The earlier unitary/GateCancellation checklist
is in [CapabilityCompletion.md](../docs/CapabilityCompletion.md). The [algorithm/QEC ledger](../docs/SQIRExamples.md) covers all non-Shor mathematical
examples, including the full nine-qubit and padded-oracle Grover contracts.
The Shor [implementation](../docs/ShorCompletion.md) discharges those modular contracts using actual generated gates and proves the complete body's success, retries and resources; it also records external execution assumptions and source-domain limits. VOQC passes and hardware mapping have their own
[completion scope](../docs/VOQCCompletion.md); external OCaml packaging remains separate.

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
