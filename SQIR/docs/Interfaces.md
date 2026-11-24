# SQIR interface guide

Choose APIs and import entry points by the circuit or program capability you need.
SQIR module paths below are relative to `SQIR/`; `ForPhyslib/` paths are relative to the repository root.
Public entry points may be import facades; actual implementation homes are recorded in
[module ownership](ModuleOwnership.md).
Use `SQIR.Syntax`, `SQIR.UnitarySem`, `SQIR.UnitaryOps`, `SQIR.Equivalences`, `SQIR.DensitySem`,
`SQIR.GateDecompositions` or `SQIR.ExtractionGateSet` to import a complete family; use a leaf
such as `SQIR.UnitaryOps.NativeLowering` for a narrower dependency.

Fixed-register quantum circuits with exact complex matrix semantics. The executable named layer
supports H/X/Z, rational phase gates, S/T and their adjoints, and CNOT. The general-angle layer
supports the source's full real-angle U3 primitive, coherent control and structural operations,
with a checked lowering to native one-qubit U3/CNOT instruction lists. General programs add
measurement, classical branches, reset/set, finite repetition and bounded loops. Density and
nondeterministic pure-state semantics are linked by an exact branch-sum theorem.

| Component | Modules | Checked contract |
| --- | --- | --- |
| Named syntax and external checking | `Syntax/Basic.lean`, `Syntax/Frontend.lean` | Bounded operands, distinct CNOT positions, exact rational parameters, all-or-nothing input checking, lossless export/check round-trip and genuine adjoints. |
| Matrix and density semantics | `UnitarySem/Basic.lean`, `UnitarySem/Register.lean` | Actual arbitrary-position gate matrices; full-register CNOT basis permutation; disjoint commutation; execution order; exact inverses; CP and trace-preserving channels. |
| Canonical phases | `ForPhyslib/QuantumInfo/States/Pure/RationalPhase.lean` | `diag(1,exp(iπa))`, exact addition/inverse/period, normalization to `[0,2)`, and S/T/Z correspondence. |
| Gate equations and phase equivalence | `Equivalences/Basic.lean`, `Equivalences/HadamardDuality.lean`, `PhaseEquivalence.lean`, `UnitarySem/ProgramPhaseEquivalence.lean`, `CoreEquivalences.lean` | Propagation/cancellation, SWAP routing and projector equations; exact versus global-phase equivalence; phase-equivalent operators induce equal channels. |
| Actual wire relabeling | `UnitaryOps/Relabel.lean` | Rewrite every named operand; preserve support, freshness, disjointness, adjoints and gate count; exact matrix equivariance. |
| General real-angle programs | `UnitaryProgram.lean`, `UnitaryOps/ProgramOperations.lean` | Explicit U3/CNOT leaves, sequential/parallel composition, controls, relabeling, register extension, repetition and dagger; full amplitude and channel contracts. |
| Native syntax and embeddings | `UnitarySem/Native.lean`, `UnitaryOps/NativeEmbedding.lean`, `Syntax/RegisterSplit.lean` | Only bounded U3/CNOT leaves; exact bridge from named circuits; actual coordinate injection for parallel blocks and relabeling, including untouched spectator registers. |
| Native control synthesis | `UnitaryOps/NativeCU.lean`, `UnitaryOps/NativeToffoli.lean`, `UnitaryOps/NativeLowering.lean` | Six-gate controlled-U3 and fifteen-gate Toffoli; instruction-by-instruction control synthesis and lowering of complete structured programs, with exact matrix/channel correspondence. |
| Existing fresh control positions | `UnitaryOps/NativeControlAt.lean`, `UnitaryOps/ProgramControlAt.lean` | Control an existing native circuit at an unused register coordinate, preserving register width and the exact control-branch operator. |
| Measurement and general programs | `Measurement.lean`, `Syntax/Program.lean`, `DensitySem/Program.lean` | Full-register projectors; true-first unnormalized branches; CP/TP program channels; exact reset/set and bounded-loop semantics, retaining spectator coherence. |
| Nondeterministic branches | `NDSem.lean` | Nonzero projected-vector guards, relational equivalence, complete finite path enumeration and exact density sum with duplicate-path multiplicities. |
| Native named decompositions | `GateDecompositions/Basic.lean`, `GateDecompositions/RotationX.lean`, `GateDecompositions/MultiControlled.lean`, `GateDecompositions/MultiControlledRotations.lean`, `GateDecompositions/FourControlled.lean` | Optimized CH/CU1/CU2/CU3/CCU1/CSWAP/CCZ, C3X/RC3X, RTX/CRTX, C3SQRTX/C4X; actual gate words with exact phases. |
| Shor algorithm | `Shor/` | Constructed reversible modular arithmetic, efficient variable-power QPE, actual native/Born factor recovery and retries, polynomial resources, executable exact-angle/QASM generation and checked external receipts; [implementation ledger](../Shor/docs/Implementation.md). |
| Algorithm and QEC case studies | `Examples/` | GHZ, Deutsch/DJ/BV, communication protocols, Simon, Wiesner, physical QFT/exact QPE, full padded Grover and three-/nine-qubit correction; actual native/measurement semantics and explicit oracle contracts. |
| Extraction gate set | `ExtractionGateSet.lean` | Fourteen arity-indexed named gates; lossless operand checking; inverse, control, maps, parallel repetition and both native decomposition stages, with verified mathematical semantics. |

Import `SQIR` for the full API. See the [validation guide](Validation.md) for build,
regression and independent-check commands.

For named inputs, use `RawCircuit.check n` and the [VOQC cancellation pass](../../VOQC/README.md).
For general real-angle programs, use `UnitaryProgram` and its `lower` function;
`UnitaryProgram.lower_correct` connects the emitted native list to the structured program's
actual unitary matrix. Native control emission produces one-qubit/CNOT instructions, retaining
the control-phase factor required for exact U3 semantics.

For measurement-based programs use `Program` and `Program.denote`. Its `.measure q t f`
constructor executes `t` on outcome true and `f` on false. `Program.Evaluates` gives reachable
unnormalized pure branches; `Program.outcomes` retains each path for its exact density sum.
For the extraction language use `Extraction.Source.check n`, then the `Extraction.Checked`
operations. Its default control computes a proved sufficient fuel bound.

For source responsibilities and representation boundaries, see [core contracts](Core.md).
The [structured-program guide](../UnitaryOps/docs/Programs.md) follows syntax, semantics,
native synthesis and the channel bridge through their canonical files.
