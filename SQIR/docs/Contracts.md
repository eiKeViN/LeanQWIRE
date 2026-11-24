# SQIR contracts

SQIR provides fixed-register quantum circuits and general measurement programs with exact
unitary, density and nondeterministic pure-state semantics. This page owns shared conventions,
core guarantees and representation boundaries. The [source map](SourceMap.md) owns the pinned
reference and source scope; [architecture](Architecture.md) locates APIs and import entry points.
Algorithm/QEC [contracts](../Examples/docs/Contracts.md) and [Shor contracts](../Shor/docs/Contracts.md)
have their own scopes.

## Representations and conventions

Registers are functions `Fin n → Bool`. Matrix rows are output assignments and columns are
input assignments; lists are in execution order, so a later gate multiplies on the left.
External numerical checks explicitly interpret coordinate zero as the least significant bit.
Application adapters such as Shor's estimator BE convention require their proved conversions.

Physlib's `Ket.PhaseEquiv` concerns normalized states. Circuit operator phase equivalence
therefore uses the SQIR relation and its channel bridge; it is not substituted under coherent
control. Native control and extraction synthesize actual instructions, not arbitrary matrices.

The named executable layer supports H/X/Z, exact rational phase gates, S/T and their adjoints,
and CNOT. General real-angle programs use explicit U3/CNOT leaves and structured operations;
general commands add measurement, classical branches, reset/set, finite repetition and bounded loops.

## Core guarantees

The following are universal Lean semantic theorems under the operands, state and freshness
premises of the cited interfaces. Raw-input rows additionally describe executable checking
with soundness/round-trip contracts. Independent numerical fixtures are finite evidence
specified in [validation](Validation.md), a separate axis from these theorems and source correspondence.

| Capability and canonical interface | Guaranteed result and premises |
| --- | --- |
| Named syntax and checking: [`Syntax/Basic.lean`](../Syntax/Basic.lean), [`Syntax/Frontend.lean`](../Syntax/Frontend.lean) | Intrinsically bounded operands, distinct CNOT positions and exact rational parameters; raw applications check arity, bounds and distinctness all-or-nothing; lossless export/check round-trip and genuine adjoints. |
| Full-register unitary interpretation: [`UnitarySem/Basic.lean`](../UnitarySem/Basic.lean), [`UnitarySem/Register.lean`](../UnitarySem/Register.lean) | Actual arbitrary-position gate matrices and full-register CNOT basis permutations; disjoint commutation, execution order, exact inverses and composition/tensor equations; native/structured representation bridges and named-gate denotations. |
| Canonical rational phases: [`RationalPhase.lean`](../../ForPhyslib/QuantumInfo/States/Pure/RationalPhase.lean) | `diag(1,exp(iπa))`, exact addition/inverse/period, normalization to `[0,2)`, and S/T/Z correspondence. |
| Gate equations and operator phase equivalence: [`Equivalences/`](../Equivalences.lean), [`UnitarySem/PhaseEquivalence.lean`](../UnitarySem/PhaseEquivalence.lean), [`UnitarySem/ProgramPhaseEquivalence.lean`](../UnitarySem/ProgramPhaseEquivalence.lean) | Cancellation/propagation; H/Z and X/CNOT control/target equations; shared-control/target CNOT, SWAP symmetry/routing and real-phase/projector/CNOT equations. Exact equality differs from scalar phase equivalence; arbitrary-real phase-equivalent operators induce equal channels. |
| Operand relabeling: [`UnitaryOps/Relabel.lean`](../UnitaryOps/Relabel.lean) | Rewrite every named operand; preserve support, freshness, disjointness, adjoints and gate count; exact matrix equivariance. |
| General real-angle programs: [`structured-program contracts`](../UnitaryOps/docs/Contracts.md) | Explicit U3/CNOT syntax, structural inverse/repetition/parallel/width operations, actual native lowering and exact matrix/channel correspondence. No opaque whole-register matrix constructor. |
| Native syntax and coordinate embeddings: [`UnitarySem/Native.lean`](../UnitarySem/Native.lean), [`UnitaryOps/NativeEmbedding.lean`](../UnitaryOps/NativeEmbedding.lean), [`Syntax/RegisterSplit.lean`](../Syntax/RegisterSplit.lean) | Bounded U3/CNOT leaves and the exact named/native bridge; actual coordinate injections for parallel blocks and relabeling, preserving untouched spectators. |
| Native control synthesis: [`NativeCU.lean`](../UnitaryOps/NativeCU.lean), [`NativeToffoli.lean`](../UnitaryOps/NativeToffoli.lean), [`NativeLowering.lean`](../UnitaryOps/NativeLowering.lean) | Six-gate controlled-U3 and fifteen-gate Toffoli; instruction-by-instruction control and whole-program lowering preserve exact matrices/channels, including the control-phase factor. |
| Existing fresh controls: [`NativeControlAt.lean`](../UnitaryOps/NativeControlAt.lean), [`ProgramControlAt.lean`](../UnitaryOps/ProgramControlAt.lean), [`ProgramOperations.lean`](../UnitaryOps/ProgramOperations.lean) | At an unused existing coordinate, preserve width and the exact enabled/disabled control blocks; actual native support through structured dagger and control/inverse/repetition compatibility. |
| Measurement and general programs: [`DensitySem/Measurement.lean`](../DensitySem/Measurement.lean), [`Syntax/Program.lean`](../Syntax/Program.lean), [`DensitySem/Program.lean`](../DensitySem/Program.lean) | Full-register projectors and true-first unnormalized branches; completely positive, trace-preserving denotation on every complex matrix; zero/unitary bridges and semantic equivalence/congruence; exact two-Kraus reset/set, finite repetition and bounded-loop unrolling. |
| Nondeterministic branches: [`NDSem.lean`](../NDSem.lean) | Inductive reachable unnormalized vectors; nonzero projected-vector guard equivalent to nonzero Euclidean norm; relational equivalence/congruence and measure/reset absorption. Complete finite enumeration retains duplicate paths and its density sum equals density semantics. |
| Native named decompositions: [`GateDecompositions/`](../GateDecompositions.lean) | Literal optimized CH, CU1/CU2/CU3, CCU1, CSWAP, CCZ, C3X, relative-phase RC3X, RTX/CRTX, C3SQRTX and C4X networks. Actual one-qubit U3/CNOT words have exact arbitrary-register contracts with spectator coordinates and essential scalar/relative phases. |
| Extraction gate set: [`ExtractionGateSet/`](../ExtractionGateSet.lean) | All fourteen arity-indexed constructors; lossless operand checking, inverse, operand maps, tensor-parallel repetition, controlled synthesis, named decompositions and both native U3/CNOT reductions; verified exact semantics and explicit control-fuel success/failure. Default control uses a proved sufficient fuel bound. |

## Measurement and branch semantics

Measurement is the full-register coordinate projector. It removes only coherence crossing the
selected outcome, retains spectator coherence, and sums unnormalized branch weights. Reset
uses measurement and a conditional X, rather than replacing the entire state with a basis
state. For positive semidefinite inputs, branch weights are nonnegative and bounded by the input
trace; their sum equals that trace for every complex input matrix. Normalized mixed-state
probabilities sum to one.

Nondeterministic semantics uses the source's possible-branch rule. Skip and unitary commands
still evaluate zero vectors; a measurement has no possible branch on zero input. The density
bridge sums a list of paths with multiplicities. A set of reachable vectors would lose weights
when two different paths produce the same vector.

Named decompositions produce native one-qubit U3/CNOT instructions. Their correctness is a
statement about those actual instruction lists on arbitrary registers, with spectator coordinates
and scalar phases retained. In particular, RC3X's relative phase is exposed explicitly; it is
not treated as an exact C3X gate merely because their basis permutations agree.

## Representation and source boundaries

- Intrinsic `Fin n` operands and separation proofs replace source natural-index padding and
  extrinsic well-typing. Raw input checks reject bad arity, out-of-range or duplicate operands.
  They do not assign invalid programs a zero matrix.
- Empty unitary lists are identity at width zero. The source's unitary `SKIP = ID 0` has no
  well-typing derivation at that width. General-program skip is identity in either presentation.
- Basis indices are labeled Boolean assignments. No implicit equivalence to the Coq source's
  natural-number bit order is assumed.
- All-real native synthesis is an exact mathematical function using `ℝ` and may be
  noncomputable. It does not provide a floating-point executable or an OCaml extraction build.
- Extraction control traverses the checked tree with a proved sufficient depth bound and
  flattens controlled native leaves. It preserves exact semantics; its traversal fuel and
  output gate counts are not claimed identical to the historical named-IR control routine.
- The source's bounded while has a skip cutoff at zero iterations. This is a finite unrolling,
  not a semantics of unbounded loops or divergence.
- Source correspondence is at the level of mathematical capabilities. It does not assert
  identical syntax, matching every helper lemma or tactic by name, or machine-checked
  cross-assistant equivalence. Algorithm and error-correction examples remain outside this scope.

Global phase equivalence is compositional for sequential contexts and implies channel equality.
It is not a congruence for coherent control: a formerly global scalar becomes a relative phase
between the disabled and enabled control blocks. A regression proves this distinction.

## Consumers and validation

Use `RawCircuit.check n` for named inputs and `Extraction.Source.check n` followed by
`Extraction.Checked` operations for the extraction language. `Program.denote` interprets general
programs; `.measure q t f` executes `t` on true and `f` on false. `Program.Evaluates` describes
reachable unnormalized vectors, while `Program.outcomes` retains every path for the density sum.
The [structured-program contract](../UnitaryOps/docs/Contracts.md) follows `UnitaryProgram.lower`
and its exact correctness theorem. The [VOQC entry point](../../VOQC/README.md) covers optimization
of checked named inputs.

[Regressions](../../Tests/SQIR/docs/Coverage.md) exercise these public contracts;
[validation](Validation.md) distinguishes Lean builds, the final axiom audit and independent fixture checks.
