# SQIR core contracts and source correspondence

The reference is the eight files in
[`inQWIRE/SQIR/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/SQIR).
The scope is that directory's mathematical capabilities. The repository's `examples/`,
other VOQC optimization passes, placement/routing and external OCaml packaging are separate.

## Source responsibility ledger

| Pinned source | Primary implementation modules | Contract |
| --- | --- | --- |
| `SQIR.v` | `Syntax/Basic`, `Syntax/Frontend`, `Syntax/UnitaryProgram`, `Syntax/ProgramGates`, `Syntax/Program`, `Syntax/RegisterSplit` | Real U3/CNOT and named gates; intrinsically bounded operands; checked raw applications with arity, bounds and distinctness; general skip/sequence/unitary/measurement programs; reset, set, finite repetition and bounded while; shared register-coordinate representations. |
| `UnitarySem.v` | `UnitarySem/Basic`, `UnitarySem/Register`, `UnitarySem/Native`, `UnitarySem/Program`, `UnitarySem/PhaseEquivalence`, `UnitarySem/ProgramPhaseEquivalence` | Exact full-register unitary matrices, basis permutations, native/structured representation bridges, composition/inverse/tensor equations, named-gate denotations, exact equivalence and scalar phase equivalence for arbitrary real-angle programs, and their density-channel connection. |
| `UnitaryOps.v` | `UnitaryOps/NativeCU`, `UnitaryOps/NativeToffoli`, `UnitaryOps/NativeCnotControl`, `UnitaryOps/NativeLowering`, `UnitaryOps/NativeControlAt`, `UnitaryOps/ProgramControlAt`, `UnitaryOps/ProgramOperations`, `UnitaryOps/Structural`, `UnitaryOps/Relabel`, `UnitaryOps/NativeEmbedding`, `UnitaryOps/RegisterOperators`, `UnitaryOps/Projectors`, `UnitaryOps/ProjectorEquations` | Actual native inverse/control emission; fresh existing control positions; exact native support through structured dagger; control/inverse/repetition compatibility; projectors and classical subspaces; exact enabled/disabled control blocks; operand maps, register extension and parallel composition. |
| `Equivalences.v` | `Equivalences/Basic`, `Equivalences/HadamardDuality`, `Equivalences/GateIdentities`, `Equivalences/PhaseConjugation` | Gate cancellation/propagation equations, H/Z, X on CNOT control/target, shared-control/target CNOT, SWAP symmetry/routing, and real-phase/projector/CNOT equations. Exact matrix equality and equality up to phase stay distinct. |
| `DensitySem.v` | `DensitySem/UnitaryChannel`, `DensitySem/Measurement`, `DensitySem/Program` | True-first unnormalized measurement branches; completely positive, trace-preserving program denotation on every complex matrix; zero and unitary bridges; semantic equivalence/congruence; exact two-Kraus reset/set, repetition and bounded-loop unrolling. |
| `NDSem.v` | `NDSem` | Inductive reachable unnormalized vectors, nonzero projected-branch guard equivalent to nonzero Euclidean norm; relational equivalence/congruence and measure/reset absorption. Finite outcome enumeration retains duplicate paths and its density sum equals density semantics. |
| `GateDecompositions.v` | `GateDecompositions/Basic`, `GateDecompositions/RotationXSyntax`, `GateDecompositions/RotationX`, `GateDecompositions/MultiControlledSyntax`, `GateDecompositions/MultiControlled`, `GateDecompositions/MultiControlledRotations`, `GateDecompositions/FourControlled` | Literal native CH, CU1/CU2/CU3, CCU1, CSWAP, CCZ, C3X, relative-phase RC3X, RTX/CRTX, C3SQRTX and C4X networks; exact arbitrary-register semantic contracts and essential relative phases. |
| `ExtractionGateSet.v` | `ExtractionGateSet/Syntax`, `ExtractionGateSet/Lowering`, `ExtractionGateSet/Semantics`, `ExtractionGateSet/Control`, `ExtractionGateSet/Frontend`, `ExtractionGateSet/Freshness`, `ExtractionGateSet/Naturality`, `ExtractionGateSet/Map`, `ExtractionGateSet/Parallel`, `ExtractionGateSet/ParallelTensor` | All fourteen arity-indexed gate constructors; checked applications; inverse, operand maps, tensor-parallel repetition, controlled synthesis, named decompositions and both reductions to native U3/CNOT; exact semantic correspondence and explicit control-fuel behavior. |

Each row names primary implementation homes. Density/ND interpretations reuse `Syntax/Program`;
unitary interpretation and gate equations reuse the syntax/gates and generic phase relation.
`ExtractionGateSet/Syntax` belongs to the specialized extraction IR. The [ownership record](ModuleOwnership.md)
explains splits, shared consumers and the retained public import facades.

Module names are relative to `SQIR/`. The seven multi-file families have matching import facades
(`SQIR.Syntax`, `SQIR.UnitarySem`, `SQIR.UnitaryOps`, `SQIR.Equivalences`, `SQIR.DensitySem`,
`SQIR.GateDecompositions`, `SQIR.ExtractionGateSet`); `SQIR.NDSem` is a single-file family.
Implementation leaves import other leaves, preserving the actual dependency order rather than
assuming that source families are independent. Declaration namespaces such as `SQIR.UnitaryProgram`
are unchanged by file placement. Public APIs and regressions are imported by `SQIR.lean`
and `SQIRTests.lean`; the default build includes the whole-project transitive axiom audit.
See the [validation guide](Validation.md) for commands and links to dated evidence.

## Semantic acceptance

Measurement is the full-register coordinate projector. It removes only coherence crossing the
selected outcome, retains spectator coherence, and sums unnormalized branch weights. Reset
uses measurement and a conditional X, rather than replacing the entire state with a basis
state. Branch probabilities are nonnegative, bounded by the input trace, and sum to one for
normalized mixed states.

Nondeterministic semantics uses the source's possible-branch rule. Skip and unitary commands
still evaluate zero vectors; a measurement has no possible branch on zero input. The density
bridge sums a list of paths with multiplicities. A set of reachable vectors would lose weights
when two different paths produce the same vector.

Named decompositions produce native one-qubit U3/CNOT instructions. Their correctness is a
statement about those actual instruction lists on arbitrary registers, with spectator coordinates
and scalar phases retained. In particular, RC3X's relative phase is exposed explicitly; it is
not treated as an exact C3X gate merely because their basis permutations agree.

## Representation boundaries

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

## Register and proof-interface conventions

Registers are functions `Fin n → Bool`. Matrix rows are output assignments and columns are
input assignments; lists are in execution order, so a later gate multiplies on the left.
External numerical checks explicitly interpret coordinate zero as the least significant bit.
Application adapters such as Shor's estimator BE convention require their proved conversions.

Physlib's `Ket.PhaseEquiv` concerns normalized states. Circuit operator phase equivalence
therefore uses the SQIR relation and its channel bridge; it is not substituted under coherent
control. Native control and extraction synthesize actual instructions, not arbitrary matrices.
