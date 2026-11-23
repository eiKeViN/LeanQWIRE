# Sources and coverage

## Fixed inputs

- QWIRE/ReQWIRE: [inQWIRE/QWIRE at 6cb3e5acdf3cc7351ac839c2339f5124a160cc31](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31).
- Language: [QWIRE Practice](https://arxiv.org/abs/1803.00699).
- Ancilla assertions and reversible computation: [ReQWIRE](https://arxiv.org/abs/1901.10118).
- SQIR/VOQC: [inQWIRE/SQIR at 134fb942265091baa3e3972f78f72da41827351f](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).
- Lean and dependencies: pinned in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

## QWIRE / ReQWIRE source correspondence

| Original responsibility | Lean implementation | Checked contract |
| --- | --- | --- |
| `Contexts.v`, wire types and primitives | `Types`, `ControlledUnitary`, `Gate`, `Gates/Basic`, `Gates/Control`, `Gates/ClassicalLogic` | Bit/qubit distinction; structural wire isomorphisms; standard gates, phases, recursively nested quantum/classical controls, nondestructive measurement and destructive Boolean channels. |
| `HOASCircuits.v`, `HOASLib.v`, `TypeChecking.v` | `Frontend/Pattern`, `Program`, `Fresh` | Exact named resource patterns; uniqueness; executable routing and typed numeric selection; fresh allocation; host continuations; box/unbox and composition. |
| `DBCircuits.v` | `Frontend/DeBruijn` | First-order positional representation, host-binder elimination, exact core-lowering equality and semantic preservation in both modes. |
| `Denotation.v`, `SemanticLib.v` | `Circuit`, `Soundness`, `Classical` | Linear unnormalized density semantics; complete positivity; safe trace preservation; preservation of classical-wire block diagonality, including correlated tensor inputs. |
| `Composition.v`, `Equations.v`, repetition in `HOASLib.v` | `Context`, `Equations`, `Combinators`, `Gates/Equations` | CSLib heterogeneous contexts; substitution congruence; generic repetition and tensor-pattern lifting; sequential, tensor, structural, gate and measurement equations. |
| `UnitarySemantics.v` | `Unitary`, `Amplitude` | Syntactic dagger and both inverse laws for arbitrary unitaries; rectangular amplitude matrices for the preparation/assertion fragment; asserted density semantics equals matrix conjugation. |
| `Ancilla.v` | `Ancilla`, `Prepare`, `Soundness` | Safe/asserted equality; equivalence with asserted trace preservation and probability-one cleanup; probability bounds; register allocation and cleanup. |
| `Symmetric.v` | `Symmetric`, `Oracle/Reversible` | Corrected source-action certificates; reversible elementary syntax, dagger and inverse semantics. |
| `Oracles.v` | `Oracle/Boolean`, `Compiler`, `Network`, `Primitives`, `Physical`, `Ancilla` | Recursive compute–uncompute Boolean compilation; source and arbitrary target correctness; all scratch restored; local NOT/CNOT/Toffoli realization; coherent matrix-map contract. |
| `Arithmetic.v` | `Oracle/Arithmetic`, `ArithmeticPhysical` | Half/full adders; arbitrary-width ripple arithmetic; modular sum and carry; linear gate-count network; arbitrary target registers; carry cleanup. |
| `HOASExamples.v`, `HOASProofs.v`, `Deutsch.v`, `GHZ.v` | `Examples/` | Coin/Bell and repeated lifting; arbitrary-size GHZ and coherent share; Deutsch, typed Deutsch–Jozsa network, teleportation, superdense coding and QFT network. |
| `QASM.v`, `QASMPrinter.v`, `QASMExamples.v` | `QASM/Syntax`, `Expression`, `Export`, `Validation`, `Reversible`, `Unitary`, `Dynamic` | Full surface syntax and checked rendering; named static and recursive-control emission; closed dynamic allocation/measurement/lifting compilation with guarded outputs; raw-core reconstruction and static layout/operand proofs. |
| `Monad.v`, `Monoid.v`, matrix/tensor support | Mathlib, Physlib and CSLib | Existing algebraic and quantum interfaces reused; additions recorded in `UpstreamPlacement.md`. |

Module names in this table are relative to `QWIRE/`. Tests exercise actual frontends, emitted
instructions and circuit networks, as well as negative ancilla claims. `Validation.md` records the
final build and axiom audit; `ParityReview.md` records the independent coverage review.

## Semantic conventions

Matrices and linear maps come from Mathlib and Physlib's QuantumInfo. A classical bit has a
two-element basis and remains distinct from a qubit in the syntax. Classical compatibility forbids
coherences between distinct classical-coordinate values while allowing quantum coherences and
correlations.

Dynamic lifting consumes a classical bit and sums the outputs of its two unnormalized diagonal
branches. Safe assertions take a trace; asserted semantics selects the claimed basis outcome
without renormalization. Validity compares both linear maps on every input matrix. The statewise
probability-one and trace-preservation characterizations are proved equivalent.

Tensor association and unit factors are explicit. Structural routing preserves wire kinds.
Reversible compiler correctness includes arbitrary output targets and off-diagonal entries;
workspace cleanup is a theorem about the assembled circuit with allocation and assertions.

## Correspondence boundaries

This is a Lean reimplementation with source-level responsibility correspondence, not a Coq-to-Lean
translation or a machine-checked cross-language equivalence. Intrinsic resource typing replaces
Coq's sparse optional contexts and separate extrinsic typing derivations. The fresh allocator uses
monotone fresh names rather than recycling holes; first-order context annotations retain nominal
names at the type level.

The original repository contains admitted proofs. None are imported as axioms. Its unrestricted
source-symmetry source-noop claim has a concrete counterexample; the corrected contract and exact
finding are documented in `SourceSymmetry.md`.

QASM serialization distinguishes named static, named recursive controls, and closed dynamic circuits.
Opaque complex matrices require a supplied named elaboration; they are not automatically synthesized.
Dynamic compilation returns guarded output layouts and has a configurable finite guard-expansion
budget. Assertions are exported in safe semantics. Phase constructors require closed expressions
and explicit domain certificates. Logical output ports are part of the export result. Static
layout/instruction and raw reconstruction proofs do not establish an end-to-end theorem against an
external OpenQASM interpreter. Independent parser/numerical checks are recorded in `Validation.md`.
Original extraction helpers and notation are not Lean APIs. See `ParityReview.md` for any remaining
substantive implementation obligations; this table alone is not a claim of file-by-file theorem parity.

The QFT example reconstructs the conventional controlled-phase cascade and output reversal. The
pinned historical prototype omits controlled phases in its first two `rotations` cases; no equality
to that prototype or the discrete Fourier matrix is claimed. Deutsch–Jozsa supplies the typed
parameterized network and resource contracts; no decision theorem follows for an arbitrary supplied
oracle without its promise and semantic specification.

## SQIR and VOQC core modules

| Pinned source responsibility | Lean implementation | Checked contract |
| --- | --- | --- |
| `SQIR/SQIR.v`: unitary syntax, U_R and standard gates, operand well-formedness | `SQIR/Syntax`, `Frontend`, `UnitaryProgram`, `NativeSyntax`, `ProgramGates` | Executable rational named gates and general real-angle U3/CNOT programs; bounded operands; checked raw input and lossless export. |
| `SQIR/UnitarySem.v`: exact semantics and phase-insensitive congruence | `SQIR/Semantics`, `PhaseEquivalence`, `ProgramPhaseEquivalence` | Full complex unitary matrices; exact inverses, CP/TP density channels; an explicit unit-modulus phase witness implies equal channels without asserting exact matrix equality. |
| `SQIR/UnitaryOps.v`: control, inverse, mapping, extension, parallel and repetition | `SQIR/Relabel`, `NativeEmbedding`, `UnitaryProgram`, `NativeCU`, `NativeCnotControl`, `NativeToffoli`, `NativeLowering`, `NativeControlAt`, `ProgramControlAt`, `ProgramOperations` | Actual operand remapping; arbitrary real-angle U3; native six-gate CU and fifteen-gate Toffoli; whole-program lowering to U3/CNOT lists; fresh leading and existing same-width coherent control; exact matrix/channel correspondence. |
| `SQIR/Equivalences.v`: gate, structural and projector identities | `SQIR/Equivalences`, `HadamardDuality`, `PhaseEquivalence`, `CoreEquivalences` | Disjoint and overlapping-control CNOT identities, X control/target correction, phase propagation, scalar-correct phase conjugation, SWAP routing/symmetry and projector equations. |
| `SQIR/SQIR.v`, `DensitySem.v`: measured programs | `SQIR/Program`, `Measurement`, `DensitySemantics` | True-first measurement branches; skip, sequence, unitary embedding, reset/set and finite loops; exact arbitrary-matrix denotation, CP/TP, semantic congruence and reset two-Kraus formulas. |
| `SQIR/NDSem.v`: pure reachable branches | `SQIR/NondeterministicSemantics` | Nonzero projection/norm guard, unnormalized vectors, relational equivalence, complete path enumeration and its exact density bridge retaining multiplicity. |
| `SQIR/GateDecompositions.v`: controlled and higher controlled gates | `SQIR/GateDecompositions`, `RotationXSyntax`, `RotationXDecompositions`, `MultiControlledSyntax`, `MultiControlledDecompositions`, `MultiControlledRotations`, `FourControlledDecomposition` | Actual source optimized gate words, exact real-angle controlled U1/U2/U3 and CH, CCU1/CSWAP/CCZ, three/four-control X and controlled square-root-X; explicit RC3X relative phase. |
| `SQIR/ExtractionGateSet.v`: named gate language and transforms | `SQIR/ExtractionSyntax`, `ExtractionSemantics`, `ExtractionLowering`, `ExtractionControl`, `ExtractionFrontend`, `ExtractionNaturality`, `ExtractionFreshness`, `ExtractionMap`, `ExtractionParallelTensor` | All fourteen arity-indexed constructors, checked natural operands, round trips; inverse, mapping, repetition, native decomposition stages and fuel-controlled coherent synthesis with a proved sufficient computed bound. |
| `VOQC/UnitaryListRepresentation.v`, `VOQC/GateCancellation.v` | `VOQC/Matching`, `SourceMoves`, `SourceMatching`, `SourceMoveSemantics`, `Rewrite`, `PhaseCancellation`, `FullCancellation`, `Frontend` | All nine named source propagation families and their gap guards; deterministic unary/binary cancellation and phase fusion; exact matrix/channel preservation, nonincreasing gate count, and directed CNOT connectivity preservation for typed and raw workflows. |
| Finite-register foundations | `ForMathlib/LinearAlgebra/Matrix/LocalUnitary`, `LocalUnitaryRelabel`, `UnitaryTransport`; `ForPhyslib/QuantumInfo/States/Pure/RationalPhase`, `Rotations`, `ControlledRotations` | Generic finite-product embeddings, diagonal/permutation commutation, coordinate transport and tensor laws; exact rational phases, real U3 and native controlled-U3 matrix identities. |

Registers are functions `Fin n → Bool`. A matrix row is an output basis assignment and a column
is an input assignment; list order is execution order, so a later gate multiplies on the left.
Integer bit endianness is not implicit. The independent numerical checker explicitly uses
coordinate zero as its least significant bit.

The [SQIR core ledger](SQIRCoreCompletion.md) covers all eight files of the pinned `SQIR/`
directory. The earlier [completion checklist](CapabilityCompletion.md) covers the formerly
partial unitary and GateCancellation responsibilities. The [SQIR](../SQIR/README.md) and [VOQC](../VOQC/README.md)
READMEs identify concrete APIs. General real-angle lowering is an exact mathematical Lean
function and uses noncomputable real arithmetic; executable rational-angle checking and
optimization remain separate from floating-point extraction.

Internal operands use `Fin n` and CNOT separation proofs. Raw invalid inputs are rejected before
simplification rather than assigned the source's zero-matrix padding semantics. An empty list is
identity at width zero; the source unitary `SKIP = ID 0` is not well typed there. No unproved
identification with source integer-index bit conventions is assumed.

The full cancellation pass can construct phases and move instructions, so it preserves exact
matrices, gate count bounds and allowed CNOT edges rather than an output-sublist contract. The
separate `VOQC.cancel` inverse baseline retains its sublist theorem. Exact matrix preservation
retains global phase; `Circuit.PhaseEquivalent` records its scalar explicitly and is not used to
weaken the optimizer contract.

The general-program measurement constructor puts the true branch first, as in the source.
Branches are never renormalized. Density semantics sums both paths; nondeterministic semantics
retains exactly the nonzero projected branches. Finite path lists preserve duplicate outputs,
which is essential for their proved density-sum correspondence. The bounded-while cutoff is
skip at zero fuel and is not an unbounded-divergence semantics.

Extraction control uses explicit `Option` failure when supplied fuel is exhausted; its default
wrapper computes sufficient fuel and is proved successful for every checked body with a valid
fresh control. It lowers actual gates, with no arbitrary-matrix synthesis constructor.

The subsequent [VOQC completion ledger](VOQCCompletion.md) covers all 23 Coq source files in
`VOQC/`, including the remaining unitary/measured optimizers, gate bases, Boolean compilation,
list/LCR utilities, layout/graph/greedy modules, mapping/validation and Main workflows. The public
and regression aggregates include their actual implementations and whole-register proof contracts.

The source's `FullGateSet.v:583–585` assumes every real angle can be represented exactly as a
rational multiple of π. `VOQC/ExactRationalAngles` formally refutes this assumption using
`sqrt(2)*pi`. The Lean conversion exposes `Full.RationalDomain` and explicit `Option` failure;
all-real IBM optimization remains available, with a proved total fallback in the combined
workflow. No unchecked rounding or additional axiom replaces the source postulate.

Routing returns and verifies its final logical-to-physical frame. Generated routes are proved
to exist on connected graphs and preserve directed hardware constraints after actual native
decomposition. Widening is connected to tensoring with spectator identity. Custom callback
acceptance, exhaustive-search cost, greedy tie order and noncomputable real synthesis are
centralized in the VOQC ledger.

External OCaml extraction packaging and the repository's `examples/` algorithm libraries
remain outside these core completion scopes; the example increment is tracked separately below. These capability correspondences do not assert file-by-file lemma
parity, identical optimizer traversal output, machine-checked Coq/Lean equivalence, or hardware
cost/performance bounds.

## SQIR algorithm and QEC examples

The [example ledger](SQIRExamples.md) records completed non-Shor mathematical examples: GHZ,
Deutsch/DJ/BV, communication protocols, Simon, Wiesner, QFT/QPE, padded Grover and three-/nine-qubit codes.
These proofs use actual SQIR instructions, exact amplitudes and explicit oracle promises.
The three-qubit source helpers are expressed through basis-syndrome laws and exact H/Z
change-of-basis operators, rather than replicating every tensor-notation lemma by name.
Both complete workflows restore arbitrary logical matrices after tracing four ancillas.
The separate Shor stack has mathematical and constructed implementations described below,
including general reversible arithmetic and executable exact-angle/OpenQASM generation.

## Shor mathematical interfaces

The first Shor mathematical increment is detailed in [ShorMathematics.md](ShorMathematics.md).
It connects existing Mathlib/Physlib representations to source-shaped modular order, explicit
register/ancilla encodings, orbit Fourier eigenstates, actual arbitrary-phase QPE probabilities,
efficient finite continued fractions, checked gcd extraction and probability composition.
The source's `2m+2` candidate budget and equality of earliest/minimum validated selection are
proved. Actual native-circuit Born sampling and classical postprocessing have a per-good-base
lower bound `1/[4(log2 N+1)]` from a visible modular implementation contract. The QPE point
constant is the proved `1/4`, rather than the source's sharper `4/pi^2`; the totient bound is
stronger than the source fourth-power estimate. The ledger records exact favorable-base
counting coverage. The [implementation stage](ShorCompletion.md) additionally constructs general
reversible arithmetic, discharges those contracts in `Algorithm.success`, and proves actual native
gate/qubit bounds. Exact-angle extraction and checked external receipt execution are implemented.
The source real-entropy implementation is represented by proved fresh discrete receipt/body laws;
external backend/float/parser conformance and seed-by-seed identity remain explicit boundaries.
