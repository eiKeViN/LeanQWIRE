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

## SQIR and VOQC work packages

| Pinned source responsibility | Lean implementation | Checked contract |
| --- | --- | --- |
| `SQIR/SQIR.v`: indexed unitary syntax and operand well-formedness | `SQIR/Syntax`, `Frontend` | H/X/Z/CNOT on a fixed-width register; executable bounds and distinctness checks; gate-list acceptance exactly when well-formed; lossless checking/export round trip. |
| `SQIR/UnitarySem.v`: unitary denotation | `SQIR/Register`, `Semantics` | Genuine full-register complex unitary matrices, CNOT basis action, sequential execution order, adjoint and exact matrix semantics. |
| `VOQC/UnitaryListRepresentation.v`, `VOQC/GateCancellation.v` | `VOQC/Cancellation`, `GateCancellation` | Executable search for equal involutive gates across arbitrarily many disjoint-support gates; cascading cancellation; exact matrix preservation; output is a source sublist and therefore has no more gates. |
| Matrix padding for finite registers | `ForMathlib/LinearAlgebra/Matrix/LocalUnitary` | Arbitrary finite local alphabet and coordinate set; local-unitary embedding through register splitting, multiplication/inverse laws, disjoint-coordinate commutation, and basis-permutation matrices. |

Registers are functions `Fin n → Bool`. A matrix row is an output basis assignment and a column
is an input assignment; list order is execution order, so a later gate multiplies on the left.
The operand labels do not by themselves select an integer bit-endianness convention.
The independent numerical checker uses coordinate zero as the least significant bit explicitly.

These are bounded first work packages, with independent [SQIR](../SQIR/README.md) and
[VOQC](../VOQC/README.md) READMEs. The chosen SQIR gate alphabet is H/X/Z/CNOT; arbitrary source
`U_R` rotations, phase gates, measurement/branching, extraction, and algorithm libraries are not
implemented here. The Lean internal operands are `Fin n`, with a distinctness proof for CNOT;
raw invalid inputs are rejected rather than assigned the source's zero-matrix padding semantics.
An empty Lean gate list is identity even at width zero, whereas the source's unitary `SKIP` is
`ID 0` and is not well-typed at width zero.

VOQC implements the disjoint-support cancellation subset. The source's shared-control/target
CNOT commuting rules, rotation combination, NOT propagation, and complete optimization pipeline
remain outside this package. The preservation theorem is exact unitary matrix equality and
retains global phase. A sublist theorem preserves per-instruction predicates such as allowed
operand pairs; it is not a depth, routing, or hardware-performance theorem. No cross-assistant
equivalence theorem or complete SQIR/VOQC source parity is claimed.
