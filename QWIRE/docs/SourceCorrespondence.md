# QWIRE / ReQWIRE contracts and source correspondence

## QWIRE / ReQWIRE source correspondence

| Original responsibility | Lean implementation | Checked contract |
| --- | --- | --- |
| `Contexts.v`, wire types and primitives | `Contexts/Types`, `Contexts/ControlledUnitary`, `Contexts/Gate`, `Contexts/Gates/Basic`, `Contexts/Gates/Control`, `Contexts/Gates/ClassicalLogic` | Bit/qubit distinction; structural wire isomorphisms; standard gates, phases, recursively nested quantum/classical controls, nondestructive measurement and destructive Boolean channels. |
| `HOASCircuits.v`, `HOASLib.v`, `TypeChecking.v` | `Frontend/Pattern`, `Frontend/Program`, `Frontend/Fresh`, `Frontend/Renaming` | Exact named resource patterns; uniqueness; executable routing and typed numeric selection; fresh allocation; host continuations; box/unbox and composition. |
| `DBCircuits.v` | `Frontend/DeBruijn` | First-order positional representation, host-binder elimination, exact core-lowering equality and semantic preservation in both modes. |
| `Denotation.v`, `SemanticLib.v` | `Denotation/Circuit`, `Denotation/Soundness`, `Denotation/Classical` | Linear unnormalized density semantics; complete positivity; safe trace preservation; preservation of classical-wire block diagonality, including correlated tensor inputs. |
| `Composition.v`, `Equations.v`, repetition in `HOASLib.v` | `Composition/Context`, `Equations/Basic`, `Composition/Combinators`, `Equations/Gates` | CSlib heterogeneous contexts; substitution congruence; generic repetition and tensor-pattern lifting; sequential, tensor, structural, gate and measurement equations. |
| `UnitarySemantics.v` | `UnitarySemantics/Unitary`, `UnitarySemantics/Amplitude` | Syntactic dagger and both inverse laws for arbitrary unitaries; rectangular amplitude matrices for the preparation/assertion fragment; asserted density semantics equals matrix conjugation. |
| `Ancilla.v` | `Ancilla/Basic`, `Ancilla/Prepare`, `Ancilla/Characterizations` | Safe/asserted equality; equivalence with asserted trace preservation and probability-one cleanup; probability bounds; register allocation and cleanup. |
| `Symmetric.v` | `Symmetric` | Corrected source-action certificates and source-preserving conjugation/cleanup laws. The executable elementary reversible IR has its own home in `Oracle/Reversible`. |
| `Oracles.v` | `Oracle/Boolean`, `Oracle/Compiler`, `Oracle/Network`, `Oracle/Primitives`, `Oracle/Reversible`, `Oracle/Physical`, `Oracle/Ancilla` | Recursive compute–uncompute Boolean compilation; source and arbitrary target correctness; all scratch restored; local NOT/CNOT/Toffoli realization; coherent matrix-map contract. |
| `Arithmetic.v` | `Oracle/Arithmetic/Basic`, `Oracle/Arithmetic/Physical`, `Oracle/Arithmetic/Export` | Half/full adders; arbitrary-width ripple arithmetic; modular sum and carry; linear gate-count network; arbitrary target registers; carry cleanup. |
| `HOASExamples.v`, `HOASProofs.v`, `Deutsch.v`, `GHZ.v` | `Examples/HOASExamples/{Basic,RepeatedCoin}`, `Examples/GHZ/{Basic,Share}` and the single-file examples under `Examples/` | Coin/Bell and repeated lifting; arbitrary-size GHZ and coherent share; Deutsch, typed Deutsch–Jozsa network, teleportation, superdense coding and QFT network. |
| `QASM.v`, `QASMPrinter.v`, `QASMExamples.v` | `QASM/Syntax`, `QASM/Expression`, `QASM/Export`, `QASM/Validation`, `QASM/Reversible`, `QASM/Unitary`, `QASM/Dynamic` | Full surface syntax and checked rendering; named static and recursive-control emission; closed dynamic allocation/measurement/lifting compilation with guarded outputs; raw-core reconstruction and static layout/operand proofs. |
| `Monad.v`, `Monoid.v`, matrix/tensor support | Mathlib, Physlib and CSlib | Existing algebraic and quantum interfaces reused; additions recorded in [Mathlib](../../ForMathlib/docs/UpstreamPlacement.md) and [Physlib](../../ForPhyslib/docs/UpstreamPlacement.md) placement records. |

Implementation paths in this table are relative to `QWIRE/`; directory prefixes distinguish
similar basenames. Group entries such as `QWIRE.Contexts` and `QWIRE.Denotation` re-export their
implementation leaves. The [ownership record](ModuleOwnership.md) explains shared homes,
source-name exceptions and the retained `QWIRE.Soundness` facade. Public declaration namespaces
are unchanged; a new module path is not a renamed Lean constant. Tests exercise actual frontends,
emitted instructions and circuit networks, including negative ancilla claims. The [validation guide](Validation.md) gives checks and links to dated results;
[review snapshots](../../docs/history/SourceReviews.md) preserve independent coverage findings.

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
finding are documented in [SourceSymmetry](SourceSymmetry.md).

QASM serialization distinguishes named static, named recursive controls, and closed dynamic circuits.
Opaque complex matrices require a supplied named elaboration; they are not automatically synthesized.
Dynamic compilation returns guarded output layouts and has a configurable finite guard-expansion
budget. Assertions are exported in safe semantics. Phase constructors require closed expressions
and explicit domain certificates. Logical output ports are part of the export result. Static
layout/instruction and raw reconstruction proofs do not establish an end-to-end theorem against an
external OpenQASM interpreter. Independent parser/numerical checks are recorded in [validation](Validation.md).
Original extraction helpers and notation are not Lean APIs. See [the source-review snapshots](../../docs/history/SourceReviews.md) for any remaining
substantive implementation obligations; this table alone is not a claim of file-by-file theorem parity.

The QFT example reconstructs the conventional controlled-phase cascade and output reversal. The
pinned historical prototype omits controlled phases in its first two `rotations` cases; no equality
to that prototype or the discrete Fourier matrix is claimed. Deutsch–Jozsa supplies the typed
parameterized network and resource contracts; no decision theorem follows for an arbitrary supplied
oracle without its promise and semantic specification.

## Maintenance checks from source review

- Frontend changes must preserve actual lowering, both density interpretations and wire kinds.
  Host-function naturality is not assumed; `.embed` is the explicit typed core escape.
- `Network.toCircuit` is an abstract permutation realization. Physical synthesis claims use
  `Reversible` / `physicalCircuit` and their actual gate correspondence, with clean workspace
  on the prepared subspace and arbitrary coherent input matrices.
- Symmetry and cleanup changes must retain the corrected source-action condition; consult
  [the counterexample and replacement contract](SourceSymmetry.md).
- Export changes additionally follow [the QASM export contract](../QASM/docs/ExportContract.md). Closed review findings are
  historical evidence, not a list of current missing capabilities.
