# QWIRE source map

This map records QWIRE/ReQWIRE responsibilities from
[`inQWIRE/QWIRE@6cb3e5acdf3cc7351ac839c2339f5124a160cc31`](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31)
and their primary Lean homes. Included scope covers the typed frontends, density and unitary
semantics, ancilla handling, reversible synthesis, examples and QASM interfaces below.

This is a Lean reimplementation with source-level responsibility correspondence. Coq proof
terms, extraction helpers and notation are outside the Lean API; machine-checked cross-language
equivalence and file-by-file theorem parity are not claimed. See [contract boundaries](Contracts.md#source-correspondence-and-trust)
and the dated [source reviews](../../docs/history/SourceReviews.md) for evidence limits.

## Upstream responsibilities

Paths are relative to `QWIRE/`, except full foundational paths. `X/*` denotes Lean implementation
files in that directory and its subdirectories, excluding documentation and the sibling facade.
Explicit filenames mark partial correspondences. [Architecture](Architecture.md) explains public
group entries, shared homes and similar basenames.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `Contexts.v`, wire types and primitives | `Contexts/*` | [Typed wires and primitives](Contracts.md#representations-and-semantic-conventions) | Bit and qubit kinds remain distinct; controls retain their kinds recursively. |
| `HOASCircuits.v`, `HOASLib.v`, `TypeChecking.v` | `Frontend/Pattern.lean`, `Frontend/Program.lean`, `Frontend/Fresh.lean`, `Frontend/Renaming.lean` | [Named resource frontend](Contracts.md#frontend-and-composition) | Intrinsic typing and checked resource patterns replace sparse optional contexts and separate extrinsic typing derivations. Fresh names grow monotonically instead of recycling holes. |
| `DBCircuits.v` | `Frontend/DeBruijn.lean` | [First-order lowering](Contracts.md#frontend-and-composition) | Positional syntax eliminates host binders; nominal names remain in context type annotations. |
| `Denotation.v`, `SemanticLib.v` | `Denotation/*` | [Density and classical support](Contracts.md#density-semantics-and-ancilla-validity) | Reuses Mathlib matrices and Physlib matrix maps/channels. |
| `Composition.v`, `Equations.v`, repetition in `HOASLib.v` | `Composition/*`, `Equations/*` | [Composition and equations](Contracts.md#frontend-and-composition) | CSlib heterogeneous contexts and shared repetition/lifting implementations cover the grouped source responsibilities. |
| `UnitarySemantics.v` | `UnitarySemantics/*` | [Dagger and amplitudes](Contracts.md#unitary-and-amplitude-semantics) | Rectangular amplitudes cover preparation and assertion as well as square unitaries. |
| `Ancilla.v` | `Ancilla/*` | [Ancilla validity](Contracts.md#density-semantics-and-ancilla-validity) | Probability-one cleanup and asserted trace preservation characterize the same linear-map contract. |
| `Symmetric.v` | `Symmetric.lean` | [Corrected source symmetry](contracts/SourceSymmetry.md) | Target-independent source-action certificates replace the unrestricted admitted source-noop claim. Executable reversible syntax is separately owned by `Oracle/Reversible.lean`. |
| `Oracles.v` | `Oracle/Boolean.lean`, `Oracle/Compiler.lean`, `Oracle/Network.lean`, `Oracle/Primitives.lean`, `Oracle/Reversible.lean`, `Oracle/Physical.lean`, `Oracle/Ancilla.lean` | [Boolean synthesis and cleanup](Contracts.md#reversible-synthesis-and-workspace) | Abstract permutation realization is distinguished from actual local NOT/CNOT/Toffoli synthesis. |
| `Arithmetic.v` | `Oracle/Arithmetic/*` | [Ripple arithmetic](Contracts.md#reversible-synthesis-and-workspace) | Separates arithmetic specification, physical circuit and export adapter. |
| `HOASExamples.v`, `HOASProofs.v`, `Deutsch.v`, `GHZ.v` | `Examples/*` | [Examples and conditional interfaces](Contracts.md#examples-and-conditional-interfaces) | Definitions and proofs share their example homes; QFT reconstructs the conventional cascade rather than the defective prototype. |
| `QASM.v`, `QASMPrinter.v`, `QASMExamples.v` | `QASM/*` | [QASM export](../QASM/docs/Contracts.md) | Named static, recursive controls and closed dynamic export retain distinct result/layout and trust boundaries. |
| `Monad.v`, `Monoid.v`, matrix/tensor support | Reuses Mathlib, Physlib and CSlib; additions in `ForMathlib/` and `ForPhyslib/` | [Representations](Contracts.md#representations-and-semantic-conventions) | Genuine additions and consumers are recorded in the [Mathlib](../../ForMathlib/docs/UpstreamPlacement.md) and [Physlib](../../ForPhyslib/docs/UpstreamPlacement.md) placement records. |

Source groups express maintenance ownership; they do not impose a strict dependency layering.
Combined frontend, composition, example and QASM rows reuse representations instead of
duplicating an implementation for each source file. A new module path does not rename a Lean
constant or change its declaration namespace.
