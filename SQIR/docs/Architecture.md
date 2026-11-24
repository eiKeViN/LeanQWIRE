# SQIR architecture

This guide locates representations, public imports, shared implementations and maintained
compatibility facades. Read [contracts](Contracts.md) for guarantees and premises, or the
[source map](SourceMap.md) to review pinned upstream responsibilities.

## Public entry points

Import `SQIR` for the full API. Complete-family imports are `SQIR.Syntax`, `SQIR.UnitarySem`,
`SQIR.UnitaryOps`, `SQIR.Equivalences`, `SQIR.DensitySem`, `SQIR.GateDecompositions` and
`SQIR.ExtractionGateSet`; `SQIR.NDSem` is a single-file family. Internal consumers import concrete
leaves, such as `SQIR.UnitaryOps.NativeLowering`, following their actual dependencies.

| Task | Representation / entry |
| --- | --- |
| Check named rational circuits | `Syntax/Basic.lean`, `Syntax/Frontend.lean`; `Circuit`, `RawCircuit.check` |
| Compose general real-angle unitary programs | `Syntax/UnitaryProgram.lean`; `UnitaryProgram` and the [local contract](../UnitaryOps/docs/Contracts.md) |
| Emit or interpret flat U3/CNOT instructions | `UnitarySem/Native.lean`, `UnitaryOps/NativeLowering.lean`; `NativeCircuit`, `UnitaryProgram.lower` |
| Interpret measurement and classical branches | `Syntax/Program.lean`, `DensitySem/Program.lean`, `NDSem.lean`; `Program.denote`, `Program.Evaluates`, `Program.outcomes` |
| Work with the fourteen-name extraction IR | `ExtractionGateSet/Syntax.lean`; `Extraction.Source.check`, `Extraction.Checked` |
| Work on algorithms, communication or QEC | [Examples](../Examples/README.md) |
| Work on constructed arithmetic, order finding or factoring | [Shor](../Shor/README.md) |

## Shared implementations and compatibility facades

Source correspondence records responsibilities and reused interfaces. It is not
a partition of source lines: a Lean definition has one home even when several source modules
need it. Put generic definitions below their consumers; attach representation bridges at a
layer that can import both representations. Do not duplicate a type or implementation to make
each source directory self-contained.

### Retained facade responsibilities

| Public facade | Implementation homes | Boundary |
| --- | --- | --- |
| `UnitaryProgram.lean` | `Syntax/UnitaryProgram.lean`; `UnitarySem/Program.lean`; `UnitaryOps/Structural.lean`; `DensitySem/UnitaryChannel.lean` | Structured syntax and constructors; exact matrix/native bridges; adjoint/repetition/padding/control laws; CP/TP channel bridge. |
| `Measurement.lean` | `UnitaryOps/Projectors.lean`; `DensitySem/Measurement.lean` | Computational projectors, definite-coordinate vectors and X basis action precede measurement branches, probabilities and reset channels. |
| `PhaseEquivalence.lean` | `UnitarySem/PhaseEquivalence.lean`; `Equivalences/PhaseConjugation.lean` | The unit-scalar relation and generic laws precede the concrete X/phase/X rewrite. |
| `CoreEquivalences.lean` | `Equivalences/GateIdentities.lean`; `UnitaryOps/ProjectorEquations.lean` | Gate identities are separate from selected-subspace, freshness and controlled-block equations. |

Paths in this table are relative to `SQIR/`. `Syntax/` is the common language layer for the
`SQIR.v` responsibility; it avoids placing a second copy of structured syntax under each
semantic interpretation. The four facade files retain their public imports and
original declaration names. Facades import implementation leaves; implementation leaves do
not import their own facades. Internal consumers should select the smallest relevant leaf.

The projector layer deliberately does not import the density-measurement layer. Actual users
such as Boolean synthesis, error-code basis proofs and Shor initialization need X/projector
operators, not normalized mixed states or branch probabilities. Likewise the generic phase
relation is available independently of a particular gate rewrite.
For example, `VOQC/NotPropagation/Frame.lean` imports the generic phase relation, while
`VOQC/NotPropagation/Basic.lean` explicitly imports the X/phase conjugation rule it actually uses.

### One owner and several consumers

| File | Primary source responsibility | Other appearances mean |
| --- | --- | --- |
| `Syntax/Program.lean` | `SQIR.v`: general command syntax and derived commands | Density and nondeterministic semantics consume this one syntax. The file contains no density interpretation to split out. |
| `Syntax/ProgramGates.lean` | `SQIR.v`: named general-program gates and basic realization contracts | Unitary semantics and gate synthesis reuse the same small gate interface; its definitions and immediate correctness lemmas stay together. |
| `ExtractionGateSet/Syntax.lean` | `ExtractionGateSet.v`: the fourteen-name checked extraction IR | The general SQIR syntax row describes a related language capability, not a second owner of this specialized IR. |
| `UnitaryOps/NativeSubregister.lean` | `UnitaryOps.v`: native operand embeddings and tensor action | VQO's Fourier compiler consumes the same arbitrary-placement matrix/product-state laws; it does not own a second native semantics. |

Each implementation has one owning group. Its consumers reuse that home. The
[source map](SourceMap.md) identifies primary homes and explicit reuse.

## Source families and group facades

`Syntax/` owns the `SQIR.v` language responsibility. `UnitarySem/`, `UnitaryOps/`,
`Equivalences/`, `DensitySem/`, `GateDecompositions/` and `ExtractionGateSet/` follow their
source families; `NDSem.lean` remains a single-file counterpart. A matching `X.lean` imports
the leaves of each multi-file `X/` group. Internal code imports canonical leaves, because
some low-level language files and higher realization proofs have legitimate cross-group
dependencies. Importing the whole group from such a leaf could introduce a cycle.

`UnitarySem/Native.lean` keeps the small native instruction language together with its immediate
matrix and named/native bridges. `UnitarySem/Register.lean` owns basis permutations;
`Syntax/RegisterSplit.lean` owns coordinate representations; ordered-pair operator insertion
lives in `UnitaryOps/RegisterOperators.lean`.

Algorithm families with several files similarly use `Examples/X/` plus an `Examples/X.lean`
entry point. QFT and reversal belong to `Examples/QPE/`, matching their source `QPE.v` family;
the Fourier leaf remains reusable independently of the complete QPE circuit. Tests mirror
these families under `Tests/SQIR/`, with a single home for each coherent integration regression.
The four compatibility facades above remain available; implementation leaves use the paths
listed above while public declaration namespaces remain stable.

## Qualified names in correspondence records

Use component-relative paths, and full staging paths for foundations. For example,
`VOQC/FullGateSet/RotationBasis.lean` is a gate-language conversion, whereas
`ForPhyslib/QuantumInfo/States/Pure/RotationBasis.lean` is a quantum gate identity API.
Identical basenames alone do not identify a shared module.

## Structured-program implementation

Paths below are relative to `SQIR/`; declaration names retain the `SQIR` namespace.

| Stage | Canonical implementation |
| --- | --- |
| Structured syntax and derived constructors | `Syntax/UnitaryProgram.lean` |
| Named gates and immediate realization contracts | `Syntax/ProgramGates.lean` |
| Exact structured matrices and native/program representation bridges | `UnitarySem/Program.lean` |
| Flat U3/CNOT instructions, matrices and named/native correspondence | `UnitarySem/Native.lean` |
| Adjoint, repetition, parallel placement and padding | `UnitaryOps/Structural.lean` |
| Actual native controlled-U3 and controlled-CNOT synthesis | `UnitaryOps/NativeCU.lean`, `UnitaryOps/NativeToffoli.lean`, `UnitaryOps/NativeCnotControl.lean` |
| Operand placement and whole-program lowering | `UnitaryOps/NativeEmbedding.lean`, `UnitaryOps/NativeLowering.lean` |
| Fresh same-width control and its compositional laws | `UnitaryOps/NativeControlAt.lean`, `UnitaryOps/ProgramControlAt.lean`, `UnitaryOps/ProgramOperations.lean` |
| CP/TP density-channel bridge | `DensitySem/UnitaryChannel.lean` |

`UnitaryProgram.lean` is a retained import facade. Native lowering needs both structural inverse
laws and the channel bridge; pure command syntax needs neither the lowering algorithm nor
density semantics. See the [local program contract](../UnitaryOps/docs/Contracts.md) for the
resulting semantic guarantees.

Public APIs and regressions are imported by `SQIR.lean` and `Tests/SQIR.lean`.
The [validation guide](Validation.md) describes focused checks and final whole-project acceptance.
