# Ownership of cross-source modules

Source correspondence records implemented responsibilities and reused interfaces. It is not
a partition of source lines: a Lean definition has one home even when several source modules
need it. Put generic definitions below their consumers; attach representation bridges at a
layer that can import both representations. Do not duplicate a type or implementation to make
each source directory self-contained.

## Mixed files separated by actual responsibility

| Former file | Implementation homes | Boundary |
| --- | --- | --- |
| `UnitaryProgram.lean` | `Syntax/UnitaryProgram.lean`; `UnitarySem/Program.lean`; `UnitaryOps/Structural.lean`; `DensitySem/UnitaryChannel.lean` | Structured syntax and constructors; exact matrix/native bridges; adjoint/repetition/padding/control laws; CP/TP channel bridge. |
| `Measurement.lean` | `UnitaryOps/Projectors.lean`; `DensitySem/Measurement.lean` | Computational projectors, definite-coordinate vectors and X basis action precede measurement branches, probabilities and reset channels. |
| `PhaseEquivalence.lean` | `UnitarySem/PhaseEquivalence.lean`; `Equivalences/PhaseConjugation.lean` | The unit-scalar relation and generic laws precede the concrete X/phase/X rewrite. |
| `CoreEquivalences.lean` | `Equivalences/GateIdentities.lean`; `UnitaryOps/ProjectorEquations.lean` | Gate identities are separate from selected-subspace, freshness and controlled-block equations. |

Paths in this table are relative to `SQIR/`. `Syntax/` is the common language layer for the
`SQIR.v` responsibility; it avoids placing a second copy of structured syntax under each
semantic interpretation. The four former files remain public import facades with their
original declaration names. Facades import implementation leaves; implementation leaves do
not import their own facades. Internal consumers should select the smallest relevant leaf.

The projector layer deliberately does not import the density-measurement layer. Actual users
such as Boolean synthesis, error-code basis proofs and Shor initialization need X/projector
operators, not normalized mixed states or branch probabilities. Likewise the generic phase
relation is available independently of a particular gate rewrite.
For example, `VOQC/NotPropagationFrame.lean` imports the generic phase relation, while
`VOQC/NotPropagation.lean` explicitly imports the X/phase conjugation rule it actually uses.

## Coherent files with one owner and several consumers

| File | Primary source responsibility | Other appearances mean |
| --- | --- | --- |
| `Program.lean` | `SQIR.v`: general command syntax and derived commands | Density and nondeterministic semantics consume this one syntax. The file contains no density interpretation to split out. |
| `ProgramGates.lean` | `SQIR.v`: named general-program gates and basic realization contracts | Unitary semantics and gate synthesis reuse the same small gate interface; its definitions and immediate correctness lemmas stay together. |
| `ExtractionSyntax.lean` | `ExtractionGateSet.v`: the fourteen-name checked extraction IR | The general SQIR syntax row describes a related language capability, not a second owner of this specialized IR. |

These files remain in place until their owning groups are reorganized. Their users do not gain
copies. The [core ledger](Core.md) names implementation homes separately from shared interfaces.

## Qualified names in correspondence records

Use component-relative paths, and full staging paths for foundations. For example,
`VOQC/RotationBasis.lean` is a gate-language conversion, whereas
`ForPhyslib/QuantumInfo/States/Pure/RotationBasis.lean` is a quantum gate identity API.
Identical basenames alone do not identify a shared module.
