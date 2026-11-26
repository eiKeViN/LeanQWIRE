# SQIR source map

The pinned reference is the eight files in
[`inQWIRE/SQIR/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/SQIR).
This map covers that directory's mathematical capabilities. Algorithm and QEC examples have
[their own source map](../Examples/docs/SourceMap.md), and [Shor](../Shor/docs/SourceMap.md)
has a narrower map. Other VOQC optimization passes, placement/routing and external OCaml
packaging are outside the core scope.

## Source responsibilities

Paths are relative to `SQIR/`. `X/*` means Lean implementation files under that directory and
its subdirectories, excluding documentation and the sibling `X.lean` facade.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `SQIR.v`: circuit and general-program language | `Syntax/*` | [Representations](Contracts.md#representations-and-conventions), [checked interfaces](Contracts.md#core-guarantees) | Intrinsic operands and checked raw inputs replace invalid-index zero padding. |
| `UnitarySem.v`: exact unitary interpretation | `UnitarySem/*`; reuses `Syntax/ProgramGates.lean` and `Syntax/UnitaryProgram.lean` | [Core guarantees](Contracts.md#core-guarantees), [phase boundary](Contracts.md#representation-and-source-boundaries) | Explicit Boolean register coordinates; exact and scalar phase equivalence remain distinct. |
| `UnitaryOps.v`: structural operations and synthesis | `UnitaryOps/*` | [Structured-program contracts](../UnitaryOps/docs/Contracts.md) | Actual native control emission and explicit unused-coordinate premises for same-width control. |
| `Equivalences.v`: gate equations | `Equivalences/*`; reuses `UnitarySem/PhaseEquivalence.lean` | [Gate equations](Contracts.md#core-guarantees) | Exact matrix equations retain phases; coherent control does not respect arbitrary global-phase replacement. |
| `DensitySem.v`: density programs | `DensitySem/*`; reuses `Syntax/Program.lean` | [Measurement and density semantics](Contracts.md#measurement-and-branch-semantics) | True-first, unnormalized branches; finite bounded-while cutoff remains skip. |
| `NDSem.v`: possible pure branches | `NDSem.lean`; reuses `Syntax/Program.lean` | [Nondeterministic branch semantics](Contracts.md#measurement-and-branch-semantics) | Duplicate execution paths retain multiplicity in the density bridge. |
| `GateDecompositions.v`: named native gate networks | `GateDecompositions/*` | [Decomposition guarantees](Contracts.md#core-guarantees) | Exact arbitrary-register instruction words, including essential relative phases. |
| `ExtractionGateSet.v`: specialized checked extraction IR | `ExtractionGateSet/*` | [Extraction guarantees](Contracts.md#core-guarantees), [execution boundary](Contracts.md#representation-and-source-boundaries) | Fourteen arity-indexed constructors; checked-tree control uses a proved sufficient depth bound, and both native reduction stages preserve exact semantics. |

Each implementation has one maintenance home. The extraction IR's syntax belongs to
`ExtractionGateSet/Syntax.lean`; the general syntax row does not claim a second owner.
See [architecture](Architecture.md) for shared implementations, public facades and actual
cross-group dependencies. This source map records mathematical responsibilities, not
machine-checked cross-assistant equivalence or helper-lemma parity.
