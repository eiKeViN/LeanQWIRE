# ViCAR source map

The initial source baseline is [ViCAR main 6f051b9](https://github.com/inQWIRE/ViCAR/tree/6f051b9b5436712533e2db1792018f407f7aa1eb).
The coherence extension is separately pinned at
[cbba4b4](https://github.com/inQWIRE/ViCAR/tree/cbba4b4534cc5b02f15c29cd8b8ec0696994ac98)
and the independent visualizer at
[VizCaR a6333e0](https://github.com/inQWIRE/VizCaR/tree/a6333e089429459dfa70468d0b2f55d9f605267b).
These are distinct scopes; main does not contain the extension's MonoidalCoherence directory.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| Classes/Category.v: raw category, relation and laws | Classes/Category.lean | [Category semantics](Contracts.md#operations-and-laws) | Laws hold modulo the relation; exact quotient reflection |
| Classes/Category.v: functor and natural transformation | Classes/Category.lean | [Category semantics](Contracts.md#operations-and-laws) | Descent and pointwise equality reflection retain the target relation |
| Classes/Category.v: opposite, contrafunctor, bifunctor, bi-natural transformation/isomorphism | Classes/Functor.lean; native Mathlib opposites/products | [Category semantics](Contracts.md#operations-and-laws) | Raw opposite quotient is equivalent to the native opposite; two-variable descent retains raw relations |
| Classes/Monoidal.v | Classes/Monoidal.lean; Mathlib MonoidalCategory.ofTensorHom | [Tensor semantics](Contracts.md#tensor-and-structural-arrows) | Separate raw data/laws; explicit quotient structure |
| Classes/BraidedMonoidal.v and SymmetricMonoidal.v | Classes/Monoidal.lean; Mathlib BraidedCategory/SymmetricCategory | [Tensor semantics](Contracts.md#tensor-and-structural-arrows) | Inverse, naturality, both hexagons and symmetry remain proof obligations |
| Classes/CategoryAltNotations.v and small compatibility export files | ViCAR.lean; native Mathlib notation | [Category semantics](Contracts.md#operations-and-laws) | Lean scoped notation; left-first composition uses native ≫ |
| examples/TypesExample.v, RelationsExample.v, TypoidExample.v | C2 models, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Product and sum tensors must be explicitly selected |
| examples/CatExample.v, CategoryConstructions.v | C2 models/constructions, pending; native limits/cones/colimits/exponentials | [Scope](Contracts.md#scope-and-source-interpretation) | Preserve natural-isomorphism relation and pointwise raw relations |
| examples/MatrixExampleBase.v, MatrixPermBase.v, KronComm.v, KronMatrixExample.v, ZXExample.v | C3, pending | [Scope](Contracts.md#scope-and-source-interpretation) | General finite dimensions; Exact and Projective ZX kept distinct |
| GeneralLemmas.v, CategoryAutomation.v, examples/ExamplesAutomation.v | C4/C5, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Proof-producing Lean automation by responsibility, not Ltac text translation |
| MonoidalCoherence/MCDefinitions, MCmonarrlist, MCproperop, MCprocessing | C5, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Typed syntax, foliation and its correctness |
| MonoidalCoherence/MCbw, MCconsequences, MCTheory, MCautomation, UIP_facts, CatCategory | C6, pending; Mathlib Free.Coherence and monoidal tactics; C1/C2 reuse | [Scope](Contracts.md#scope-and-source-interpretation) | Reuse coherence; no UIP axiom or duplicated Cat model |
| VizCaR parsing, layouts, rendering and editor integration | C7, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Elaborated Lean structures and actual goal updates |

The source's commented experiments and feature/rig-category are outside this scope.
The older monoidal-coherence branch's extra braided-coherence experiments and TensorRocq
are separate developments. This initial scope does not include a general complete SMC
rewriting engine or a full ZX optimizer.
