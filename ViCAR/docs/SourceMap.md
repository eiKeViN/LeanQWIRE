# ViCAR source map

The initial source baseline is [ViCAR main 6f051b9](https://github.com/inQWIRE/ViCAR/tree/6f051b9b5436712533e2db1792018f407f7aa1eb).
The coherence extension is separately pinned at
[cbba4b4](https://github.com/inQWIRE/ViCAR/tree/cbba4b4534cc5b02f15c29cd8b8ec0696994ac98)
and the independent visualizer at
[VizCaR a6333e0](https://github.com/inQWIRE/VizCaR/tree/a6333e089429459dfa70468d0b2f55d9f605267b).
These are distinct scopes; main does not contain the extension's MonoidalCoherence directory.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| ViCaR/Classes/Category.v: raw category, relation and laws | Classes/Category.lean | [Category semantics](Contracts.md#operations-and-laws) | Laws hold modulo the relation; exact quotient reflection |
| ViCaR/Classes/Category.v: functor and natural transformation/isomorphism | Classes/Category.lean; Classes/Functor.lean | [Category semantics](Contracts.md#operations-and-laws) | Descent and pointwise equality reflection retain the target relation; raw inverse naturality needs only target laws |
| ViCaR/Classes/Category.v: opposite, contrafunctor, bifunctor, bi-natural transformation/isomorphism | Classes/Functor.lean; native Mathlib opposites/products | [Category semantics](Contracts.md#operations-and-laws) | Raw opposite quotient is equivalent to the native opposite; two-variable descent retains raw relations |
| ViCaR/Classes/Monoidal.v | Classes/Monoidal.lean; Mathlib MonoidalCategory.ofTensorHom | [Tensor semantics](Contracts.md#tensor-and-structural-arrows) | Separate raw data/laws; explicit quotient structure |
| ViCaR/Classes/BraidedMonoidal.v and SymmetricMonoidal.v | Classes/Monoidal.lean; Mathlib BraidedCategory/SymmetricCategory | [Tensor semantics](Contracts.md#tensor-and-structural-arrows) | Inverse, naturality, both hexagons and symmetry remain proof obligations |
| ViCaR/Classes/CategoryAltNotations.v and small compatibility export files | ViCAR.lean; native Mathlib notation | [Category semantics](Contracts.md#operations-and-laws) | Lean scoped notation; left-first composition uses native ≫ |
| examples/TypesExample.v | Models/Types.lean; native Mathlib Monoidal.Types.Basic, Monoidal.Closed.Types, Limits.Types.Limits/Colimits | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Native product and separate sum model; source pointwise equality, distributivity and absorption |
| examples/RelationsExample.v | Models/Relations.lean; Models/RelationsSum.lean; ForMathlib/CategoryTheory/Category/RelCat/Products.lean; ForMathlib/CategoryTheory/Category/RelCat/Monoidal.lean | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Source predicates and tags bridge to native relation structures; native proofs supply product coherence, symmetry and indexed categorical products. Native coproducts extend the source scope. |
| examples/TypoidExample.v | Models/Setoids.lean | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Raw representative functions modulo target relation; limits/colimits also accept indexing data with no category laws |
| examples/CatExample.v | Models/Cat.lean; native Cat, functor categories and Pi categories | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Natural-isomorphism quotient, raw functor category modulo pointwise relation, arbitrary product categories |
| examples/CategoryConstructions.v | Constructions.lean; native Mathlib limits/cones/colimits | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Pair-specific exponential witness without terminal/global closure, universal-property interfaces and raw factorization/uniqueness modulo relation |
| examples/MatrixExampleBase.v, MatrixPermBase.v, KronComm.v, KronMatrixExample.v, ZXExample.v | C3, pending | [Scope](Contracts.md#scope-and-source-interpretation) | General finite dimensions; Exact and Projective ZX kept distinct |
| ViCaR/GeneralLemmas.v, ViCaR/CategoryAutomation.v, examples/ExamplesAutomation.v | C4/C5, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Proof-producing Lean automation by responsibility, not Ltac text translation |
| ViCaR/MonoidalCoherence/MCDefinitions, MCmonarrlist, MCproperop, MCprocessing | C5, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Typed syntax, foliation and its correctness |
| ViCaR/MonoidalCoherence/MCbw, MCconsequences, MCTheory, MCautomation, UIP_facts, CatCategory | C6, pending; Mathlib Free.Coherence and monoidal tactics; C1/C2 reuse | [Scope](Contracts.md#scope-and-source-interpretation) | Reuse coherence; no UIP axiom or duplicated Cat model |
| VizCaR parsing, layouts, rendering and editor integration | C7, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Elaborated Lean structures and actual goal updates |

The source's commented experiments and feature/rig-category are outside this scope.
The older monoidal-coherence branch's extra braided-coherence experiments and TensorRocq
are separate developments. This initial scope does not include a general complete SMC
rewriting engine or a full ZX optimizer.
