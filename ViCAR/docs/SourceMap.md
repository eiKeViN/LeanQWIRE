# ViCAR source map

The initial source baseline is [ViCAR main 6f051b9](https://github.com/inQWIRE/ViCAR/tree/6f051b9b5436712533e2db1792018f407f7aa1eb).
The coherence extension is separately pinned at
[cbba4b4](https://github.com/inQWIRE/ViCAR/tree/cbba4b4534cc5b02f15c29cd8b8ec0696994ac98)
and the independent visualizer at
[VizCaR a6333e0](https://github.com/inQWIRE/VizCaR/tree/a6333e089429459dfa70468d0b2f55d9f605267b).
These are distinct scopes; main does not contain the extension's MonoidalCoherence directory.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| ViCaR/Classes/Category.v: raw category, relation and laws | Classes/Category.lean; Classes/Category/Native.lean | [Category semantics](Contracts.md#operations-and-laws) | Laws hold modulo the relation; exact quotient reflection and native equality/congruence adapter equivalences |
| ViCaR/Classes/Category.v: functor and natural transformation/isomorphism | Classes/Category.lean; Classes/Functor.lean | [Category semantics](Contracts.md#operations-and-laws) | Descent and pointwise equality reflection retain the target relation; raw inverse naturality needs only target laws |
| ViCaR/Classes/Category.v: opposite, contrafunctor, bifunctor, bi-natural transformation/isomorphism | Classes/Functor.lean; native Mathlib opposites/products | [Category semantics](Contracts.md#operations-and-laws) | Raw opposite quotient is equivalent to the native opposite; two-variable descent retains raw relations |
| ViCaR/Classes/Monoidal.v | Classes/Monoidal.lean; Mathlib MonoidalCategory.ofTensorHom | [Tensor semantics](Contracts.md#tensor-and-structural-arrows) | Separate raw data/laws; explicit quotient structure |
| ViCaR/Classes/BraidedMonoidal.v and SymmetricMonoidal.v | Classes/Monoidal.lean; Mathlib BraidedCategory/SymmetricCategory | [Tensor semantics](Contracts.md#tensor-and-structural-arrows) | Inverse, naturality, both hexagons and symmetry remain proof obligations |
| ViCaR/Classes/CategoryAltNotations.v and small compatibility export files | ViCAR.lean; native Mathlib notation | [Category semantics](Contracts.md#operations-and-laws) | Lean scoped notation; left-first composition uses native ≫ |
| examples/TypesExample.v | Models/Types.lean; native Mathlib Monoidal.Types.Basic, Monoidal.Closed.Types, Limits.Types.Limits/Colimits | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Native product and separate sum model; source pointwise equality, distributivity and absorption |
| examples/RelationsExample.v | Models/Relations.lean; Models/RelationsSum.lean; ForMathlib/CategoryTheory/Category/RelCat/Products.lean; ForMathlib/CategoryTheory/Category/RelCat/Monoidal.lean | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Source predicates and tags bridge to native relation structures; native proofs supply product coherence, symmetry and indexed categorical products. Native coproducts extend the source scope. |
| examples/TypoidExample.v | Models/Setoids.lean; Models/Setoids/Quotient.lean; ForMathlib/Order/Setoid/Map.lean; ForMathlib/Order/Setoid/Sum.lean | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Shared representative maps and setoid constructions; retained raw-index (co)limits; quotient interpretation and native small (co)limits extend the port |
| examples/CatExample.v | Models/Cat.lean; Classes/Category/Pi.lean; Classes/Functor/{Category,Quotient}.lean; ForMathlib/CategoryTheory/Category/Cat/NatIso.lean | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Shared natural-isomorphism quotient and object-equivalence semantics; generic target-law-only raw functor categories, native functor-category equivalence and indexed raw products; source aliases retained |
| examples/CategoryConstructions.v | Constructions.lean; ForMathlib/CategoryTheory/Limits/Shapes/Exponential.lean; native Mathlib (co)limits | [Concrete models](Contracts.md#concrete-models-and-universal-constructions) | Pair-specific exponentials with representability/naturality; source input order and raw factorization remain explicit |
| examples/MatrixExampleBase.v | Models/Matrix.lean; native Matrix arithmetic, conjugate transpose, trace, sums and `fromBlocks` | [Matrix indices](contracts/MatrixZX.md#matrix-indices-and-structural-maps) | Finite-index equality replaces bounded equality and out-of-range obligations; standard block sums retain the source's correctly parsed lower-right guard |
| examples/MatrixPermBase.v | Native `Matrix.single`, `matrix_eq_sum_single`, `ext_of_mulVec_single`, `ext_iff_mulVec`; `PEquiv.toMatrix_toPEquiv_mul`, `mul_toMatrix_toPEquiv`, `toMatrix_symm`, `toMatrix_trans` | [Matrix indices](contracts/MatrixZX.md#matrix-indices-and-structural-maps) | Typed basis/permutation extensionality replaces bounded entry and arithmetic rotation bookkeeping. Native source-by-target graph matrices act on columns by pullback, so a basis label follows the inverse permutation; row action follows the forward permutation. The source's forward column-basis action uses the inverse graph matrix. |
| examples/KronComm.v | ForMathlib/LinearAlgebra/Matrix/Kronecker.lean; native `Matrix.vec_transpose`, `vec_inj`, `vec_add`, `vec_sum`, `single_kronecker_single`, `kronecker_mulVec_vec`, `trace_mul_comm`, `trace_mul_cycle`, `trace_transpose`, `trace_kronecker` | [Matrix indices](contracts/MatrixZX.md#matrix-indices-and-structural-maps) | Rectangular swap naturality, swap-trace contractions and column vectorization on product indices; native trace/basis formulas replace flattened numeric gcd/division helpers |
| examples/KronMatrixExample.v | Models/Matrix.lean; ForMathlib/CategoryTheory/Monoidal/Mat.lean | [Matrix indices](contracts/MatrixZX.md#matrix-indices-and-structural-maps) | Native finite matrices with closed Kronecker monoidal, braided and symmetric laws; source natural-number multiplication/casts use coherent product-index equivalences |
| examples/ZXExample.v | Models/ZX/*; Models/MatrixProjective.lean; existing VyZX semantics/permutations | [ZX and interpretation](contracts/MatrixZX.md#zx-relations-and-boundary-transports) | Both Exact and nonzero-scalar Projective consumers; closed laws, actual block swaps/casts, tensor bifunctor and braiding bi-natural isomorphism, faithful matrix interpretations. Retain VyZX's forward wire-permutation convention rather than the source's pullback-index naming; automation remains C4/C6 |
| ViCaR/GeneralLemmas.v, ViCaR/CategoryAutomation.v, examples/ExamplesAutomation.v | C4/C5, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Proof-producing Lean automation by responsibility, not Ltac text translation |
| ViCaR/MonoidalCoherence/MCDefinitions, MCmonarrlist, MCproperop, MCprocessing | C5, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Typed syntax, foliation and its correctness |
| ViCaR/MonoidalCoherence/MCbw, MCconsequences, MCTheory, MCautomation, UIP_facts, CatCategory | C6, pending; Mathlib Free.Coherence and monoidal tactics; C1/C2 reuse | [Scope](Contracts.md#scope-and-source-interpretation) | Reuse coherence; no UIP axiom or duplicated Cat model |
| VizCaR parsing, layouts, rendering and editor integration | C7, pending | [Scope](Contracts.md#scope-and-source-interpretation) | Elaborated Lean structures and actual goal updates |

The Mathlib-study extensions develop the foundation beyond this source ledger:
`Classes/Monoidal/Coherence.lean` reflects pure structural coherence;
`Classes/Functor/Native.lean` packages exact quotient interpretations;
`Classes/Category/Paths.lean` and `Models/Setoids/PathLimits.lean` connect lawless
raw diagrams to native free-diagram universal properties. These additions do not
complete the pending reifier, foliation or tactic packages.

The source's commented experiments and feature/rig-category are outside this scope.
The older monoidal-coherence branch's extra braided-coherence experiments and TensorRocq
are separate developments. This initial scope does not include a general complete SMC
rewriting engine or a full ZX optimizer.
