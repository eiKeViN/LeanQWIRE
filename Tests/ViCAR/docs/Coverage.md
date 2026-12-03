# ViCAR regression coverage

| Regression module | Responsibility | Contract |
| --- | --- | --- |
| Category | Raw equality versus semantic equivalence, quotient reflection, native adapters, raw functor and natural-transformation descent, unavailable laws | [Category semantics](../../../ViCAR/docs/Contracts.md#operations-and-laws) |
| Native | Equality and congruence adapter equivalences; naturally isomorphic functors across the raw/native quotient bridge | [Category semantics](../../../ViCAR/docs/Contracts.md#operations-and-laws) |
| Monoidal | Raw structural data/laws and explicit quotient monoidal structures | [Tensor semantics](../../../ViCAR/docs/Contracts.md#tensor-and-structural-arrows) |
| Coherence | Free monoidal structural expressions, reflection into the original relation and exclusion of arbitrary-gate equality | [Tensor semantics](../../../ViCAR/docs/Contracts.md#tensor-and-structural-arrows) |
| InstanceSelection | Distinct product/sum tensor carriers and units; structural interpretation retains its selected tensor under the other ambient instance | [Tensor semantics](../../../ViCAR/docs/Contracts.md#tensor-and-structural-arrows) |
| Automation | Actual bridge/simplification/associative-rewrite commands; repeated composition intervals, direction, local equations and conditional premises; raw relation, setoid and Exact/Projective ZX consumers; invalid selections and unavailable laws | [Core automation](../../../ViCAR/docs/contracts/Automation.md) |
| Display | Actual elaborated-expression extraction, typed boundaries, selected tensors, structural permutations, zero/symbolic/large ZX widths and exported renderer fixtures | [Live display](../../../ViCAR/docs/contracts/Display.md) |
| DisplayExamples | Runnable Infoview proof regions for native cursor updates, native Types, actual ZX, symbolic bundles and zero-wire scalars | [Live display](../../../ViCAR/docs/contracts/Display.md) |
| Acceptance | Public consumers combining rewriting, foliation, monoidal normalization, native quotient display and semantic interpretation; selected scalar policies and missing-law/permutation/scalar rejection | [Integrated interfaces](../../../ViCAR/docs/Contracts.md#scope-and-source-interpretation) |
| Functor | Raw opposite and native opposite comparison, bifunctor descent and componentwise bi-natural data | [Category semantics](../../../ViCAR/docs/Contracts.md#operations-and-laws) |
| Types | Both function tensors, composition direction, distributivity and native infinite/closed universal constructions | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| Relations | Product coherence, native RelCat bridge, tag equivalence, distributivity and absorption | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| RelationsSum | Exact source sum tensor/braiding, binary and infinite/empty indexed categorical products | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| Setoids | Non-equal representatives with equal quotient classes, finite and infinite universal constructions, arbitrary raw-index diagram transport | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| SetoidQuotient | Interpretation into Type, product/Pi/sigma/exponential comparisons, empty products and native small (co)limits | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| SetoidExponential | Native exponential witness on the retained representative carrier; evaluation/currying and quotient-function compatibility | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| RawInterpretation | Exact quotient interpretation and transformation round trips; lawless free-diagram cones, (co)limits and Type semantics | [Category semantics](../../../ViCAR/docs/Contracts.md#operations-and-laws) |
| RawInterpretation.Closure | Nonempty lawless shift diagram with empty limit; a missing reverse generator edge present in the colimit equivalence closure; native universal-property and Type consumers | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| Cat | Unequal functors identified by natural isomorphism, lawless-source functor categories, raw/native functor-category equivalence and indexed products | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| Constructions | Closed product/sum/exponential/infinite examples and raw limit factorization in the original relation | [Concrete models](../../../ViCAR/docs/Contracts.md#concrete-models-and-universal-constructions) |
| Matrix | Natural dimensions, zero/empty and rectangular morphisms, native Kronecker structural reasoning | [Matrix indices](../../../ViCAR/docs/contracts/MatrixZX.md#matrix-indices-and-structural-maps) |
| MatrixProjective | Distinct scalar representatives, retained zero orbit, zero/nonzero exclusion, rectangular transpose and tensor; source block-sum boundary convention | [Scalar policy and block sums](../../../ViCAR/docs/contracts/MatrixZX.md#source-block-sum-convention) |
| ZX | Native categorical laws reflected to Exact/Projective diagram goals, arbitrary widths and casts, nonunit scalars and zero diagrams | [ZX relations](../../../ViCAR/docs/contracts/MatrixZX.md#zx-relations-and-boundary-transports) |
| ZXInterpretation | Exact matrix tensor interpretation through contiguous register comparisons | [Matrix interpretation](../../../ViCAR/docs/contracts/MatrixZX.md#matrix-interpretation) |
| ZXSemanticAcceptance | Non-real amplitude distinguishes transpose from adjoint; unequal block widths distinguish forward from inverse permutation; closed laws and faithful interpretations | [Matrix interpretation](../../../ViCAR/docs/contracts/MatrixZX.md#matrix-interpretation) |

The project-wide audit checks transitive axioms and source reachability separately.

[Native relation-category examples](../../ForMathlib/RelCat.lean) exercise the shared
mathematics without importing ViCAR. They cover dependent infinite and empty indexed
products/coproducts, natural-number order factorization, both explicit tensor choices,
and Boolean correlations showing why ordinary carrier products are not categorical
products of relations.
The separate relational biproduct/distributivity suites cover native block multiplication,
infinite routing, coproduct preservation and the failure of sum-tensor distributivity.

`Foliation.lean` checks actual layer-producing tactics and typed soundness/shape,
including parallel padding, strong serialization, identity-only trimming, opaque
atoms, local scope, explicit tensors, native and arbitrary-width/zero-width ZX.

`MonoidalAutomation.lean` checks the shared C5/C6 pipeline on native, raw, finite
matrix and actual ZX consumers; structural casts, local tensor choice, continuation
and negative scalar/permutation cases; and lawless-index uncurrying.
