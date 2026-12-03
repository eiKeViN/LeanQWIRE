# TensorLean contracts

TensorLean supplies mathematical tensor operations and verified symbolic transformations.
The public entry point is `import TensorLean`; the source scope is recorded in
[Source map](SourceMap.md).

## Scalars and domains

[`Domain A`](../Domain.lean) stores a finite list of selected values of an arbitrary carrier.
`Domain.sum` counts repeated entries repeatedly. `Domain.Supported` is membership in that
list; `Domain.WellFormed` means it has no duplicates. Completeness in `A` is not assumed.
`support` forgets multiplicity, and `sum_eq_sum_support` identifies raw and native finite-set
sums only under the no-duplicates premise. `power n` enumerates every ordered assignment
to `n` ports with raw multiplicities; `power 0` always has one empty assignment.

The scalar APIs reuse native additive monoids and semirings, with the requirements stated
on each theorem. Symbolic products use a commutative semiring. Scalar equality is Lean equality;
a native quotient semiring can instantiate the same operations. No separate global scalar
relation or competing domain instance is installed.

## Tensor operations

[`Tensor A R n m`](../Tensor/Basic.lean) is a matrix-shaped function from input and output
assignments to scalars. Inputs index rows and outputs index columns: `compose d f g` means
first `f`, then `g`, and sums `f v u * g u w` over the raw shared-boundary enumeration.
`stack` puts the left tensor's ports before the right tensor's ports. `cup` and `cap` use
equality of the two boundary blocks; `permutation` and `swap` preserve ordered port data.
`contract` sums a shared final block of input/output ports.

[`permuteInput`, `permuteOutput` and `repartition`](../Tensor/Reindex.lean) accept arbitrary
port functions, so ordinary reindexing does not impose bijectivity. `bendOutput` changes the
input/output partition without conjugating scalars. Native permutation/transpose operations
express the source's associator and reverse-function conveniences.
[`extend`](../Tensor/Dimensionless.lean) embeds a fixed-arity tensor in an arity-polymorphic
family and gives zero at either mismatched arity. `stackCopies` uses the native finite product;
its successor theorem exposes the head-before-tail order.

`Tensor.EqOn d f g` compares values on supported input/output assignments. It permits the
functions to disagree elsewhere. Composition, stacking and contraction respect this relation.
Composition is associative even for domains with duplicates. Identity composition laws require
well-formedness and conclude supported equivalence. In particular, on the raw domain `[0, 0]`,
composing one-wire identity tensors gives `2` at the selected value, so the no-duplicates
premise cannot simply be removed.

[`toMatrix`](../Tensor/Matrix.lean) restricts the tensor to the finite subtype of supported
boundary assignments. `eqOn_iff_toMatrix_eq` is exact in both directions.
`toMatrix_compose` requires well-formedness because ordinary matrix multiplication counts
each intermediate index once. The matrix representation does not identify globally unequal
functions unless they agree on the selected support.

[`compose_eq_contract_stack`](../Tensor/Contraction.lean) realizes sequential composition
as contraction of a parallel product with explicitly reordered output blocks. This equality
preserves raw multiplicity and requires no well-formedness premise.

## Symbolic expressions

[`Var F n` and `Expr G F n`](../Expr/Syntax.lean) distinguish free names from `Fin n` bound
indices. Sum introduces the newest bound variable at index zero. Atom labels have ordered
lower and upper port lists; repeated ports remain repeated. Renaming/substitution lift under
each binder, shifting old indices to avoid capture. This representation covers well-scoped
terms; malformed missing identifiers are excluded by the type.

[`Expr.eval`](../Expr/Eval.lean) takes an explicit domain, an interpretation of abstract labels
on ordered value lists, and a total valuation of available variables. `eval_rename` transports
the valuation through an arbitrary simultaneous variable substitution. `eval_instantiate`
specializes this to removal of the newest bound variable. These results hold for raw domains,
including duplicates and empty domains.

[`Expr.normalize`](../Expr/Normalize.lean) produces a spine of sum binders followed by a flat
list of atomic tensors and deltas. It moves sums out of products while shifting independent
factors under the new binders. `eval_normalize` and `normalize_correct` prove universal
semantic preservation for every interpretation and valuation. The output type ensures that
no product or sum remains inside a factor. This is a prenex representation, not a canonical
decision procedure for all tensor equations.
`normalize_binders` and `normalize_factorsCount` prove that every original binder and atomic
factor is retained exactly once.

[`Expr.simplify`](../Expr/Delta.lean) recursively removes units and reflexive deltas for any
raw domain. `contractBoundLeft`/`contractBoundRight` supply capture-free substitution for a
newest-bound delta constraint. `simplifySupported` also recognizes a head delta constraining
the newest bound variable and removes that binder recursively. `eval_simplifySupported`
proves its correctness for well-formed domains and supported surrounding valuations.
Discovery/reordering of constraints at arbitrary positions in a flat factor list is a later
automation responsibility, rather than a guarantee of this local simplifier.

Delta elimination requires a well-formed domain and membership of the substituted value.
A reflexive delta under a sum still contributes the raw enumeration length; eliminating
that entire sum as `1` would change the tensor. The transformation API retains such scalars.

[`Expr.toTensor`](../Expr/Tensor.lean) interprets tagged free input/output ports as an actual
tensor. `toTensor_normalize` transports normalization to pointwise tensor equality;
`toTensor_eqOn` transports a preservation theorem conditional on supported valuations to
the exact supported relation used by tensor composition. `toTensor_renameFree` relates port
renaming to precomposition of boundary assignments. `toTensor_simplifySupported` transfers
the automatic constrained-binder elimination to supported tensor equivalence.

## Validation and current scope

These contracts describe Lean definitions and universal theorems. The discriminating public
consumers are indexed in [regression coverage](../../Tests/TensorLean/docs/Coverage.md).
[Validation](Validation.md) gives focused and whole-project procedures.
Hypergraph matching, abstract rule theories, diagram rewriting tactics and full source examples
are subsequent packages; current normalization does not establish those capabilities.
