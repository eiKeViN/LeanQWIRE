# TensorLean architecture

TensorLean separates selected finite summation from tensor boundaries and symbolic syntax.
The core imports Mathlib and has no dependency on concrete quantum languages.

`Domain.lean` owns an explicit enumeration, its support, raw summation and the well-formedness
condition needed for delta elimination. A finite power enumerates boundary assignments;
even the zeroth power of an empty domain has one assignment. Multiplicities are retained
until a theorem explicitly assumes no duplicates.

`Tensor/*` owns functions from input/output assignments to scalars, the supported equivalence,
tensor operations and native matrix bridges. Equality outside the selected support is not
part of supported equivalence. Matrices restrict to the support; agreement with raw sums
requires the well-formedness condition.

`Expr/*` owns scope-indexed variables and expressions, semantic environments and verified
transformations. Bound indices use `Fin n`; a summation extends the scope. Renaming and
substitution lift under a binder. This representation eliminates malformed bound indices
instead of carrying validity proofs through each symbolic operation.

`TensorLean.lean` exports the mathematical and expression APIs. Concrete diagram adapters
will remain separately importable when introduced. The current component keeps its selected
enumeration semantics and expression representation here; its elementary mathematical
infrastructure is supplied by the pinned Mathlib APIs.
