# TensorLean regression coverage

| Module | Responsibilities |
| --- | --- |
| `Tests.TensorLean.Tensor` | Selected-domain sums and tensor operations, supported equivalence, matrix bridges, and the hypotheses of identity laws. |
| `Tests.TensorLean.Expr` | Scoped variables, binder-aware substitution, expression evaluation, prenex flattening and delta transformations. |
| `Tests.TensorLean.Consumers` | Independently fixed semantic expectations for sparse support in an infinite carrier, raw multiplicities, empty domains versus empty boundaries, capture-sensitive renaming, and asymmetric evaluated expressions. |
| `Tests.TensorLean.Graph` | Independent consumers distinguish ordered/repeated ports, repeated boundaries, parallel edges, isolated vertices, raw multiplicity, empty support, renamed graphs and label relations; actual composition/contraction and raw graph-to-expression preservation are exercised. |

The suites consume exported component APIs. Semantic preservation of arbitrary transformations
is supplied by the implementation theorems in [Contracts](../../../TensorLean/docs/Contracts.md);
these cases exercise their public use and distinguish behaviors that should not collapse.
Run them using [Validation](../../../TensorLean/docs/Validation.md).

The independent [finite-generated setoid consumers](../../ForMathlib/FiniteGenerated.lean)
exercise quotient construction and cached decisions without importing TensorLean.
