# TensorLean regression coverage

| Module | Responsibilities |
| --- | --- |
| `Tests.TensorLean.Tensor` | Selected-domain sums and tensor operations, supported equivalence, matrix bridges, and the hypotheses of identity laws. |
| `Tests.TensorLean.Expr` | Scoped variables, binder-aware substitution, expression evaluation, prenex flattening and delta transformations. |
| `Tests.TensorLean.Consumers` | Independently fixed semantic expectations for sparse support in an infinite carrier, raw multiplicities, empty domains versus empty boundaries, capture-sensitive renaming, and asymmetric evaluated expressions. |
| `Tests.TensorLean.Graph` | Independent consumers distinguish ordered/repeated ports, repeated boundaries, parallel edges, isolated vertices, raw multiplicity, empty support, renamed graphs and label relations; actual composition/contraction and raw graph-to-expression preservation are exercised. |
| `Tests.TensorLean.Comparison` | Checked candidates and actual search, exact/related/delayed labels, renamed graphs, raw tensor preservation, wrong labels/port order/boundaries/multiplicity/isolates, malformed traversal orders and conservative budget exhaustion. |
| `Tests.TensorLean.Matching` | Internal non-induced embeddings, boundary images, selected-edge semantic preservation, rejected collapses/reused edges, delayed parameter labels, bounded distinct occurrences and search failures. |
| `Tests.TensorLean.AProp` | Typed constructors, independently chosen generator arities, label relations, direct/graph supported agreement, source cyclic permutations and adjacent-swap order, malformed permutation lists, and raw-domain/support distinctions. |
| `Tests.TensorLean.Reconstruction` | Actual serial/parallel/mixed graph extraction, arbitrary wire permutations, checked graph/tensor round trips, wrong candidate labels/wiring, closed components, repeated ports, cycles, traversal orders and fuel/budget failures. |
| `Tests.TensorLean.Rewriting` | Cross-syntax checked rewriting with a proved Boolean involution, distinct occurrences and alignment rejection, predecessor/bypass surrounds, relation-labelled shapes, dangling rejection, valid nonconvex cuts, shared boundaries, isolates/closed classes, empty/scalar cases, sequential application and the domain premise of graph gluing. |

The suites consume exported component APIs. Semantic preservation of arbitrary transformations
is supplied by the implementation theorems in [Contracts](../../../TensorLean/docs/Contracts.md);
these cases exercise their public use and distinguish behaviors that should not collapse.
Run them using [Validation](../../../TensorLean/docs/Validation.md).

The independent [finite-generated setoid consumers](../../ForMathlib/FiniteGenerated.lean)
exercise quotient construction and cached decisions without importing TensorLean.
The independent [partial-equivalence consumers](../../ForMathlib/PEquiv.lean) exercise native
partial-map extension and constructive promotion without importing graph implementations.
