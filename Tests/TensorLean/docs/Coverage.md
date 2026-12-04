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
| `Tests.TensorLean.ScalarTheory` | Source-list polynomial bridges, retained coefficient/variable/summand multiplicity, generated equations distinct from literal polynomial equality, evaluation/lift and non-exact native coefficient congruences. |
| `Tests.TensorLean.Theory` | Abstract rule and generator equivalence consequences, concrete and constructed quotient models, non-full/empty/raw repeated supports, non-vacuous scalar boundaries, actual checked replacement and quotient-valued concrete instantiation. |
| `Tests.TensorLean.TheoryConsumer` | Independently specified scalar-theory equality beyond graph isomorphism: a singleton-support closed wire equals the scalar identity, with a separate proof that their graphs are not isomorphic. |
| `Tests.TensorLean.TacticConsumer` | Independent use of that scalar-only equation confirms that failed structural search leaves a true generated-theory goal available for another proof. |
| `Tests.TensorLean.Tactics` | Opaque-atom reification, structural identities/interchange/symmetry/compact equations, real and complex parameters, generated-theory goals, empty atom tables and rejected label/order/closed-component/opaque-diagram cases. |
| `Tests.TensorLean.RewriteData` | Independent literal rewrite payloads, valid explicit-map certification, forged occurrence/context/result maps and candidates, omitted carriers and retained closed-loop cleanup. |
| `Tests.TensorLean.Constraints` | Arbitrary-position and reversed deltas, capture-free nested contraction, opaque generators, raw loop scalars, empty/duplicate domains, missing support and supported expression-tactic success/failure. |
| `Tests.TensorLean.Adapter` | Independent costed weighted-circuit clients, explicit quotations/denotations, semantic reflection, symbolic complex weights, a client relation strictly coarser than exact integer tensor equality, quoted goal transfer and source-sandwich tactic rewriting through client congruence. |
| `Tests.TensorLean.Automation` | Diagram/theory tactic rule direction, selected side and distinct occurrence, cleanup and graph-context replacement through reified mathematical labels. |
| `Tests.TensorLean.CoreImport` | Imports the core and generic tactics in isolation and rejects any transitive VyZX or ViCAR import. |
| `Tests.TensorLean.Examples.Frobenius` | Exact seven-rule presentation, derived algebraic cup/cap distinct from primitive syntax, both noncommutative yanking laws and reuse of the original rules for doubled laws. |
| `Tests.TensorLean.Examples.Hopf` | Exact twelve-rule presentation, doubled/tripled laws, semantic alternative-antipode uniqueness, antihomomorphism, selected support and raw duplicate-domain base rules. |
| `Tests.TensorLean.Examples.Boolean` | Original six-label/ten-rule presentation, negation equations, active reductions, raw duplicate and non-exhaustive selected supports. |
| `Tests.TensorLean.Examples.CliffordT` | Finite/concrete label inverses, fixed-arity zero extension, actual complex Hadamard involution and model, crossing rewrites, and the boundary of the one-rule presentation. |
| `Tests.TensorLean.Examples.ZX` | Preserved twelve-family abstract signature, symbolic rational phases, unrestricted zero-middle fusion, derived source equations and abstract teleportation; these are presentation consequences, not concrete quantum-correctness evidence. |
| `Tests.TensorLean.Examples.ZXBoundary` | Two-point support forces scalar-model collapse and equivalence of all equally typed diagrams; standard complex nullary spiders contradict the presentation even on empty support; native zero-connector fusion is independently rejected. |
| `Tests.TensorLean.Examples.VyZXBridge` | Public native tensor/matrix inverses, transpose and reversed multiplication order, exact versus projective scalars, real phase periodicity, H bends, arbitrary-arity scalars, symbolic scaling, compiler/quotation round trip and actual `tensor_quote`/`tensor_smc` use. |
| `Tests.TensorLean.Examples.VyZX` | All-natural teleportation consumers including outcomes 2/3, specified raw factors, H crossing, checked local rewriting, opaque phases/scalars and rejection of invalid phase/scalar erasure or an unconverted proportional rule. |
| `Tests.TensorLean.Examples.Congruence` | Syntax-subterm `tensor_subst` with symbolic arities, semantic/generated-theory relations, side/direction/preorder occurrence control and failure recovery without duplicate-free enumeration. |
| `Tests.TensorLean.Examples.Acceptance` | Independently fixed big-endian bit patterns, rectangular numeric entries, H state/effect and wrong-total arities, native synthesis of all-arity constant labels, exact reflection, raw CNOT factor rejection and tensor transport of natural-parameter teleportation. |

The suites consume exported component APIs. Semantic preservation of arbitrary transformations
is supplied by the implementation theorems in [Contracts](../../../TensorLean/docs/Contracts.md);
these cases exercise their public use and distinguish behaviors that should not collapse.
Run them using [Validation](../../../TensorLean/docs/Validation.md).

`Tests.TensorLean.Examples` collects the source-example consumers separately; the owning
`Tests.TensorLean` facade includes them for the component check. The
[example contract](../../../TensorLean/docs/contracts/Examples.md) explains presentation
limitations, and the [VyZX contract](../../../TensorLean/docs/contracts/VyZX.md) owns the
concrete semantics. Final run outcomes are recorded in the dated T9/T10 acceptance record,
rather than inferred from this responsibility index.

The independent [finite-generated setoid consumers](../../ForMathlib/FiniteGenerated.lean)
exercise quotient construction and cached decisions without importing TensorLean.
The independent [partial-equivalence consumers](../../ForMathlib/PEquiv.lean) exercise native
partial-map extension and constructive promotion without importing graph implementations.
