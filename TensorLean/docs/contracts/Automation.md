# Checked automation and reflective clients

Import `TensorLean.Tactic` for diagram automation and symbolic-expression cleanup.
`TensorLean` exports the semantic APIs, theories and generic client adapter without importing
tactic machinery. The [source map](../SourceMap.md) owns the adapted source responsibilities.

## Diagram tactic interface

The diagram tactics accept `AProp.SemanticEq d I` and `Theory.Equivalent d sig` goals.
Generated-theory goals are transported through their proved quotient-model equivalence;
the transformed goal retains the caller's relation.

| Tactic | Behavior |
| --- | --- |
| `tensor_smc` | Reify visible typed constructors, propose a complete graph isomorphism and prove the equation by checking its supplied maps. |
| `tensor_clean lhs`, `tensor_clean rhs` | Propose total recursive syntax cleanup and replace the selected goal side after complete graph checking. Bare `tensor_clean` processes both sides. |
| `tensor_rw rule` | Use a proved local rule at a selected graph occurrence. Bare side selection tries the left side, then the right side if that attempt fails. |
| `tensor_rw ← rule` | Reverse the proved rule before matching. |
| `tensor_rw rule at rhs occurrence 1` | Rewrite the right side at zero-based distinct placement 1; `at lhs` selects the left side and omitted occurrence means 0. |
| `tensor_subst rule at lhs` | Replace a matching APROP syntax subterm by composition/stacking congruence; occurrence indices count syntax nodes in preorder. |

Graph-based steps require a duplicate-free selected domain. The tactic uses an available
`Domain.WellFormed` proof or ordinary simplification of a concrete enumeration. It does not
assume completeness in the carrier. The graph backend uses commutative semiring scalars,
without requiring a finite scalar carrier. Definitionally reflexive goals need no graph bridge.
Rules must use the goal's domain and interpretation, or the same constructed theory model.

`tensor_subst` uses the existing semantic congruence theorems rather than reconstructing a
graph context. It supports symbolic arities and raw duplicate-containing selected domains.
Its syntactic occurrence order differs from the graph placements selected by `tensor_rw`.
It can complement a separately proved structural reshaping when graph reconstruction is
unsupported; it does not search arbitrary non-subtree placements.

## Reification and proof checking

[`Reify.lean`](../../Tactic/Reify.lean) builds a shared finite table of opaque generator terms.
Definitionally equal occurrences share an index; arbitrary real or complex parameters remain
unevaluated Lean terms. Decidable equality is used on finite atom indices, not on mathematical
generator labels or interpreted tensor entries. An empty table needs no default generator.

| Stage | Role |
| --- | --- |
| Native proposal | Search for graph maps, cleanup syntax or a rewrite context/result. This computation is untrusted proof-generation work. |
| Typed candidate elaboration | Read returned constructor syntax at its exact finite-alphabet APROP type. Decode the atom table back to the original labels. |
| Kernel certificate | Ordinary decision proofs check explicit finite maps against entire carriers, ordered incidences, labels and boundaries. The existing semantic theorems turn accepted certificates and supplied rules into the final proof. |

For rewriting, [`RewriteData.lean`](../../Tactic/RewriteData.lean) checks the supplied occurrence,
its admissible cut, the whole reassembled host and alignment with that occurrence. It separately
checks the context and replacement reconstructions. Kernel proof checking does not replay
matching or reconstruction search. The numeric occurrence selects the native search proposal;
the checked witness certifies the supplied placement, not a completeness or ordinal theorem
about the search enumeration.

Cleanup simplifies structural units and identity blocks recursively before rechecking the
whole candidate graph. It retains nonempty cup/cap scalar loops and cannot justify deleting
isolated or closed graph components. It may leave a remaining equation for another tactic.

## Independent diagram clients

[`DiagramAdapter`](../../Adapter.lean) contains a client's operations, chosen setoids,
composition/stacking congruence, supported tensor interpretation and semantic reflection.
Reflection sends exact supported tensor equality into the client relation. Preservation of
operations alone does not supply this implication. The converse is not required: a client
relation may identify values whose tensor entries differ.

`Quote` certifies a particular client term against APROP syntax; `Denote` reads the same
semantic certificate in the other direction. They are explicit proofs rather than global
quotation instances. `DenotationData` chooses implementations of the primitive constructors
and proves each correct; recursive denotation and its quotation theorem then follow.

`tensor_quote using qleft, qright` transfers a client-relation goal to the semantic APROP
equation supplied by two quotations. Structural automation can then solve that equation.

`tensor_client_rw rule using P, qtarget, qlhs` instead uses a rule in the client's own
relation. `P` supplies the primitive denotations; the two quotations describe the selected
target and oriented rule left side. Direction, side and occurrence options follow
`tensor_rw`. With `← rule`, `qlhs` must quote the original rule's right side.

This client path proposes a directed source sandwich and independently checks the entire
original target against that sandwich filled with the oriented left side. It then uses the
client's own operation congruences to insert the actual right-side client term. It does not
assume that a client-level rule implies exact tensor equality. The source sandwich is a
narrower reconstruction fragment than the compact-context `tensor_rw` path; its whole-original
graph check is the semantic certificate, without a kernel assertion of numeric occurrence rank.

The separately imported [native VyZX wrapper](VyZX.md#native-quotation-and-automation) supplies
`tensor_vyzx`, `tensor_vyzx_rw` and `tensor_vyzx_clean`. It constructs actual quotation proofs
for native diagrams before using these same checked APROP procedures. Specified proportional
rules must retain their scalar explicitly, for example through `ProportionalBy.to_scale`.

## Expression constraints

[`Expr.simplifyConstraints`](../../Expr/Constraints.lean) normalizes products into factor lists,
finds a usable newest-bound delta at any factor position in either orientation, and performs
capture-free substitution. A product factorization theorem justifies commuting the chosen
delta into position. The pass starts with inner binders and revisits enclosing binders exposed
by contraction. Reflexive deltas do not remove closed-loop sums.

`tensor_expr` proves an expression-evaluation equality when both cleaned expressions are
definitionally equal. It uses the universal preservation theorem and local proofs of
duplicate-freedom and support for the surrounding valuation. It compares symbolic syntax,
without executing equality tests on generator interpretations or scalars.

## Scope and failure behavior

Structural graph execution needs visible APROP constructors and executable boundary sizes
and permutations. Opaque whole diagrams, unsupported reconstructions, absent occurrences,
exhausted search or rejected maps fail without producing an equivalence proof. The finite
atom table does not automatically discover non-definitional generator equivalences; proved
rules and relation-valued certificate APIs remain available separately.

These tactics are sound partial procedures. They do not decide all tensor equations or all
consequences of an abstract theory. The expression pass can retain an inner binder that
prevents contracting an outer one. Its semantic theorem requires both support and
duplicate-freedom; raw repeated domains are not silently normalized.

[Regression coverage](../../../Tests/TensorLean/docs/Coverage.md) indexes independent clients,
symbolic parameters, forged payload rejection and deliberate failure cases. Performance
procedures and the distinction between native search, elaboration and kernel checking are
owned by [validation](../Validation.md).
