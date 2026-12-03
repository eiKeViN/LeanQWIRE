# TensorLean T1/T2 acceptance

This record covers TensorLean's first tensor and symbolic-expression packages against the
[pinned source and package plan](2026-12-03-TensorLean-Plan.md). Development starts from
LeanQWIRE's published planning commit `4e336ac3512ca46a3d8c4858d5f71aef81e42069`.
Current representations, exact guarantees and source adaptations are maintained in
[Contracts](../../TensorLean/docs/Contracts.md) and
[Source map](../../TensorLean/docs/SourceMap.md).

## Delivered scope

T1 implements explicit selected summation domains, raw multiplicity-preserving finite powers,
supported tensor equivalence, sequential/parallel composition, delta identities, cups/caps,
wire permutations, contraction, port reindexing/bending, fixed-arity extension by zero and
native finite tensor powers. Universal laws include associativity, supported congruences,
well-formed-domain identity laws, stack identities, permutation composition, contraction of
closed identities, and composition as contraction of a reordered stack. The native finite
matrix interpretation reflects supported equality exactly and preserves composition under
the no-duplicates premise.

T2 implements scope-indexed bound/free variables, capture-free simultaneous substitutions,
valuation transport, full prenex tensor-list normalization, exact binder/factor counts,
recursive unit/reflexive-delta cleanup, and recursive recognition/elimination of a leading
newest-bound delta constraint. The automatic constrained simplifier is proved sound under
well-formed-domain and supported-valuation assumptions. Tagged boundary variables connect the
symbolic semantics to actual tensors; normalization gives pointwise tensor equality and
supported simplification gives supported tensor equivalence.

The implementation reuses native lists, finite indices, matrices, sums/products and scalar
algebra. No parallel scalar/typeclass hierarchy or new upstream staging module was needed.
The selected enumeration and symbolic representations remain component responsibilities.

## Consumer feedback and adaptations

An independent source review identified a real design hazard: computing raw composition over
the deduplicated support would lose source multiplicities. The final implementation instead
enumerates raw boundary assignments. A concrete regression asserts that on `[0, 0]`, a
one-wire identity composed with itself has value `2`. This also demonstrates why the identity
laws and the matrix-multiplication bridge need their no-duplicates premise.

The expression implementation uses intrinsically scoped indices. It excludes source terms
with missing identifiers, whose raw source semantics returned zero, rather than duplicating
that malformed-term interface. Arbitrary factor-list delta occurrence discovery/reordering
remains in the later automation scope; the delivered automatic transformation recognizes
leading constraints and recursively processes nested expressions.

The public-import consumer suite checks sparse support in the infinite carrier Nat,
disagreement outside support, duplicate enumeration, empty selected domains versus zero-width
boundaries, capture-sensitive nested substitution, independent sum variables, asymmetric
expected values `490` and `629`, a symbolic-to-tensor contraction with expected value `52`,
loop scalars, and a native quotient scalar (`ZMod 2`). The separate expression suite chains
normalization/reconstruction with automatic delta contraction and proves preservation using
the universal theorems. Unsupported substitutions and duplicate domains give concrete
counterexamples to dropping the simplifier's premises.

The reviewer read source definitions and the actual new theorem statements, and compiled the
consumer suite through `import TensorLean`. This establishes review and Lean regression
evidence, not a machine-checked Rocq-to-Lean equivalence.

## Validation results

The pinned Lean toolchain and dependency revisions were retained. Focused tensor, expression
and public-consumer builds passed. Final whole-project procedures ran from the repository root:

```sh
python -B -m scripts.sync_project_audit --check
lake build
python -B -m scripts.check_audit_coverage
python -B -m unittest discover -s Tests/Project -p 'test_*.py'
```

- Full default build passed: 10,082 jobs, including replayed cached dependencies/components.
- The rerun transitive axiom audit checked 26,620 imported project declarations, allowing
  only `propext`, `Classical.choice` and `Quot.sound`.
- The fresh coverage reporter loaded and selected all 961 discovered project source modules.
- All 22 project audit/generation/coverage Python regressions passed.
- Changed documentation links and whitespace checks passed.

The build used existing dependency and component caches; these results are not cold-build
timing or memory measurements. T1/T2 add no external numerical checker or unchecked computation
assumption. Runtime scale comparisons for the future graph engine remain in T4/T6/T8/T10.

The next package is T3: boundary hypergraphs and their expression/tensor interpretations.
