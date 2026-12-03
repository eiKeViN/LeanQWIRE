# TensorLean T7/T8 acceptance

This record covers generated scalar theories, concrete instantiation and checked automation.
The implementation starts from T6 commit
`f557dfe6fe0d61e649b4fe482dbc87bf790ffa2c`, tree
`22dca7276ca83075371928facf63fd070e404f75`. T7 and T8 have separate implementation commits;
their combined checked implementation is commit
`80da07d8bec38877aa1bc3fa93cb9296cf101c62`, tree
`30b572377d445247c9bb4837b009b2059d181b78`.
The independent manual-CI change is not included in this branch.

Current guarantees and source correspondence live in the
[theory contract](../../TensorLean/docs/contracts/Theory.md),
[automation contract](../../TensorLean/docs/contracts/Automation.md) and
[source map](../../TensorLean/docs/SourceMap.md).

## Generated scalar theories

`Signature` retains a generator setoid and arity-indexed rule relation; finite typed rule
lists are a convenience presentation. Generator applications record their two ordered
value lists. Their native `MvPolynomial` scalar expressions are quotiented by the least
`RingCon` containing all supported rule entries and generator-equivalence entries.
`Theory.Equivalent` is the supported pointwise pullback of this scalar congruence.

This preserves the source relation rather than replacing it by graph isomorphism, a
syntax congruence or concrete matrix equality. A no-rule singleton-domain consumer proves
that a closed wire equals the scalar unit in the generated theory, while separately
proving their graphs are not isomorphic. Empty positive-arity support and nonempty scalar
boundaries remain distinct. Raw duplicate enumeration still changes contraction values.

The scalar layer bridges source coefficient/monomial lists into native polynomials,
retaining multiplicities. Native coefficient quotients preserve non-exact scalar relations.
`Model` proves rule and label validity; evaluation then factors through the generated
quotient and soundly instantiates every abstract diagram consequence. Tests instantiate
both exact scalar models and genuinely coarser parity quotients. T6 graph/rewrite results
transport into this constructed theory, including through an opaque-label decoding map.

## Kernel-checked automation

Core imports and automation remain separate: `TensorLean` includes theories and the generic
adapter; `TensorLean.Tactic` adds the public tactics. Neither introduces a VyZX or ViCAR
dependency. The main interfaces are:

| Entry | Checked behavior |
| --- | --- |
| `tensor_smc` | Reify visible constructors, search on finite atom indices and kernel-check supplied complete graph maps. |
| `tensor_clean lhs` / `rhs` / bare | Propose total source-style unit/zero-wire cleanup, then recheck the entire graph, retaining nonzero closed loops. |
| `tensor_rw` | Consume a proved rule, select a side/direction/zero-based occurrence and recheck its placement, complete context, alignment and both reconstructions. |
| `tensor_quote` | Transfer two semantic client quotation certificates to an APROP goal through the adapter's reflection. |
| `tensor_client_rw` | Propose a source sandwich, independently check the original whole graph, then use the client's own rule and composition/stack congruence. |
| `tensor_expr` | Find delta constraints at arbitrary factor positions/orientations and use proved supported expression cleanup. |

Generators are opaque Lean expressions in a shared `Fin atomCount` table. Neither their
mathematical equality nor tensor entries are executed. Native rewrite proposals contain
only rendered syntax and finite maps. Syntax is re-elaborated with explicit dependent
arities, and the kernel's acceptance path performs no matching or reconstruction search.
Ordinary decision proofs are admitted synchronously before the tactic reports success.
The outer semantic proof transports these checked certificates through the proved bridges.

Generic clients need reflection from exact tensor equality to their chosen relation;
the converse is absent. A typed weighted/costed client proves weights 3 and 1 related modulo
2 while their integer tensors are unequal, and its actual client tactic still rewrites
that rule through a certified context. Pattern endpoints and adapter choices are checked
before reducing the coarser relation, so a quote for another odd weight is not silently
treated as the requested pattern.

Independent controls use two branches with different marker labels. Wrong occurrences
cannot be closed by the final structural solver; lhs/rhs, reversal, omitted-side fallback
and missing-occurrence state preservation are exercised. Another consumer deliberately
observes structural failure on the true singleton-loop scalar equation, then closes it
using the separate scalar-theory theorem. Rejection remains conservative.

The source named-expression matcher is adapted to the graph/APROP workflow rather than
reproduced as a separate raw `Expr` equation-matching frontend. `tensor_expr` performs
constraint cleanup, not arbitrary equation matching. An unconstrained retained inner sum
may obstruct an outer constraint; generic client sandwich extraction and graph-to-term
reconstruction are likewise partial. These adaptations are explicit in the current ledger.
Concrete example families and the VyZX wrapper remain T9.

## Direct phase measurements

The public [automation workload](../../scripts/tensorlean/BenchmarkAutomation.lean) passed
all 24 assertions. Exact [CSV output](data/TensorLeanT8Automation.csv) is retained. Seven
closed supplied-checker certificates and five outer semantic theorem declarations were
independently admitted by the actual Lean kernel API with the pinned default budgets.

| Family | Native search, ms | Standalone certificate kernel, ms | Tactic elaboration, ms | Outer kernel, ms |
| --- | ---: | ---: | ---: | ---: |
| Four parallel opaque boxes | 26 | 3,691 | 3,597 | 6 |
| Two-branch rule rewrite | 171 | 2,014 | 2,887 | 19 |

This final run used the committed implementation and existing imports/caches after the
whole-project gate. Host timings vary. Tactic elaboration includes its own search and auxiliary
checks. Outer admission subsequently references those checked auxiliaries; it is not the
total kernel cost. The standalone certificate row independently checks the original
decision proof. The rows overlap and must not be added or subtracted to infer a pipeline
latency. They measure neither cold builds nor peak memory and make no scale guarantee.
Changed-label and retained-loop negatives include kernel-admitted rejection certificates;
those certify checker rejection, not semantic inequality or search completeness.

## Validation

The focused component aggregate and public tactic import passed, with 113 new example
declarations across nine regression modules and additional named semantic discriminator
theorems. The full default `lake build` passed with 10,222 jobs; its transitive axiom audit
checked 28,062 project declarations and allowed only `propext`, `Classical.choice` and
`Quot.sound`. Generated audit wiring is current and dependency/toolchain pins are unchanged.

Full fresh coverage loaded and selected all 1,029 discovered project source modules;
all 22 project Python regressions passed. All 198 relative documentation links/anchors and
whitespace checks passed. The final 24-row benchmark was rerun against the committed code
after the whole-project gate. No proof holes, new axioms, `native_decide`, raised budgets or
dependency/toolchain changes were introduced. No GitHub-hosted run was started. T6 and the
independent manual-CI PR remain unmerged by this work.
