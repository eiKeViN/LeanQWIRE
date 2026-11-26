# Documentation-standard migration trial

Baseline: `5151dc5367ed93f27bd70ab92498197730635336`, the unmerged VQO reading-guide branch.
The [documentation standard](../Documentation.md) was written before delegation and applied to
QWIRE/ReQWIRE, SQIR and its examples, Shor, VOQC and VQO on the same branch.

## Work arrangement

Five workers started without inherited conversational history. Each received a task/ownership
brief and the standard/repository-guidance entry points, then read the actual documents and
implementation as needed. Their disjoint scopes were QWIRE, SQIR outside Shor, Shor, VOQC and
VQO, including matching regression documentation. Root coordinated shared navigation,
historical inbound links, the whole-project validation rename and final acceptance. A separate
clean-context reviewer compared the result with the baseline and checked material claims.

The work was coordinated, not a blind comparison. No control group, token accounting or
quantitative productivity measurement was performed.

## Observed application of the standard

- All first-level components acquired README, SourceMap, Contracts and Validation entry points.
  Workers independently separated source ledgers from semantic contracts and actual module
  organization, without needing a different core naming scheme.
- QWIRE, SQIR, Shor and VOQC used Architecture for substantive module/dependency descriptions.
  VQO kept its four core pages and detailed contract topics without manufacturing an additional
  Architecture page. This exercised the standard's optional-page rule.
- QASM and UnitaryOps used the small-group exception: local contracts with parent source and
  validation ownership. SQIR examples reused parent validation. Shor gained a narrower test
  index; the SQIR parent index links to it instead of maintaining duplicate detail.
- Workers retained different checker metrics, invocation conventions, error budgets and
  executable/noncomputable distinctions. The common page format did not require tool or
  semantic interfaces to become identical.
- Parent/child test ownership and the shared root Validation rename required coordination.
  Workers reported their old-to-new path/heading mappings so root could repair external inbound
  links. No unresolved interpretation of the standard remained after review.

## Content corrections found during migration

- QWIRE validation now distinguishes external parsing/static numerical checks from Lean's
  returned-output-layout contracts. Its checker does not independently validate output-port
  metadata, and its dynamic fixtures are parser checks rather than dynamic simulations.
- SQIR's source ledger explicitly includes `ghz/ExtrGHZ.v`, reusing actual GHZ native realization
  without claiming OCaml packaging or cross-language syntax equality. Measurement positivity,
  teleportation normalization/zero-input and QEC recovery premises were made explicit.
- VOQC contract review required explicit clean-workspace/placement premises for Boolean
  compilation and the direction-changing Hadamard variant's connectivity distinction.
  Numerical prose was corrected to describe tolerance-based comparisons rather than exact
  numerical equality. These were documentation clarifications, not changes to proven code.
- Shor separates reusable conditional mathematics, closed constructed factoring/order-recovery
  theorems, resource bounds and receipt/backend contracts. Critical favorable-order and
  precision premises remain explicit. Root caught and removed an architecture paragraph
  accidentally included during contract extraction.
- VQO's detailed guarantee/source-issue tables and literal/executable, source-typing/local-domain
  and native-correctness distinctions survived the move to contract topics. Numerical checker
  scope and accumulated-pruning budgets were checked against the implementation.

These findings show why a structural convention still needs semantic and editorial acceptance.
They do not establish that any universal mathematical guarantee changed or that the standard
is optimal for other repositories.

## Acceptance evidence

Root checked the complete local Markdown link/heading graph, reachability from entry points,
the core component pages derived from Lake library roots, documented command entry points,
and whitespace: **87 Markdown files**, **852 local links/anchors** and **27 command entry points**
passed, with all required first-level pages reachable. Workers checked scoped links and contracts against actual source and checker
implementations. The independent reviewer found no remaining material content loss or guarantee
drift after corrections.

The final `lake build` passed **9196 jobs**. Its project axiom audit reports **17874 declarations**
with only `propext`, `Classical.choice` and `Quot.sound`; all eight audit-coverage regressions
passed. The fresh coverage guard checked **607 project source modules**, all loaded and selected.
Production definitions, proofs, imports, workflow behavior and dependency pins are
unchanged. The sole Lean-file diff repairs a path inside the Extraction module docstring.

This record describes this migration, not the validation status of future revisions. The
[current validation guide](../Validation.md) owns ongoing acceptance procedures.
