# Documentation standard

Version 0.1. This is the documentation standard for LeanQWIRE. It defines stable reading entry points,
content ownership, naming and review checks. Documentation evolves with the implementation;
the standard can be revised when actual use reveals a problem.

## Scope and reading paths

Implemented first-level ecosystem components use the core files below. Independently maintained
large packages, such as Shor, use the same pattern with their narrower scope. Small source
groups may use a local README and contract page while sharing their parent's source map and
validation guide. Do not create empty pages or repeat parent instructions to fill a template.
Foundational staging, tests, tools and historical records have their own roles below.

Readers should be able to enter directly through the task they need: implement a capability,
review source correspondence, locate a representation, select regressions, or run validation.
A local task need not load the entire source map or historical record first.

## File responsibilities

| File | Responsibility | Keep elsewhere |
| --- | --- | --- |
| `README.md` | Purpose, scope, public entry and task-labelled links. | Detailed contracts, complete module inventories, copied commands and run results. |
| `docs/SourceMap.md` | Pinned upstream reference and included/excluded scope; upstream responsibilities mapped to primary Lean homes, contract links and adaptations. | Full guarantee tables, dependency explanations and test inventories. |
| `docs/Contracts.md` | Shared representations and conventions, main guarantees and premises, refinement/trust boundaries; index of detailed contract topics when needed. | Full source ledger, execution procedures and dated results. |
| `docs/Validation.md` | Prerequisites, focused checks, independent procedures, inputs/outputs, result interpretation, numerical budgets and evidence links. | Complete regression inventories and historical run narratives. |
| `docs/Architecture.md` | When needed: representation/module responsibilities, public entry points, shared implementations, real dependencies and maintained compatibility interfaces. | Detailed capability guarantees and completed migration narratives. |
| `docs/contracts/<Topic>.md` | Substantial domain-specific contracts and source adaptations. | Unrelated capabilities or milestone reports. |
| `docs/howto/<Task>.md` | An operational task for an experienced user. | General reference or a guided learning course. |
| `docs/explanations/<Topic>.md` | Background, rationale and connections needed for understanding. | Sole definitions of public guarantees. |
| `docs/tutorials/<Lesson>.md` | A guided, runnable learning experience. | Mere circuit examples or regression catalogs. |
| `AGENTS.md` | Repository-wide work constraints and task-reading links. Local files are optional and contain only additional work constraints. | Duplicate README navigation, semantic contracts or inherited rules. |

README, SourceMap, Contracts and Validation are the core entry points. Architecture and topic
directories appear when their content warrants separate reading. A short nested group's sole
contract can be `docs/Contracts.md`; several substantial topics use a Contracts index and the
`docs/contracts/` directory. Prefer a useful scope boundary over a line-count threshold.

SourceMap owns the complete pinned reference and source scope. A parent or root overview may
provide an abbreviated reference as navigation. Consumer guides link to the owner rather than
repeating its full responsibility ledger. A Lean implementation has one maintenance home;
other source rows may explicitly identify it as reused infrastructure.

## Supporting locations

| Location | Responsibility |
| --- | --- |
| Root `docs/Validation.md` | Whole-project setup, final build, axiom/coverage policy and relation to CI. Component guides add their specific procedures. |
| Root `docs/LeanCodeQuality.md` | Shared Lean design, API and proof standards, with consumer-based review and examples. Placement and execution procedures stay in their respective guides. |
| `Tests/<Component>/docs/Coverage.md` | Which regression module exercises which behavior; links to implementation contracts and validation procedures. A large nested suite may have a narrower local index. |
| `Tests/<Component>/README.md` | Short entry into regression responsibilities and validation. |
| `scripts/README.md` | Tool and shared-support navigation. Command usage lives in the matching Validation/how-to page; detailed flags belong to the actual CLI. |
| Root `docs/FoundationPlacement.md` | Shared principles and evolving examples for developing and placing foundations. Detailed reuse searches and decisions stay with the corresponding foundation area. |
| `ForMathlib/`, `ForPhyslib/`, `ForCSlib/` documentation | Reuse searches, missing capabilities or natural extensions, placement rationale and actual or proposed consumers/examples, following [Foundation placement](FoundationPlacement.md). No ecosystem-component template is required. |
| `docs/history/` | Dated reviews and runs tied to a revision, with commands, environment, outcomes and evidence limits. |

Existing historical findings remain historical. Repair their links when targets move without
rewriting their conclusions as current claims. New substantial records use
`YYYY-MM-DD-Component-Topic.md`; the history README links by purpose. Existing aggregate records
can remain until a separate historical reorganization is useful. Do not produce a historical
report merely because a documentation file moved.

## Contract and source-map format

A SourceMap table normally uses:

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| Source file or coherent responsibility | Component-relative path; full staging path for foundations | Link to the owning contract | Short distinction or link, when relevant |

`X/*` denotes Lean implementation files in that directory and its subdirectories, excluding
documentation and the sibling facade. Use explicit files for partial correspondences and full
directory prefixes for similar basenames. Source ownership is not a strict dependency layering.

A contract page begins with its purpose and scope. Present the following information in a
useful order, combining short sections rather than manufacturing empty headings:

1. Representations, semantic conventions and major public interfaces.
2. Critical input/state/precision/workspace premises and the actual guaranteed result.
3. Refinements, rejected cases, source defects and external execution/trust boundaries.
4. Links to canonical declarations, regressions and validation.

Capability tables should distinguish a universal Lean theorem, a checked executable interface
with a soundness theorem, finite independent evidence and external execution assumptions.
Source-correspondence evidence is a separate axis: proving a Lean circuit theorem does not
prove cross-language equivalence. Keep conditional reusable interfaces distinct from closed
consumer theorems which discharge their premises. `Completed` retains the initial-stage meaning
defined in the project overview, not a blanket claim of theorem parity or external verification.

Precise types and theorem statements are authoritative in Lean. Declaration docstrings explain
their mathematical/API meaning and critical hypotheses; module docstrings give local purpose,
main definitions/results, conventions and important implementation notes. Markdown explains
cross-module contracts and workflows instead of copying every declaration signature. Keep
docstrings usable in a standalone editor hover.

## Validation-page format

State prerequisites and command working directory, then relevant commands and their inputs and
outputs. Explain what successful output establishes. For independent numerical checks specify
the error metric, tolerance, phase/layout/spectator treatment and pruning/error budget where
applicable. Identify optional dependencies and experiment modes separately from proved domains.
Do not unify different metrics or tool invocation conventions through misleading prose.

Validation procedures refer to the regression index. Current corpus counts come from the
actual exporter/checker; historical counts and observed outcomes belong to revision-bound
records. The workflow owns the exact CI commands, inputs and assertions. Import smoke tests,
Lean builds and independent fixture execution have different coverage and must stay explicit.

## Naming and writing

- Use English, conventional `README.md` / `AGENTS.md`, PascalCase document filenames and
  lowercase role directories. Preserve technical acronyms such as QASM and PQASM.
- Use one first-level title, sentence-case headings, a short purpose/scope introduction,
  descriptive links and language-labelled code blocks. Use tables for parallel mappings.
- Reserve `Coverage.md` for regression responsibility indexes. Use SourceMap and Contracts
  for their respective roles; avoid new generic Core, Interfaces or Implementation pages.
- Preserve necessary short summaries in different reading contexts. Full contract tables,
  commands and configuration facts have one maintenance owner. Ordinary proof comments serve
  implementation internals; exported docstrings serve consumers.
- Describe the maintained implementation directly. Put completed migration narratives and
  dated runs in history; retain active compatibility and representation distinctions where
  consumers need them. Do not add manually maintained last-updated timestamps to current guides.
- Common rules live here or in root AGENTS; toolchain/dependency facts live in their actual
  manifests; actual exports/imports/CLI/workflow configuration remain authoritative.

## Migration and review

Read actual content before assigning it a role. Preserve mathematical premises, guarantees,
counterexamples, execution assumptions and useful source evidence when moving or shortening
text. Split mixed pages by responsibility and consolidate duplicate full descriptions. Fix
inbound links, including relevant Lean module-doc references, when a document moves.

Check local paths and heading anchors, README entry reachability, moved contract coverage,
documented command entry points and `git diff --check`. Follow the
[completion requirements](Validation.md#completion-requirements) for documentation-only and
implementation changes. Do not add a manual second component/module registry solely for
documentation checks. Structural automation cannot establish semantic accuracy or useful
content ownership.

## References and rationale

- [Diátaxis](https://www.diataxis.fr/start-here/) separates learning, task, reference and
  explanation needs; [its workflow](https://www.diataxis.fr/how-to-use-diataxis/) cautions
  against empty top-down structures.
- [arc42 building-block views](https://docs.arc42.org/section-5/) inform responsibility,
  interface and dependency descriptions; this project does not adopt the full template.
- [Mathlib documentation](https://mathlib.org/contribute/doc.html) and
  [Lean documentation style](https://github.com/leanprover/lean4/blob/master/doc/style.md)
  inform declaration/module documentation and independently useful API explanations.
- [Docs as Code](https://www.writethedocs.org/guide/docs-as-code/) informs versioned review
  and checks; [timeless documentation](https://developers.google.com/style/timeless-documentation)
  informs the distinction between maintained guides and dated evidence.

These sources motivate the choices; the concrete file roles above are LeanQWIRE conventions.
