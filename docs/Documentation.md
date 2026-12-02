# Documentation standard

Document roles, reading paths, naming and review for LeanQWIRE.

## Scope and reading paths

Components and independently maintained large packages use the core files below. Small groups
can share parent guides and add a README or local contract for their own scope. Create pages
for distinct responsibilities and organize reading by task: implementation, source review,
representation, regression selection or validation. Use history for provenance and investigation.

## File responsibilities

| File | Responsibility |
| --- | --- |
| `README.md` | Purpose, scope, public entry and task-labelled links. |
| `docs/SourceMap.md` | Pinned upstream reference, included/excluded responsibilities, primary Lean homes, contract links and adaptations. |
| `docs/Contracts.md` | Representations, conventions, guarantees, premises and trust boundaries; index of detailed topics when needed. |
| `docs/Validation.md` | Prerequisites, commands, inputs/outputs, numerical budgets and result interpretation. |
| `docs/Architecture.md` | Representation/module ownership, dependencies, public imports and maintained compatibility interfaces. |
| `docs/contracts/<Topic>.md` | A substantial topic's contracts and source adaptations. |
| `docs/howto/<Task>.md` | An operational task for an experienced user. |
| `docs/explanations/<Topic>.md` | Background, rationale and connections. |
| `docs/tutorials/<Lesson>.md` | A guided, runnable lesson. |
| `AGENTS.md` | Work constraints and task-reading links; optional local files add distinct work constraints. |

README, SourceMap, Contracts and Validation are the component entry points. Use Architecture
and topic directories when their content warrants them. A small group's sole contract can be
`docs/Contracts.md`; several substantial topics use a Contracts index and `docs/contracts/`.

Each kind of detail has one owner. Parent guides and READMEs link to that owner. A Lean
implementation likewise has one maintenance home; source-map rows can record reuse.

## Supporting locations

| Location | Responsibility |
| --- | --- |
| Root `docs/Validation.md` | Whole-project completion checks, setup, audit and CI; component guides supply focused procedures. |
| Root `docs/LeanCodeQuality.md` | Lean design, API, proof and review standards. |
| `Tests/<Component>/docs/Coverage.md` | Regression responsibilities and links to contracts and validation. |
| `Tests/<Component>/README.md` | Entry to that suite's coverage and validation. |
| `scripts/README.md` | Tool and shared-support navigation. Commands belong in Validation/how-to guides; detailed flags belong in the CLI. |
| Root `docs/FoundationPlacement.md` | Shared foundation placement/development principles and examples. |
| `ForMathlib/`, `ForPhyslib/`, `ForCSlib` guides | Reuse searches, extensions, placement rationale and uses, following [Foundation placement](FoundationPlacement.md); an empty area uses its README. |
| `docs/history/` | Revision-bound reviews and run results. |

Preserve historical conclusions while repairing moved links. New substantial records use
`YYYY-MM-DD-Component-Topic.md` and are linked from the history README; existing aggregate
records can retain their roles.

## Contract and source-map format

A SourceMap table normally uses:

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| Source file or coherent responsibility | Component-relative path; full staging path for foundations | Owning contract | Distinction or link |

`X/*` covers Lean files in that directory and descendants, excluding documentation and the
sibling facade. Use explicit files for partial correspondences. Source groups describe
maintenance ownership; the import graph determines dependencies.

Begin a contract with its purpose and scope, then cover:

1. Representations, conventions and main interfaces.
2. Input/state/precision/workspace premises and the guaranteed result.
3. Refinements, rejected cases, source defects and external execution assumptions.
4. Canonical declarations, regressions and validation links.

Identify evidence as a universal Lean theorem, a checked executable interface with a soundness
theorem, finite independent checks or an external assumption. State which premises belong to
reusable interfaces and which concrete consumers discharge them. Source correspondence needs
its own evidence; status labels follow the [project overview](../README.md#overview).

Lean declarations give precise types and statements. Docstrings explain mathematical meaning,
critical hypotheses and interface decisions; module docstrings explain purpose and conventions.
Keep declaration documentation useful in a standalone hover. Markdown covers cross-module
contracts and workflows.

## Validation-page format

State prerequisites, working directory, commands and inputs/outputs. Explain what successful
output establishes. Numerical checks specify their metric, tolerance and, where applicable,
phase/layout/spectator treatment and pruning/error budget. Identify optional dependencies and
experiment modes, retaining each check's own metric and invocation convention.

Link to regression coverage and the workflow for CI's executed checks. Take current fixture
counts from exporter/checker output; put revision-bound run results in history.

## Naming and writing

- Use English, `README.md` / `AGENTS.md`, PascalCase document filenames and lowercase role
  directories. Preserve acronyms such as QASM and PQASM.
- Use one first-level title, sentence-case headings, a scoped introduction, descriptive links
  and language-labelled code blocks. Use tables for mappings.
- Name documents by their roles above; reserve `Coverage.md` for regression responsibility
  indexes. Keep common rules with their owner and describe the maintained implementation.
- Declaration docstrings serve consumers; proof comments explain internals. Exports, versions
  and CLI behavior follow the actual declarations, manifests and workflow configuration.

## Migration and review

Read content before moving or shortening it. Preserve premises, guarantees, counterexamples,
execution assumptions and evidence links. Split mixed responsibilities, consolidate duplicates
and repair inbound links, including Lean module-doc references.

Check paths and heading anchors, README entry reachability, contract coverage, documented
commands and `git diff --check`. Follow the
[completion requirements](Validation.md#completion-requirements). Reuse existing source
discovery for module checks.

## References and rationale

- [Diátaxis](https://www.diataxis.fr/start-here/) and its [workflow](https://www.diataxis.fr/how-to-use-diataxis/): reading needs and document roles.
- [arc42 building-block views](https://docs.arc42.org/section-5/): module responsibilities and dependencies.
- Mathlib's [documentation guide](https://mathlib.org/contribute/doc.html) and [Lean style](https://github.com/leanprover/lean4/blob/master/doc/style.md): declaration/module documentation.
- [Docs as Code](https://www.writethedocs.org/guide/docs-as-code/) and [timeless documentation](https://developers.google.com/style/timeless-documentation): maintained, revisioned technical content.
