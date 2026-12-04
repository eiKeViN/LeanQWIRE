# Whole-project validation

This page owns validation requirements and procedures. Run all commands from the repository root.

## Completion requirements

Keep the toolchain and dependency pins in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` stable. Change them only as part of a task that includes an intentional
version update; use the recorded versions for validation.

Before declaring implementation work complete, all
[final whole-project checks](#final-whole-project-checks) and applicable component checks must pass.
This includes changes to Lean implementations, regressions, Python verification code, imports,
library roots and build/audit configuration.
Focused builds provide development feedback; the completion gate uses all default targets.

For documentation-only changes, follow the
[documentation standard](Documentation.md#migration-and-review). Report those checks separately
from Lean build/audit results. Changes to code and documentation together use the full gate.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed in the transitive axiom audit.
Do not add proof holes, new axioms or `native_decide`; upstream admitted proofs and postulates
must not be imported as axioms.

## Setup

Keep dependency caches. For initial setup or a
cache refresh, run:

```sh
lake exe cache get
```

## Development checks

Use the affected component's README to find its contracts, regression coverage and validation guide.
Select focused Lean and independent checks for the behavior being changed. The
[component overview](../README.md#overview) links to implementation directories; the
[test index](../Tests/README.md) links to regression responsibilities.

```sh
lake build +Tests.QWIRE  # example: one component's regression aggregate
lake build Tests        # all regression suites, including the project audit
```

Regression modules use `Tests.*`; existing declaration namespaces are retained.
Exercise actual consumers through their semantic bridges and public APIs, as described in
[Lean code quality](LeanCodeQuality.md#reviewing-a-change).

## Source graph and audit wiring

Every implementation, test and staging module must remain reachable from the project aggregates.
When adding or moving modules, check their owning facade imports, acyclicity, public aggregate
structure and staging dependency directions. Old import metadata must not substitute for the
reorganized source graph.

After adding or changing library roots or regression facades, regenerate the audit wiring:

```sh
python -B -m scripts.sync_project_audit --write
```

Review and commit the generated changes before final validation. Generation maintains top-level
audit entry points; component aggregates still own their leaf imports. The coverage guard checks
that those leaves are actually loaded.

## Final whole-project checks

For a cold build with limited memory, after the wiring check and before the full build, run
`lake build +HeisenbergLogic.Applications.SteaneQEC`, followed by
`lake build +HeisenbergLogic.Applications.GraphBenchmarks`. This checks the larger kernel
certificates in sequence; CI follows that ordering.

Run these commands in order on the final implementation:

```sh
python -B -m scripts.sync_project_audit --check
lake build
python -B -m scripts.check_audit_coverage
python -B -m unittest discover -s Tests/Project -p 'test_*.py'
```

1. `--check` rejects stale generated wiring without modifying files.
2. Bare `lake build` uses every default target in [lakefile.toml](../lakefile.toml), including
   public implementations, regression aggregates and the [axiom audit](../Tests/Project/Axioms.lean).
3. The coverage guard freshly loads the rebuilt project and checks that every discovered source
   module is loaded and selected by the audit. Run it after the build so it sees current artifacts.
4. Python regressions exercise generation and coverage checks, including their failure cases.

Also run the relevant [independent executable checks](#independent-executable-checks), and check
documentation links and `git diff --check` for the changed files.

## Independent executable checks

Component validation guides specify the commands, optional dependencies, numerical budgets
and interpretation of results. These checks run separately from `lake build`. Exporters must
consume actual Lean outputs; checkers compare independently stated expected behavior.

Run Python entry points from the repository root with
`python -B -m scripts.<component>.<module>`. The [script index](../scripts/README.md) identifies
entry points and optional dependencies, including Qiskit and NumPy for QWIRE's external checks.

## Audit mechanism

The [transitive audit](../Tests/Project/Axioms.lean) checks imported implementation, regression
and staging declarations. The coverage guard derives expected modules from registered Lake
library roots and project `.lean` files, then runs the
[Lean reporter](../scripts/ReportAuditCoverage.lean) afresh. The reporter loads `Tests`, reruns
the audit and emits loaded and selected module names.
The guard rejects unregistered source modules, missing imports and selector omissions, including
empty facades. Independent `scripts/` programs and hidden dependency/build trees are excluded
from source discovery.
The generator and guard share [source discovery](../scripts/project_sources.py).

`lakefile.toml` owns library names, source directories and roots. The generated
[AuditScope.lean](../Tests/Project/AuditScope.lean) selects those roots.
[Project audit](../Tests/Project/README.md) explains generated imports and selection.
No separate component/module registry is maintained.

## Manual CI validation

GitHub Actions has two manual entry points. Pushes, pull requests and schedules do not start
these workflows. After the workflow files are merged to the default branch, open **Actions**,
choose an entry, select the branch and click **Run workflow**.

| Entry | Input | Fixed checks |
| --- | --- | --- |
| [Lean: Full validation](../.github/workflows/lean.yml) | Branch only | All default targets and regressions, full project axiom/coverage audit, frontend and the existing actual-output checks. Heavy certificates run in the serial order above. |
| [Lean: Component validation](../.github/workflows/component.yml) | Branch and one component | Component implementation, owning Lean regressions, owning source coverage, imported-project axiom audit, project Python regressions and applicable output checks below. |

Components are QWIRE, SQIR, VOQC, VQO, HeisenbergLogic, VyZX, ViCAR and TensorLean. There are
no test or heavy-check toggles: selected component regressions are always included. Selecting
HeisenbergLogic includes its full heavy certificates; this is not an exclusion profile.

The full workflow is also reusable through `workflow_call`; the component entry delegates
to it, sharing setup and check definitions. Neither entry runs automatically. Old branch
workflow definitions must be synchronized if they still contain automatic triggers.

```sh
# Run the full fixed suite on main.
gh workflow run lean.yml --ref main

# Run TensorLean and its fixed component suite on main.
gh workflow run component.yml --ref main -f component=TensorLean
```

The corresponding local component command is:

```sh
python -B -m scripts.check_component TensorLean
```

This builds the implementation and its `Tests.<Component>` facade, then runs a fresh audit
through [AuditCore](../Tests/Project/AuditCore.lean), without importing `Tests` or the full
project audit entry. It requires every source module under the component and its regression
prefix to be loaded and selected. Every actually imported project dependency is audited too,
including legitimate cross-component regression helpers. Unused dependency modules are not
claimed as covered. An accidental full-project audit import is rejected.

Implementation compilation already checks the theorems in implementation modules. The owning
regressions add their separate consumer examples. The selected source coverage and the
full-project coverage are distinct claims, using the same allowed-axiom policy and private
import view. Full coverage remains unchanged and still detects sources omitted from facades.

The shared workflow additionally runs these existing output checks when applicable:

| Selection | Additional checks |
| --- | --- |
| ViCAR | Node typecheck/layout tests, checked-in bundle agreement and actual Lean display fixtures. |
| SQIR | Small executable Shor circuit export/check and checked measurement receipts. |
| VQO | Native OQASM, Fourier arithmetic, OQIMP and PQASM fixture export/checks. |
| HeisenbergLogic | Symbolic, normalization and measurement fixture checks, plus source-scale benchmark outputs. |
| Full | All of the above and the existing standard-library Python import smoke check. |

The workflow owns exact commands. Other component-independent checks remain separate commands
in their validation guides. Run summaries identify the requested scope and commit, and the
component checker reports actual source/dependency coverage. A selected-component success is
not a full-project validation result. These CI controls do not change the local completion
requirements above.

### Project build cache

The shared workflow restores `.lake/build` before building, separately from the existing
Mathlib cache. [Cache planning](../scripts/project_cache.py) hashes the runner OS,
architecture and Linux release, plus the exact toolchain and dependency/build configuration.
The checked-in `ViCAR/widget/dist/diagram.js` has a separate byte/presence fingerprint in that
same compatibility boundary: `ViCAR.Display.Panel` embeds it with `include_str`, but the pinned
Lean/Lake does not record this external input in the module trace. Changing or removing the
bundle therefore starts a project build without restoring older embedded contents.
No restore prefix crosses either compatibility boundary.

Lean/build/verification sources, workflow files and ordinary widget source/build/test inputs
determine the remaining key. Compatible older source revisions can warm an incremental build,
where Lake still checks its traces and rebuilds affected modules. Other generated output,
dependencies and prose do not create new artifact keys.

Full and component saves use distinct keys. Full runs restore only earlier full caches;
component runs may additionally use compatible full artifacts. A component cache never
supplies a full-run cache key. Every selected build, regression, fresh axiom/coverage audit
and applicable output check still runs on a cache hit. Cache presence is not a validation
result or a completion receipt.

The explicit save step runs only after all selected checks succeed and an exact cache was
not already restored. Existing keys are immutable; source changes create new keys. Restore
or upload failures leave the validation checks intact and only lose the performance benefit.
There is no new automatic workflow trigger or user-facing option.

GitHub also applies its normal branch/default-branch access rules and eviction policy, so
cache availability is not guaranteed. See the
[GitHub cache reference](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching)
and [official cache action](https://github.com/actions/cache) for service behavior. Cache-key
compatibility, source changes, scope isolation and workflow wiring are exercised by
[project cache regressions](../Tests/Project/test_project_cache.py).

## Results and source correspondence

Report the commands run, their outcomes and any failed or skipped checks. Distinguish focused
checks, full build/audit results and finite independent execution evidence.
[Dated validation snapshots](history/ValidationStages.md) record historical results and counts;
they are not current build status or a substitute for rerunning relevant checks.

`Completed` in the [main README](../README.md#overview) marks completion of the initial
implementation scope described by the component source contracts. Those contracts state Lean
representations and execution boundaries; they do not establish machine-checked Coq-to-Lean
equivalence. [Source review snapshots](history/SourceReviews.md) preserve historical findings.
