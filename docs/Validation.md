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

## CI coverage

The [Lean workflow](../.github/workflows/lean.yml) runs on pushes to `main` that change Lean
sources, Python verification code, the pinned toolchain/dependency configuration or the workflow
itself. Documentation-only changes, other branch pushes, pull-request events and tag pushes
do not trigger it. The workflow owns the exact path filters; extend them when CI starts consuming
new kinds of build or verification inputs. Changes to code and documentation together still run CI.

The diagram frontend is also a build input: `ViCAR/widget/**` changes trigger the
workflow. Its Node checks typecheck, exercise layout/request handling and compare
the checked-in widget bundle with its source before the Lean build.

Local validation remains the responsibility of branch and pull-request authors. Before resuming
an existing branch, synchronize its workflow with current `main`: GitHub uses the workflow at
the event's commit/ref, so an older branch can retain the old triggers.

Triggered runs check generated wiring before setup, build all default targets, check audit
coverage and run generation/coverage regressions. The workflow also owns its Python import
smoke checks, selected actual-output checks and checked-runner examples. Importing a module
does not execute its fixtures. Checks not invoked by the workflow remain separate validation
commands even when their modules appear in the import smoke check.

## Results and source correspondence

Report the commands run, their outcomes and any failed or skipped checks. Distinguish focused
checks, full build/audit results and finite independent execution evidence.
[Dated validation snapshots](history/ValidationStages.md) record historical results and counts;
they are not current build status or a substitute for rerunning relevant checks.

`Completed` in the [main README](../README.md#overview) marks completion of the initial
implementation scope described by the component source contracts. Those contracts state Lean
representations and execution boundaries; they do not establish machine-checked Coq-to-Lean
equivalence. [Source review snapshots](history/SourceReviews.md) preserve historical findings.
