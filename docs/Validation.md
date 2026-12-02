# Whole-project validation

Run commands from the repository root.

## Completion requirements

Keep pins in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` stable. Change them
only for a task that includes an intentional version update; validate with those versions.

Before declaring implementation work complete, run all
[final whole-project checks](#final-whole-project-checks) and applicable component checks.
This covers Lean, regressions, Python verification, imports, library roots and build/audit
configuration. All required checks must pass.

Documentation-only work uses the [documentation checks](Documentation.md#migration-and-review).
Report these separately from build/audit results. Mixed implementation/documentation changes
use the full gate.

The transitive audit permits only `propext`, `Classical.choice` and `Quot.sound`. Do not add
proof holes, new axioms or `native_decide`, including admitted upstream proofs or postulates.

## Setup

Keep dependency caches. For initial setup or a cache refresh:

```sh
lake exe cache get
```

## Development checks

Follow the affected component's README to its contracts, coverage and validation guide. The
[component overview](../README.md#overview) and [test index](../Tests/README.md) locate these.

```sh
lake build +Tests.QWIRE  # example: one component's regression aggregate
lake build Tests        # all regression suites, including the project audit
```

Use [Lean code quality](LeanCodeQuality.md#reviewing-a-change) for public-API and consumer checks.

## Source graph and audit wiring

Keep every implementation, test and staging module reachable from the project aggregates.
When adding or moving modules, check owning facade imports, acyclicity, public aggregate
structure and staging dependency directions.

After changing library roots or regression facades, regenerate audit entry points:

```sh
python -B -m scripts.sync_project_audit --write
```

Generation wires top-level audit entry points; component facades still need their leaf
imports. Review and commit generated changes before final validation.

## Final whole-project checks

Run in order on the final implementation:

```sh
python -B -m scripts.sync_project_audit --check
lake build
python -B -m scripts.check_audit_coverage
python -B -m unittest discover -s Tests/Project -p 'test_*.py'
```

1. Reject stale generated wiring without rewriting it.
2. Build every default target in [lakefile.toml](../lakefile.toml), including implementations,
   regression aggregates and the [axiom audit](../Tests/Project/Axioms.lean).
3. Freshly load rebuilt artifacts and verify source-module reachability and audit selection.
4. Exercise generation and coverage checks, including failure cases.

Run applicable [independent executable checks](#independent-executable-checks), and check
changed documentation links and `git diff --check`.

## Independent executable checks

Component validation guides specify commands, dependencies, numerical budgets and result
interpretation. Export actual Lean outputs and compare them with independently stated
expectations. These checks run separately from `lake build`.

Invoke Python entry points with `python -B -m scripts.<component>.<module>`. The
[script index](../scripts/README.md) lists tools and optional dependencies, including
Qiskit/NumPy for QWIRE's external checks.

## Audit mechanism

The coverage guard derives expected modules from Lake roots and project `.lean` files using
[source discovery](../scripts/project_sources.py), shared with the generator. It runs the
[Lean reporter](../scripts/ReportAuditCoverage.lean) afresh after building; the reporter loads
`Tests` and reruns the audit. Unregistered modules, missing imports and selector omissions
fail coverage, including empty facades. Independent `scripts/` programs and hidden
dependency/build trees are excluded from discovery.

[Project audit](../Tests/Project/README.md) explains generated imports and selection.
`lakefile.toml` owns library names, source directories and roots; generated
[AuditScope.lean](../Tests/Project/AuditScope.lean) selects them. Use this derived inventory
rather than a separate component/module registry.

## CI coverage

The [Lean workflow](../.github/workflows/lean.yml) runs only on pushes to `main` matching its
path filters: Lean sources, Python verification, pins/build configuration or the workflow
itself. Extend the filters when CI consumes new kinds of input.

Before resuming an existing branch, synchronize its workflow with current `main`: GitHub uses
the workflow at the event's commit/ref. Authors remain responsible for local validation.

The workflow defines its executed checks: generated wiring, builds, audit coverage,
generation/coverage regressions, Python import smoke checks and selected actual-output/runner
examples. Imports do not execute fixtures. Component guides own usage and evidence limits.

## Results and source correspondence

Report commands, outcomes and failed or skipped checks. Distinguish focused
checks, full build/audit results and finite independent execution evidence. Keep source
correspondence reviews separate from Lean validation.

[Dated validation records](history/ValidationStages.md) and
[source reviews](history/SourceReviews.md) preserve revision-bound results. Use the
[project overview](../README.md#overview) for implementation-status meanings and component
contracts for semantic guarantees.
