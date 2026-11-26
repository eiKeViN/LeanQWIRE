# Whole-project validation

From the repository root, use the pinned toolchain and manifests:

```sh
python -B -m scripts.sync_project_audit --check
lake exe cache get  # setup or dependency-cache refresh
lake build
```

The default targets declared in [lakefile.toml](../lakefile.toml) build the public and regression
aggregates, including the [transitive axiom audit](../Tests/Project/Axioms.lean).
The audit checks the transitive axiom dependencies of imported implementation, regression and
staging declarations; only `propext`, `Classical.choice` and `Quot.sound` are allowed.
The audit itself sees only imported modules. After building, run the coverage guard:

```sh
python -B -m scripts.check_audit_coverage
python -B -m unittest discover -s Tests/Project -p 'test_*.py'
```

The guard derives source modules from Lake library roots and project `.lean` files, then runs
[the Lean reporter](../scripts/ReportAuditCoverage.lean) afresh. The reporter loads `Tests`,
reruns the same axiom audit on that environment, and emits loaded and selected module names.
The guard rejects unregistered source modules, missing imports and selector omissions, including
empty facade modules. Independent `scripts/` programs and hidden dependency/build trees are
excluded. The generator and guard share [source discovery](../scripts/project_sources.py).
`lakefile.toml` owns library names, source directories and roots; the generated
[AuditScope.lean](../Tests/Project/AuditScope.lean) selects those roots. The generated import
region in `Axioms.lean` loads existing library facades and independent regression facades,
excluding the audit's ancestor facades to avoid cycles. Staging libraries without a facade
remain loaded through their consumers. No separate component list is maintained.
Run `lake build` first so the reporter uses rebuilt project artifacts.

After adding or changing library roots or regression facades, regenerate the audit wiring:

```sh
python -B -m scripts.sync_project_audit --write
```

Review and commit the generated changes, then run the checks above. `--check` reports stale
generated files without modifying them. Generation maintains top-level audit entry points;
component aggregates still own their leaf imports, which the fresh coverage guard verifies.

Lean regression suites live under [Tests/](../Tests/README.md). Use `lake build Tests` for
all suites. For one component, build its `Tests.<Component>` aggregate; for example,
`lake build +Tests.QWIRE`.
The project audit is included in the full suite. Module paths use `Tests.*`; named test
declarations keep their existing namespaces.

Every implementation, test and staging module must remain reachable from the project aggregates.
After module moves, rebuild project outputs and run the coverage guard. Separately verify
import acyclicity and the intended public aggregate structure. Keep dependency caches;
old project import metadata must not substitute for the reorganized source graph. Check
documentation links, staging dependency directions and `git diff --check` for relevant changes.
Do not add proof holes, new axioms or `native_decide`; upstream admitted proofs and postulates
must not be imported as axioms.

## Independent executable checks

Follow the affected component's README to its validation guide to select independent checks
for the changed contract. The [component overview](../README.md#overview) links to the
implementation directories.
These exporters and Python checkers live in `scripts/` and run separately from `lake build`.
Exporters must consume actual Lean outputs; the checkers compare independently stated expected
behavior. Run Python entry points from the repository root with
`python -B -m scripts.<component>.<module>`. The [script index](../scripts/README.md) identifies
entry points and optional dependencies, including Qiskit and NumPy for QWIRE's external checks.

## CI coverage

The [Lean workflow](../.github/workflows/lean.yml) runs on pushes to `main` that change Lean
sources, Python verification code, the pinned toolchain/dependency configuration or the workflow
itself. Documentation-only changes, other branch pushes, pull-request events and tag pushes
do not trigger it. The workflow owns the exact path filters; extend them when CI starts consuming
new kinds of build or verification inputs. Changes to code and documentation together still run CI.

Triggered runs check generated audit wiring before setup, then run `lake build`.
Local validation remains the responsibility of branch and pull-request authors.
Before resuming an existing branch, synchronize its workflow with current `main`: GitHub uses
the workflow version at the event's commit/ref, so an older branch can retain the old triggers.
The workflow also runs the audit coverage guard and generation/coverage regression tests, then imports the
standard-library Python entry points listed there as a smoke check.
Importing those modules does not execute their fixture checks.

The workflow also runs selected actual-output checks and checked-runner examples. It owns
which commands run in CI, their inputs and assertions; component validation guides own usage
and evidence limits. Checks not invoked by the workflow remain separate validation commands,
even when their Python modules appear in its import smoke check.

## Results and source correspondence

[Dated validation snapshots](history/ValidationStages.md) record historical results and
counts. They are not a current build status or a substitute for rerunning relevant checks.

`Completed` in the [main README](../README.md#overview) marks completion of the initial
implementation scope described by the component source contracts. Those contracts state the
Lean representations and execution boundaries; they do not establish machine-checked
Coq-to-Lean equivalence. [Source review snapshots](history/SourceReviews.md) preserve historical
findings. Toolchain and dependency versions are fixed by `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` in the repository root.
