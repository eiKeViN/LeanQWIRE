# Whole-project validation

From the repository root, use the pinned toolchain and manifests:

```sh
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
excluded. Library selection comes from `lakefile.toml`; audit selection is shared in
[AuditScope.lean](../Tests/Project/AuditScope.lean). No extra component registry is maintained.
Run `lake build` first so the reporter uses rebuilt project artifacts.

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

The [Lean workflow](../.github/workflows/lean.yml) runs `lake build` on pushes and pull requests.
It also runs the audit coverage guard and its regression tests, then imports the
standard-library Python entry points listed there as a smoke check.
Importing those modules does not execute their fixture checks.

The workflow also exports a small constructed Shor circuit, checks its native-gate amplitudes
and QASM, runs simulator self-tests, and checks the expected factor from fixed measurement receipts.
It exports the VQO classical/OQASM and Fourier arithmetic fixtures and runs their independent
complete-state native checks, including literal-source rejection and fault-injection regressions.
It also checks imperative-compiler native outputs and actual full-word classical oracle ASTs,
with the separate numerical, Boolean and literal-counterexample scopes in the VQO guide.
PQASM fixtures compare actual native gates to independent Fourier/phase/Hadamard kernels,
including separately compiled inverses, adjoints and source/domain rejection cases.
The workflow defines the exact commands, inputs and assertions. Other component fixture checks
and the end-to-end Shor sampling runner remain separate validation commands.

## Results and source correspondence

[Dated validation snapshots](history/ValidationStages.md) record historical results and
counts. They are not a current build status or a substitute for rerunning relevant checks.

`Completed` in the [main README](../README.md#overview) marks completion of the initial
implementation scope described by the component source contracts. Those contracts state the
Lean representations and execution boundaries; they do not establish machine-checked
Coq-to-Lean equivalence. [Source review snapshots](history/SourceReviews.md) preserve historical
findings. Toolchain and dependency versions are fixed by `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` in the repository root.
