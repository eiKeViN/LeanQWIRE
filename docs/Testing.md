# Whole-project validation

From the repository root, use the pinned toolchain and manifests:

```sh
lake exe cache get  # setup or dependency-cache refresh
lake build
```

The four default targets, `QWIRE`, `SQIR`, `VOQC` and `Tests`, build the public and regression
aggregates, including the [transitive axiom audit](../Tests/Project/Axioms.lean).
The audit checks the transitive axiom dependencies of imported implementation, regression and
staging declarations; only `propext`, `Classical.choice` and `Quot.sound` are allowed.
It does not scan source files or detect modules missing from the import graph.

Lean regression suites live under [Tests/](../Tests/README.md). Use `lake build Tests` for
all suites, or `lake build +Tests.QWIRE`, `+Tests.SQIR` or `+Tests.VOQC` for a component.
The project audit is included in the full suite. Module paths use `Tests.*`; named test
declarations keep their existing namespaces.

Every implementation, test and staging module must remain reachable from the project aggregates.
After module moves, separately compare ordinary and `meta import` targets with actual source
files, verify reachability and acyclicity, and rebuild project outputs. Keep dependency caches;
old project import metadata must not substitute for the reorganized source graph. Check
documentation links, staging dependency directions and `git diff --check` for relevant changes.
Do not add proof holes, new axioms or `native_decide`; upstream admitted proofs and postulates
must not be imported as axioms.

## Independent executable checks

Use the touched component's [QWIRE](../QWIRE/docs/Validation.md),
[SQIR](../SQIR/docs/Validation.md), [Shor](../SQIR/Shor/docs/Validation.md) or
[VOQC](../VOQC/docs/Validation.md) guide to select independent checks for the changed contract.
These exporters and Python checkers live in `scripts/` and run separately from `lake build`.
Exporters must consume actual Lean outputs; the checkers compare independently stated expected
behavior. Run Python entry points from the repository root with
`python -B -m scripts.<component>.<module>`. The [script index](../scripts/README.md) identifies
entry points and optional dependencies, including Qiskit and NumPy for QWIRE's external checks.

## CI coverage

The [Lean workflow](../.github/workflows/lean.yml) runs `lake build` on pushes and pull requests.
It also imports the standard-library SQIR, VOQC and Shor Python entry points as a smoke check.
Importing those modules does not execute their fixture checks.

The workflow executes the Shor circuit export for `N=3`, `a=2`, precision `2`, checks its emitted
gates and matching QASM with simulator self-tests, and feeds fixed measurement receipts through
the Lean consumer for `N=15`, asserting factor `3`. Other component fixture checks and the
end-to-end Shor sampling runner remain separate validation commands.

## Results and source correspondence

[Dated validation snapshots](history/ValidationStages.md) record historical results and
counts. They are not a current build status or a substitute for rerunning relevant checks.

`Completed` in the [main README](../README.md#overview) marks completion of the initial
implementation scope described by the component source contracts. Those contracts state the
Lean representations and execution boundaries; they do not establish machine-checked
Coq-to-Lean equivalence. [Source review snapshots](history/SourceReviews.md) preserve historical
findings. Toolchain and dependency versions are fixed by `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` in the repository root.
