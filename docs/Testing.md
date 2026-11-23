# Whole-project validation

From the repository root, use the pinned toolchain and manifests:

```sh
lake exe cache get  # setup or dependency-cache refresh
lake build
```

The four default targets build all public and regression aggregates and the
[transitive axiom audit](../Tests/Project/README.md). Only `propext`, `Classical.choice` and
`Quot.sound` are allowed; every implementation/test/staging module must remain reachable.
Upstream admitted proofs and postulates are not imported as axioms.
Do not add proof holes, new axioms or `native_decide`. Check documentation links, staging
dependency directions and `git diff --check` for relevant changes.

Lean regression suites live under [Tests/](../Tests/README.md). Use `lake build Tests` for
all suites, or `lake build +Tests.QWIRE`, `+Tests.SQIR` or `+Tests.VOQC` for a component.
The project audit is included in the full suite; executable exporters and external checks remain
in `scripts/`. Module paths use `Tests.*`; named test declarations keep their existing namespaces.

After module moves, check ordinary and `meta import` targets against actual source files,
verify reachability and acyclicity, and rebuild project outputs. Keep dependency caches;
old project import metadata must not substitute for the reorganized source graph.

Use the touched component's [QWIRE](../QWIRE/docs/Validation.md),
[SQIR](../SQIR/docs/Validation.md), [Shor](../SQIR/Shor/docs/Validation.md) or
[VOQC](../VOQC/docs/Validation.md) guide for meaningful independent checks. Exporters must
consume actual Lean outputs rather than a second hand-written implementation.
The [script index](../scripts/README.md) identifies entry points and optional dependencies.

[Dated validation snapshots](history/ValidationStages.md) record historical results and
counts. They are not a current build status or a substitute for rerunning relevant checks.

## Source correspondence

Implemented status refers to the checked source-responsibility contracts linked from the
[main README](../README.md#overview). These are Lean counterparts, not a Coq-to-Lean translation
or a machine-checked cross-assistant equivalence. Component contracts record representation
and execution boundaries. [Source review snapshots](history/SourceReviews.md) preserve
historical findings. Toolchain and dependency versions are fixed by `lean-toolchain`,
`lakefile.toml` and `lake-manifest.json` in the repository root.
