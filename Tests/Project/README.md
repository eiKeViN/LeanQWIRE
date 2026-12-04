# Whole-project axiom audit

`Axioms.lean` imports the public implementation and regression aggregates, then invokes
`AuditCore.lean` to check the
transitive axiom dependencies of their imported project and staging declarations.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Dependency collection shares Lean's native traversal cache across the selected declarations,
so shared private proof dependencies are traversed once. Module selection and rejection of
unexpected axioms use the same rules for the build audit and the fresh coverage reporter.

The registered library roots in `lakefile.toml` determine audit selection. The shared
source parser and [audit generator](../../scripts/sync_project_audit.py) derive
`AuditScope.lean` and the generated import region in `Axioms.lean`. Implementation facades
and independent regression facades supply the actual import graph; the audit's own ancestor
facades are excluded to avoid an import cycle. Staging modules remain imported by consumers.

The coverage reporter reruns the same audit after loading the full test aggregate, comparing
actual loaded and selected modules with source discovery. Generation does not import every
leaf, so a file omitted from its owning aggregate still fails coverage. Python regressions
exercise both generation and fresh-coverage failures.
Project-cache regressions additionally check platform/pin/embedded-input compatibility,
incremental source restore, full/component key isolation and success-only workflow saves.
A hit never bypasses the selected build or fresh audit.

For running the audit and its source-module coverage guard, read
[Whole-project validation](../../docs/Validation.md).

`AuditCore.lean` contains the same checker without importing component roots. The manual
component runner imports only the chosen implementation/regression facades and this core;
it checks owning source coverage and audits every loaded project dependency. Importing the
full audit entry from that path is rejected. The full reporter retains its existing whole-project
scope and private import view. See [manual CI validation](../../docs/Validation.md#manual-ci-validation).
