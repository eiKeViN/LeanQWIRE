# ViCAR validation

Run commands from the repository root with its pinned dependencies. Setup and final
whole-project checks follow [Whole-project validation](../../docs/Validation.md).

For the categorical interfaces, concrete consumers and semantic regressions:

```sh
lake build ViCAR +Tests.ViCAR +Tests.ForMathlib
```

Successful compilation checks the selected theorem statements and generated proof terms.
[Regression coverage](../../Tests/ViCAR/docs/Coverage.md) identifies which behaviors are
exercised. In particular, relation/equality mismatch, representative choice, naturality
descent and law availability are semantic checks rather than import-only smoke tests.
The [shared mathematical suites](../../Tests/ForMathlib/README.md) exercise the
extracted foundations without importing ViCAR, including exponentials in a category
proved to have no terminal object, and both positive and negative natural-isomorphism cases.

The default project targets include ViCAR and the regression aggregate. After changing
roots or regression facades, regenerate the audit wiring and then run the full build,
audit coverage guard and project Python regressions described in the root guide.

The later C3–C7 packages add model/tactic/display-specific procedures when implemented.
A successful foundation build does not establish their pending behavior.
