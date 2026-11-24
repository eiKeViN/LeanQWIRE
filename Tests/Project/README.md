# Whole-project axiom audit

`Axioms.lean` imports the public implementation and regression aggregates, then checks the
transitive axiom dependencies of their imported project and staging declarations.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

For running the audit and separately checking source-module reachability, read
[Whole-project validation](../../docs/Testing.md).
