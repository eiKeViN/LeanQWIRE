# Whole-project axiom audit

`Axioms.lean` imports the public implementation and regression aggregates, then checks the
transitive axiom dependencies of their imported project and staging declarations.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

The coverage reporter reruns the same audit after loading the full test aggregate.
`AuditScope.lean` owns the shared module selector; `test_audit_coverage.py` exercises coverage
failures and source discovery.

For running the audit and its source-module coverage guard, read
[Whole-project validation](../../docs/Validation.md).
