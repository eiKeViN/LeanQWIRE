# Whole-project checks

`Axioms.lean` imports every public implementation aggregate and its regression suite, and audits the transitive
axiom dependencies of all imported implementation, regression and staging declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

Run `lake build` from the repository root to build all packages and run this audit.

See the [whole-project validation guide](../../docs/Testing.md).
