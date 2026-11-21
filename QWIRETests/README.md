# QWIRE tests

Semantic regressions for the [QWIRE / ReQWIRE implementation](../QWIRE/README.md), covering
matrix semantics, ancilla cleanup, Boolean and arithmetic oracles, coherent controls, amplitudes,
and examples. `Axioms.lean` audits the transitive axiom dependencies of all imported project
declarations, including upstream staging modules.

Run `lake build QWIRETests` from the repository root. These checks also run in the default
`lake build`. See [validation](../docs/Validation.md) for the established contracts and results.
