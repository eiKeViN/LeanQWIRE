# QWIRE tests

Module names below are relative to `QWIRETests/`.

Semantic regressions for the [QWIRE / ReQWIRE implementation](../../QWIRE/README.md), covering
matrix semantics, ancilla cleanup, Boolean and arithmetic oracles, coherent controls, amplitudes,
and examples. `Axioms.lean` audits the transitive axiom dependencies of all imported project
declarations, including upstream staging modules.

Run `lake build QWIRETests` from the repository root. These checks also run in the default
`lake build`. See [validation](../../QWIRE/docs/Validation.md) for commands and links to dated results.
