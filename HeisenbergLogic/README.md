# Heisenberg logic

Exact Pauli operators, sound Heisenberg rules and executable symbolic propagation for the
existing SQIR circuits. The semantic core covers multiqubit strings and H/S/T/CNOT rules;
the symbolic layer computes finite additive assertions with exact coefficients. Phase-aware
generator normalization preserves their simultaneous row constraints. Measured programs retain
classical outcomes and support sound generator updates and conditional circuit execution.

```lean
import HeisenbergLogic
```

- To review operators, gate rules and logical premises, read [Contracts](docs/Contracts.md).
- To use structured predicates and restricted reverse semantics, read [Predicates](docs/contracts/Predicates.md).
- To compute and check propagated assertions, read [Symbolic propagation](docs/contracts/Symbolic.md).
- To normalize monomial generator families, read [Generator normalization](docs/contracts/Stabilizer.md).
- To establish stabilizer dimensions and product-state separation, read [Stabilizer spaces](docs/contracts/StabilizerSpaces.md).
- To reason about measurement and classical branches, read [Measurement](docs/contracts/Measurement.md).
- To verify complete programs with exact symbolic certificates, read [Automation](docs/contracts/Automation.md).
- To use graph, Toffoli, code and correction clients, read [Applications](docs/contracts/Applications.md).
- To review the pinned upstream scope and adaptations, read [Source map](docs/SourceMap.md).
- To select regressions, read [Test coverage](../Tests/HeisenbergLogic/docs/Coverage.md).
- To run the package checks and project audit, read [Validation](docs/Validation.md).

Coq tactic syntax is served by typed Lean verification interfaces; the source map records adaptations.
