# Heisenberg logic

Exact Pauli operators, sound Heisenberg rules and executable symbolic propagation for the
existing SQIR circuits. The semantic core covers multiqubit strings and H/S/T/CNOT rules;
the symbolic layer computes finite additive assertions with exact coefficients. Phase-aware
generator normalization preserves their simultaneous row constraints.

```lean
import HeisenbergLogic
```

- To review operators, gate rules and logical premises, read [Contracts](docs/Contracts.md).
- To compute and check propagated assertions, read [Symbolic propagation](docs/contracts/Symbolic.md).
- To normalize monomial generator families, read [Generator normalization](docs/contracts/Stabilizer.md).
- To review the pinned upstream scope and adaptations, read [Source map](docs/SourceMap.md).
- To select regressions, read [Test coverage](../Tests/HeisenbergLogic/docs/Coverage.md).
- To run the package checks and project audit, read [Validation](docs/Validation.md).

Measurement, reverse completeness and separability remain later work packages.
