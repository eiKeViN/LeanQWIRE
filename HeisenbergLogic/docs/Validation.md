# Heisenberg logic validation

Use the pinned toolchain and dependency cache described in
[whole-project validation](../../docs/Validation.md). Run commands from the repository root.

```sh
lake build HeisenbergLogic
lake build +Tests.HeisenbergLogic
```

The first command checks the public Pauli, conjugation, logic and example modules. The second
checks the [regression responsibilities](../../Tests/HeisenbergLogic/docs/Coverage.md), including
phase-sensitive rules and the boundary between semantic triples and matrix intertwining.
These are kernel-checked theorems about exact complex matrices, not floating-point simulations.

For final acceptance run:

```sh
lake build
python -B -m scripts.check_audit_coverage
python -B -m unittest discover -s Tests/Project -p 'test_*.py'
```

The full default build includes this component, its regression aggregate and the transitive
axiom audit. The coverage guard independently verifies that all registered source modules are
loaded and selected by that audit. The workflow and the root validation guide own project-wide
procedures; this package adds no external numerical-checker dependency.

The [contracts](Contracts.md) state what the theorems establish. A successful Lean build does
not establish cross-language equivalence to the pinned Coq source.
