# QWIRE validation

Run `lake build QWIRE +Tests.QWIRE`; final project acceptance uses the [whole-project checks](../../docs/Testing.md).
Regression responsibilities are indexed in [Tests.QWIRE](../../Tests/QWIRE/docs/Coverage.md).
Regressions now mirror the implementation groups. `Tests/QWIRE/Frontend/Regression.lean` is
test-only; moved files retain their declaration namespaces. Select imports by module path, not proof namespace.

For QASM/frontend/oracle changes:

```sh
lake env lean --run scripts/qwire/ExportFixtures.lean /tmp/leanqwire-qasm-fixtures
python -B -m scripts.qwire.check_qasm /tmp/leanqwire-qasm-fixtures
```

The external parser/checker needs Qiskit and NumPy. It checks seven actual exports, output
interfaces and static Boolean/ripple behavior with clean scratch and complex coherent inputs.
Dynamic fixtures are parser checks, not external dynamic simulations. Exact circuit wrappers
separately prove preparation and cleanup. Preserve the [QASM contract](../QASM/docs/ExportContract.md)
and [source-symmetry counterexample](SourceSymmetry.md).

Coverage includes arbitrary input matrices, classical-coordinate support, safe/asserted
semantics, correlations, off-diagonal entries and actual physical gates. Historical tolerances,
versions and run results are in the [validation snapshots](../../docs/history/ValidationStages.md).
