# QWIRE validation

Run the commands below from the repository root. Use `lake build QWIRE +Tests.QWIRE`
for the Lean component checks; setup, final project acceptance and CI coverage are described
in the [whole-project checks](../../docs/Testing.md).
Regression responsibilities are indexed in [Tests.QWIRE](../../Tests/QWIRE/docs/Coverage.md).
Regressions now mirror the implementation groups. `Tests/QWIRE/Frontend/Regression.lean` is
test-only; moved files retain their declaration namespaces. Select imports by module path, not proof namespace.

For QASM/frontend/oracle changes, run the exporter and Python checker explicitly as separate
commands from the Lean build:

```sh
lake env lean --run scripts/qwire/ExportFixtures.lean /tmp/leanqwire-qasm-fixtures
python -B -m scripts.qwire.check_qasm /tmp/leanqwire-qasm-fixtures
```

Qiskit and NumPy are optional dependencies used by the external Python parser/checker.
Run that checker in an environment where both are available. It checks seven actual exports, output
interfaces and static Boolean/ripple behavior with clean scratch and complex coherent inputs.
Dynamic fixtures are parser checks, not external dynamic simulations. Exact circuit wrappers
separately prove preparation and cleanup. Preserve the [QASM contract](../QASM/docs/ExportContract.md)
and [source-symmetry counterexample](SourceSymmetry.md).

Coverage includes arbitrary input matrices, classical-coordinate support, safe/asserted
semantics, correlations, off-diagonal entries and actual physical gates. Historical tolerances,
versions and run results are in the [validation snapshots](../../docs/history/ValidationStages.md).
