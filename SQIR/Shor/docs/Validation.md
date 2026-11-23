# Shor validation

Run the matching leaf modules under `Tests/SQIR/Shor/` and finish with the
[whole-project checks](../../../docs/Testing.md). Public contracts are in
[Mathematics](Mathematics.md) and [Implementation](Implementation.md).
Test directories mirror `RCIR/`, `Arithmetic/`, `QPEGeneral/`, `ContFrac/`, `Reduction/`,
`OrderFinding/`, `Main/` and `ExtrShor/`; shared register/probability/resource and staged
number-theory regressions remain single files. For example, target
`lake build +Tests.SQIR.Shor.RCIR.Native +Tests.SQIR.Shor.OrderFinding.OrderRecovery`.
These are module paths; explicit theorem namespaces remain unchanged.

Exact classical/bridge fixtures:

```sh
lake env lean --run scripts/shor/ExportShorMathFixtures.lean /tmp/shor-math-fixtures.json
python -B -m scripts.shor.check_shor_math /tmp/shor-math-fixtures.json
```

Actual general arithmetic/native export and end-to-end experiment:

```sh
lake env lean --run scripts/shor/ExportShorCircuit.lean 3 2 /tmp/shor-small 2
python -B -m scripts.shor.check_shor_circuits --self-test --qasm /tmp/shor-small.json
python -B -m scripts.shor.run_shor 15 --attempts 4 --base 2 --precision 3
```

The standard-library checkers compare exact classical results or simulate every emitted gate
against direct modular-exponentiation/inverse-DFT amplitudes. Retain global phase, full clean
workspace and invalid-residue checks; QASM checks also cover every angle/operand and the BE-to-
classical measurement map. The runner's receipts pass through the same Lean factor consumer.

Precision/base overrides are circuit experiments, not empirical checks of the default-width
uniform-base success rate. Numerical tolerances and sparse-pruning budgets supplement exact
kernel proofs. External RNG, parser/backend Born conformance, floating-point realization and
noise remain execution assumptions. The [dated snapshots](../../../docs/history/ValidationStages.md)
record the N=3/15/21 general-circuit results and the measured 0→2, null→3 factoring trace.
