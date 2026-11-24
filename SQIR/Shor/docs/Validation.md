# Shor validation

Run these commands from the repository root. Build the matching leaf modules under
`Tests/SQIR/Shor/` and finish with the [whole-project checks](../../../docs/Testing.md).
Run the independent Python checkers below separately; `lake build` alone does not execute them.
Public contracts are in [Mathematics](Mathematics.md) and [Implementation](Implementation.md).
Test directories mirror `RCIR/`, `Arithmetic/`, `QPEGeneral/`, `ContFrac/`, `Reduction/`,
`OrderFinding/`, `Main/` and `ExtrShor/`; shared register/probability/resource and staged
number-theory regressions remain single files. The following targets are starting points;
include other leaf tests affected by the change. Module paths do not rename theorem namespaces.

| Change | Lean targets to pass to `lake build` | Independent checks below |
| --- | --- | --- |
| Mathematical postprocessing | `+Tests.SQIR.Shor.ContFrac.Integration +Tests.SQIR.Shor.Reduction.Postprocess` | Export the math fixtures and run `check_shor_math`. |
| Arithmetic circuits | `+Tests.SQIR.Shor.Arithmetic.ModularMultiply +Tests.SQIR.Shor.RCIR.Native` | Export the small circuit, then run simulator self-tests and the full amplitude comparison below. |
| Export / measurement mapping | `+Tests.SQIR.Shor.ExtrShor.Assembly +Tests.SQIR.Shor.Main.Execution` | Compare emitted QASM with the JSON plan, then run the receipt experiment below. |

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
noise remain execution assumptions. The
[2026-11-23 implementation snapshot](../../../docs/history/ValidationStages.md#constructed-shor-algorithm-and-executable-circuits-2026-11-23)
records the N=3/15/21 general-circuit results. Its N=15 experiment sampled 0 and then 2;
the Lean consumer returned `null` and then factor 3. The runner stopped after the second attempt.
