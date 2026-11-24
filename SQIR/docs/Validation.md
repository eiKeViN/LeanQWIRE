# SQIR validation

Run all commands below from the repository root. Start with `lake build SQIR +Tests.SQIR`;
final acceptance and the current CI scope are described in the [whole-project checks](../../docs/Testing.md).
The fixture exports and Python checks below must be run separately; that build command does not invoke them.
Regressions are indexed in [Tests.SQIR](../../Tests/SQIR/docs/Coverage.md).
Implementation and test modules use matching families. For a focused decomposition change,
for example, build `SQIR.GateDecompositions.Basic` and `Tests.SQIR.GateDecompositions.Basic`;
complete-family facades are for imports, not replacements for the final whole-project audit.

All three fixture exporters write JSON during Lean elaboration through `run_cmd`.
Invoke them as shown, without `--run`, then run the corresponding Python checker.

For native decomposition changes:

```sh
lake env lean scripts/sqir/ExportDecompositionFixtures.lean
python -B -m scripts.sqir.check_decompositions /tmp/leanqwire-decomposition-fixtures.json
```

For algorithm/QEC example changes:

```sh
lake env lean scripts/sqir/ExportExampleFixtures.lean
python -B -m scripts.sqir.check_examples /tmp/leanqwire-example-fixtures.json
lake env lean scripts/sqir/ExportRemainingFixtures.lean
python -B -m scripts.sqir.check_remaining_examples /tmp/leanqwire-remaining-fixtures.json
```

These Python checkers use the standard library. They consume actual native lists or measured
programs and compare independent intended amplitudes/density sums. Preserve global and relative
phases, branch multiplicities, spectators and actual ancilla traces; select fixtures appropriate
to the changed contract.

The existing output overrides are:

| Exporter | Output environment variable | Default JSON path |
| --- | --- | --- |
| `ExportDecompositionFixtures.lean` | `LEANQWIRE_DECOMP_OUTPUT` | `/tmp/leanqwire-decomposition-fixtures.json` |
| `ExportExampleFixtures.lean` | `LEANQWIRE_EXAMPLE_OUTPUT` | `/tmp/leanqwire-example-fixtures.json` |
| `ExportRemainingFixtures.lean` | `LEANQWIRE_REMAINING_OUTPUT` | `/tmp/leanqwire-remaining-fixtures.json` |

If an override is set, pass that same output path to the corresponding Python checker.
See [example promises and error models](../Examples/docs/Coverage.md),
[Shor validation](../Shor/docs/Validation.md) and [historical results](../../docs/history/ValidationStages.md).
