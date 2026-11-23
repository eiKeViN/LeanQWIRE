# SQIR validation

Run `lake build SQIR +Tests.SQIR`; final acceptance uses the [whole-project checks](../../docs/Testing.md).
Regressions are indexed in [Tests.SQIR](../../Tests/SQIR/docs/Coverage.md).
Implementation and test modules use matching families. For a focused decomposition change,
for example, build `SQIR.GateDecompositions.Basic` and `Tests.SQIR.GateDecompositions.Basic`;
complete-family facades are for imports, not replacements for the final whole-project audit.

For native decomposition changes:

```sh
lake env lean scripts/ExportDecompositionFixtures.lean
python -B scripts/check_decompositions.py /tmp/leanqwire-decomposition-fixtures.json
```

For algorithm/QEC example changes:

```sh
lake env lean scripts/ExportExampleFixtures.lean
python -B scripts/check_examples.py /tmp/leanqwire-example-fixtures.json
lake env lean scripts/ExportRemainingFixtures.lean
python -B scripts/check_remaining_examples.py /tmp/leanqwire-remaining-fixtures.json
```

These Python checkers use the standard library. They consume actual native lists or measured
programs and compare independent intended amplitudes/density sums. Preserve global and relative
phases, branch multiplicities, spectators and actual ancilla traces; select fixtures appropriate
to the changed contract. `LEANQWIRE_DECOMP_OUTPUT` overrides the decomposition export path.
See [example promises and error models](../Examples/docs/Coverage.md),
[Shor validation](../Shor/docs/Validation.md) and [historical results](../../docs/history/ValidationStages.md).
