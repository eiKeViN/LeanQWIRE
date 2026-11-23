# VOQC validation

Run `lake build VOQC +Tests.VOQC`; final acceptance uses the [whole-project checks](../../docs/Testing.md).
Regressions are indexed in [Tests.VOQC](../../Tests/VOQC/docs/Coverage.md).
Their paths mirror the source groups. Public-interface smoke tests may intentionally import
`VOQC` or a group facade; production modules must use implementation leaves to preserve the
[dependency boundary](Coverage.md#source-groups-and-dependencies).

```sh
lake env lean --run scripts/voqc/ExportCancellationFixtures.lean /tmp/sqir-voqc-fixtures.json
python -B -m scripts.voqc.check_cancellation /tmp/sqir-voqc-fixtures.json
lake env lean --run scripts/voqc/ExportVOQCFixtures.lean /tmp/voqc.json
python -B -m scripts.voqc.check_voqc /tmp/voqc.json
```

Both checkers use the Python standard library. They run actual optimizer outputs, source-rule
and blocker cases, malformed inputs, LCR repetitions, evolving routing frames and directed
native decompositions. Exact passes retain global phase; phase-equivalent passes must use one
unit scalar for the entire operator, never a separately fitted scalar for each basis column.
Mapping checks include non-involutive initial layouts and the returned final frame.

Finite checks supplement universal Lean proofs. All-real Euler synthesis is noncomputable and
is covered by kernel proofs and singular/trigonometric regressions, not numerical execution.
Use the [source contracts](Coverage.md) for transformation-specific count/edge/totality promises;
dated corpus sizes and results are in the [validation snapshots](../../docs/history/ValidationStages.md).
