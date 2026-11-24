# VOQC validation

This guide runs focused Lean checks and independent numerical checks of actual optimizer,
loop and routing outputs. Regression responsibilities are indexed in
[Tests.VOQC](../../Tests/VOQC/docs/Coverage.md).

## Prerequisites and focused build

Run all commands below from the repository root, with the
[whole-project setup](../../docs/Validation.md) complete. The Python checkers require Python 3
and use only its standard library; there are no optional package dependencies for these checks.

```sh
lake build VOQC +Tests.VOQC
```

This checks the component and its Lean regressions. The default whole-project build also runs
the transitive axiom audit; use [whole-project validation](../../docs/Validation.md) for final
acceptance and current CI scope. Production and regression aggregates are imported by that
audit. Public-interface smoke tests may intentionally import `VOQC` or a group facade;
production modules use implementation leaves to preserve the
[dependency boundary](Architecture.md#source-groups-and-dependencies).

Fixture export and Python checks are separate steps from the Lake build. In each pair below,
the Lean command writes actual outputs to JSON and the Python command independently checks
that file. A successful import smoke test or build does not execute these Python procedures.

## Independent cancellation check

```sh
lake env lean --run scripts/voqc/ExportCancellationFixtures.lean /tmp/sqir-voqc-fixtures.json
python -B -m scripts.voqc.check_cancellation /tmp/sqir-voqc-fixtures.json
```

The [exporter](../../scripts/voqc/ExportCancellationFixtures.lean) emits actual cancellation
outputs. The [checker](../../scripts/voqc/check_cancellation.py) interprets the input/output
gate lists independently and compares amplitudes directly and checks nonincreasing gate count, operand
support and directed CNOT edges. Successful output reports checked circuits, basis columns,
coherent inputs and reductions for that export.

## Optimizer, loop and mapping checks

```sh
lake env lean --run scripts/voqc/ExportVOQCFixtures.lean /tmp/voqc.json
python -B -m scripts.voqc.check_voqc /tmp/voqc.json
```

The [exporter](../../scripts/voqc/ExportVOQCFixtures.lean) covers actual optimizer outputs,
source-rule and blocker cases, malformed inputs, LCR repetitions, evolving routing frames
and directed native decompositions. The [checker](../../scripts/voqc/check_voqc.py) separately
checks emitted lists, pass-specific count/edge promises and explicit rejection cases.

Successful output reports checked circuit, basis-column and coherent-input counts, LCR
results, framed mappings, malformed-input rejections, whole-operator phases, the maximum
amplitude error and changed/reduced/increased output statistics. The reported counts
describe the exported corpus for that run; maintained assertions live in the checker.

## Numerical interpretation

Both checkers use the maximum absolute complex-amplitude error and require it to be strictly
below `1e-12`. They simulate the full declared register, check every basis column and one
normalized complex coherent input per checked word, and retain spectator amplitudes. Qubit
`q` is bit `q` of the basis index. These dense checks use no amplitude pruning or separate
pruning error budget.

Exact passes retain global phase. For phase-equivalent passes, the broader checker infers
one unit scalar from the entire operator and uses it for every basis column and coherent
input; it never fits a separate scalar per column. It also checks the scalar's modulus
against the same tolerance. Mapping checks include non-involutive initial layouts and the
returned final frame, comparing
`output * initialLayout = finalLayout * input` without fitting a phase or discarding a frame.

Finite checks supplement universal Lean proofs. All-real Euler synthesis is noncomputable
and is covered by kernel proofs and singular/trigonometric regressions, not numerical
execution. Use the [contracts](Contracts.md) for transformation-specific count, edge,
workspace and totality promises and their exact domains. Dated corpus sizes and outcomes
belong to the [validation snapshots](../../docs/history/ValidationStages.md).
