# Shor validation

Run commands from the repository root with the pinned Lean/Lake dependencies available.
The independent Python tools use the standard library; no optional Python package or hardware
backend is required. Follow [whole-project validation](../../../docs/Validation.md) for setup
and final `lake build`, including the project audit. A Lean build does not run these Python
checkers. Use [regression coverage](../../../Tests/SQIR/Shor/docs/Coverage.md) to select affected
leaf tests and [contracts](Contracts.md) to interpret their guarantees.

## Focused Lean checks

| Change | Starting targets to pass to `lake build` | Independent procedure |
| --- | --- | --- |
| Mathematical postprocessing | `+Tests.SQIR.Shor.ContFrac.Integration +Tests.SQIR.Shor.Reduction.Postprocess` | [Exact mathematical fixtures](#exact-mathematical-fixtures). |
| Arithmetic circuits | `+Tests.SQIR.Shor.Arithmetic.ModularMultiply +Tests.SQIR.Shor.RCIR.Native` | [Native-circuit and QASM checks](#native-circuit-and-qasm-checks). |
| Export / measurement map | `+Tests.SQIR.Shor.ExtrShor.Assembly +Tests.SQIR.Shor.Main.Execution` | Native/QASM comparison and [receipt procedures](#export-and-receipt-procedures). |

Include other affected leaves from the regression index. Test paths mirror implementation
families; declaration namespaces need not match the paths. These targets check Lean proofs and
executable guards, while independent checks compare actual exported values or instruction lists.

## Exact mathematical fixtures

```sh
lake env lean --run scripts/shor/ExportShorMathFixtures.lean /tmp/shor-math-fixtures.json
python -B -m scripts.shor.check_shor_math /tmp/shor-math-fixtures.json
```

The exporter writes actual nearest samples, decoded BE register values, finite candidate
lists, modularly validated orders and factor outputs. The checker uses integers and `Fraction`
with an independent forward convergent recurrence and source-style exponentiation. It checks
upward nearest rounding and signed phase error `[-1/(2Q),1/(2Q))`, candidate lists of length
`2*m+2`, minimum/first-accepted agreement, checked factors and exact-order recovery under the
fixture's true-order/coprime-phase/precision conditions. There is no numerical tolerance.
Power-of-two-grid fixtures have no exact half-grid ties; general non-dyadic ties have separate
kernel regressions. The tools print their current fixture/category counts; successful finite
execution supplements the universal theorems and does not replace them.

## Native-circuit and QASM checks

```sh
lake env lean --run scripts/shor/ExportShorCircuit.lean 3 2 /tmp/shor-small 2
python -B -m scripts.shor.check_shor_circuits --self-test --qasm /tmp/shor-small.json
```

The exporter writes `/tmp/shor-small.json` and `/tmp/shor-small.qasm`, and prints JSON metadata.
The checker simulates every emitted U3/CNOT instruction using sparse complex amplitudes and
compares the complete final state with a direct modular-exponentiation/inverse-DFT amplitude
formula. It uses no period-finding, ideal modular-gate or postprocessing oracle. The comparison
retains global phase and all workspace coordinates; it sums invalid-residue and dirty-workspace
mass rather than postselecting either away. The reference places reversed estimator bits in
physical low coordinates, reversed BE data bits next, and all scratch coordinates above them.
`--qasm` compares every serialized instruction, exact angle, operand and measurement map to the
JSON. Exported gate counts and the proved-budget metadata are checked against the actual list.
The self-tests include deliberate rejection of a global-phase error.

The following are the checker's numerical criteria, with default amplitude tolerance
`tau=1e-8` and pruning threshold `epsilon=1e-14`:

| Quantity | Acceptance criterion |
| --- | --- |
| Full amplitude error | Both maximum coordinate error and Euclidean L2 error are at most `tau`; no global-phase alignment is applied. |
| Actual/reference squared norms | Each differs from one by at most `tau`. |
| Dirty-workspace and invalid-residue probability mass | Each is at most `tau^2`. |
| Sparse pruning | Amplitudes of magnitude at most `epsilon` may be discarded after a mixing U3 step; the accumulated sum of discarded two-norms must be at most `tau/4`. |

CLI overrides must satisfy `0<tau<1` and `0<=epsilon<tau/4`. The JSON report gives norm,
maximum/L2 error, workspace/invalid mass, pruning sum, support, gate count and QASM-check status.
A successful check is finite numerical evidence for the supplied actual gate list, separate
from exact kernel proofs and cross-language source correspondence.

## Export and receipt procedures

For a default-precision export and independent QASM comparison:

```sh
lake env lean --run scripts/shor/ExportShorCircuit.lean 15 2 /tmp/shor15
python -B -m scripts.shor.check_shor_circuits --qasm /tmp/shor15.json
```

Inputs are modulus `N>1`, base `0<a<N`, output prefix and optional natural precision. Omit the
precision argument to use `estimatorWidth N`, as in the success theorem. A noncoprime base
writes a `classical-factor` JSON result and no QASM quantum job. A coprime base writes the
exact-angle native plan and OpenQASM 2 text. Its exact counts and gate budget are quantum
resource metadata, not a bound on classical big-integer planning time.

Create an example receipt file and pass it to the same Lean consumer as the proof:

```sh
python -c 'import json; from pathlib import Path; Path("/tmp/shor-receipts.json").write_text(json.dumps([{"base":2,"sample":128},{"base":2,"sample":64}]))'
lake env lean --run scripts/shor/RunShorMeasurements.lean 15 /tmp/shor-receipts.json
```

The input is a JSON array of natural-valued `base`/`sample` objects. Malformed JSON is rejected;
out-of-range bases/samples produce no factor for that receipt. The output reports modulus,
estimator width, receipt count and the first checked factor (or `null`); the example returns
factor three. If export used an experimental precision, pass the same final precision to
`RunShorMeasurements`. Factor soundness holds for every precision.

## Runner and backend experiments

A small factoring demonstration and a default-width uniform-base run use:

```sh
python -B -m scripts.shor.run_shor 15 --attempts 4 --base 2 --precision 3
python -B -m scripts.shor.run_shor 15 --attempts 8
```

The runner chooses fresh uniform bases by default, takes the gcd shortcut, exports a job,
invokes a backend and passes receipts through the Lean checker. It stops at the first checked
factor or the attempt limit and prints a JSON transcript, receipts, selected modes and result.
`--base` and `--precision` are explicit debugging/experiment modes; their output does not
empirically test the default-width uniform-base success rate. Even default runs provide finite
observations, not proof of that probability theorem.

The default backend simulates actual native gates with pruning threshold `1e-14`, checks squared
norm error at most `1e-6`, and marginalizes every data/workspace outcome. This runner norm check
is distinct from the independent checker's amplitude errors and accumulated-pruning budget.
Its sample uses OS randomness; floating-point realization and Born conformance remain external
assumptions.

An optional external adapter is invoked as follows:

```sh
python -B -m scripts.shor.run_shor 15 --attempts 8 --backend python hardware_adapter.py
```

All runner options must precede `--backend`; the remaining argv is passed literally. The adapter
receives QASM and JSON paths as its final two arguments and must print one JSON object
`{"sample": integer}` in the estimator range. Backend-reported factors are ignored. See the
[execution contract](contracts/Execution.md) for exact measurement layout, receipt laws and
external parser, randomness, hardware/noise and numerical assumptions.

## Revision-bound evidence

The [2026-11-23 implementation snapshot](../../../docs/history/ValidationStages.md#constructed-shor-algorithm-and-executable-circuits-2026-11-23)
records general-circuit results at `N=3/15/21`, including measured-run outcomes and their limits.
Observed samples, corpus counts and run results belong to that record rather than this procedure.
