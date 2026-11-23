# Executable tools and independent checks

Run from the repository root after building the relevant Lean modules. Lean entry points use
`lake env lean [--run] scripts/<component>/<file>.lean`; Python entry points use
`python -B -m scripts.<component>.<module>` so shared imports resolve consistently.

| Tools (relative to `scripts/`) | Usage and contracts |
| --- | --- |
| `qwire/ExportFixtures.lean`, `qwire/check_qasm.py` | [QWIRE export](../QWIRE/docs/Validation.md); requires Qiskit/NumPy |
| `voqc/ExportCancellationFixtures.lean`, `voqc/check_cancellation.py` | [SQIR/VOQC cancellation](../VOQC/docs/Validation.md) |
| `sqir/ExportDecompositionFixtures.lean`, `sqir/check_decompositions.py` | [Native decompositions](../SQIR/docs/Validation.md) |
| `voqc/ExportVOQCFixtures.lean`, `voqc/check_voqc.py` | [Full optimizers, LCR and mapping](../VOQC/docs/Validation.md) |
| `sqir/ExportExampleFixtures.lean`, `sqir/check_examples.py` | [GHZ/Deutsch/BV/three-qubit codes](../SQIR/docs/Validation.md) |
| `sqir/ExportRemainingFixtures.lean`, `sqir/check_remaining_examples.py` | [Other algorithm/QEC examples](../SQIR/docs/Validation.md) |
| `shor/ExportShorMathFixtures.lean`, `shor/check_shor_math.py` | [Exact Shor classical/bridge fixtures](../SQIR/Shor/docs/Validation.md) |
| `shor/ExportShorCircuit.lean`, `shor/check_shor_circuits.py` | [Actual native export and QASM checks](../SQIR/Shor/docs/Validation.md) |
| `shor/RunShorMeasurements.lean`, `shor/run_shor.py`, `shor/shor_sparse_backend.py` | [Checked receipts and backend runner](../SQIR/Shor/docs/Implementation.md) |

`native_simulation.py` provides dense U3/CNOT interpretation shared by SQIR and VOQC.
`voqc/simulation.py` provides the local rational-gate interpreter. Shor's sparse simulator
and QASM validation live in `shor/native.py` and `shor/qasm.py`, shared by its checker and backend.
Expected decomposition actions and Shor reference amplitudes remain in their checkers.

Other Python tools use the standard library. Numerical checking supplements exact proofs;
backend/randomness/parser assumptions and experiment-mode guarantees remain explicit.
