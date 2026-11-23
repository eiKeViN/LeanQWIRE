# Executable tools and independent checks

Run from the repository root after building the relevant Lean modules.

| Tools | Usage and contracts |
| --- | --- |
| `ExportFixtures.lean`, `check_qasm.py` | [QWIRE export](../QWIRE/docs/Validation.md); optional Qiskit/NumPy dependencies |
| `ExportSQIRFixtures.lean`, `check_sqir.py` | [SQIR/VOQC cancellation](../VOQC/docs/Validation.md) |
| `ExportDecompositionFixtures.lean`, `check_decompositions.py` | [Native decompositions](../SQIR/docs/Validation.md) |
| `ExportVOQCFixtures.lean`, `check_voqc.py` | [Full optimizers, LCR and mapping](../VOQC/docs/Validation.md) |
| `ExportExampleFixtures.lean`, `check_examples.py` | [GHZ/Deutsch/BV/three-qubit codes](../SQIR/docs/Validation.md) |
| `ExportRemainingFixtures.lean`, `check_remaining_examples.py` | [Other algorithm/QEC examples](../SQIR/docs/Validation.md) |
| `ExportShorMathFixtures.lean`, `check_shor_math.py` | [Exact Shor classical/bridge fixtures](../SQIR/Shor/docs/Validation.md) |
| `ExportShorCircuit.lean`, `check_shor_circuits.py` | [Actual native export and QASM checks](../SQIR/Shor/docs/Validation.md) |
| `RunShorMeasurements.lean`, `run_shor.py`, `shor_sparse_backend.py` | [Checked receipts and backend runner](../SQIR/Shor/docs/Implementation.md) |

Other Python tools use the standard library. Numerical checking supplements exact proofs;
backend/randomness/parser assumptions and experiment-mode guarantees remain explicit.
