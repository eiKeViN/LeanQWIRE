# Executable tools and independent checks

Tools for exporting actual implementation outputs, independently checking them and running
checked Shor workflows. Use the component guides below for commands, input/output conventions
and interpretation of results; use [Whole-project validation](../docs/Validation.md) for build
prerequisites, Python invocation and CI coverage.

`project_sources.py` reads registered Lake roots and discovers project source modules.
`sync_project_audit.py` derives audit selection and entry imports from those roots and the
available facades. `check_audit_coverage.py` and `ReportAuditCoverage.lean` check that project
source modules are actually loaded and selected by the axiom audit. For commands and scope, read
[Whole-project validation](../docs/Validation.md). `check_component.py` supplies the manual
component build, regression and fresh scoped-audit entry; it shares the full checker rather
than importing the full project audit.
`project_cache.py` computes the manual workflow's compatible project artifact keys; its
[cache policy](../docs/Validation.md#project-build-cache) preserves all validation steps.

| Tools (relative to `scripts/`) | Usage and contracts |
| --- | --- |
| `vicar/ExportDisplayFixtures.lean`, `vicar/check_editor.py` | [Typed diagram outputs and real Infoview acceptance](../ViCAR/docs/Validation.md#diagram-extraction-and-frontend); editor automation requires Playwright, Pillow, Chromium and code-server with the official Lean extension |
| `tensorlean/BenchmarkGluing.lean` | [Finite vertex-gluing performance](../TensorLean/docs/Validation.md#finite-gluing-performance); compares recursive and cached native quotient enumeration |
| `tensorlean/BenchmarkComparison.lean` | [Checked comparison and matching workloads](../TensorLean/docs/Validation.md#checked-comparison-and-matching-workloads); separates supplied-map checks, search effort, conservative failures and distinct occurrences |
| `tensorlean/BenchmarkReconstruction.lean` | [Checked reconstruction workloads](../TensorLean/docs/Validation.md#checked-reconstruction-workloads); separates graph construction, raw candidates and certified round trips |
| `tensorlean/BenchmarkRewriting.lean` | [Context matching and checked rewriting workloads](../TensorLean/docs/Validation.md#context-matching-and-checked-rewriting-workloads); separates matching, complete occurrence checking, replacement construction and typed reconstruction |
| `tensorlean/BenchmarkAutomation.lean` | [Automation phase measurements](../TensorLean/docs/Validation.md#automation-phase-measurements); separately observes native search, supplied-certificate kernel checking, tactic elaboration and outer theorem admission |
| `vyzx/Export.lean`, `vyzx/check_semantics.py` | [Actual ZX diagram matrices](../VyZX/docs/Validation.md#independent-actual-output-matrix-checks) |
| `qwire/ExportFixtures.lean`, `qwire/check_qasm.py` | [QWIRE export](../QWIRE/docs/Validation.md); requires Qiskit/NumPy |
| `sqir/ExportDecompositionFixtures.lean`, `sqir/check_decompositions.py` | [Native decompositions](../SQIR/docs/Validation.md) |
| `sqir/ExportExampleFixtures.lean`, `sqir/check_examples.py` | [GHZ/Deutsch/BV/three-qubit codes](../SQIR/docs/Validation.md) |
| `sqir/ExportRemainingFixtures.lean`, `sqir/check_remaining_examples.py` | [Other algorithm/QEC examples](../SQIR/docs/Validation.md) |
| `heisenberg/ExportFixtures.lean`, `heisenberg/check_fixtures.py` | [Computed symbolic assertions and independent operator checks](../HeisenbergLogic/docs/Validation.md#independent-symbolic-output-checks) |
| `heisenberg/ExportNormalizationFixtures.lean`, `heisenberg/check_normalization.py` | [Actual generator normalization and exact constraint-space checks](../HeisenbergLogic/docs/Validation.md#independent-generator-normalization-checks) |
| `heisenberg/ExportMeasurementFixtures.lean`, `heisenberg/check_measurement.py` | [Actual measured paths, stores and generator updates](../HeisenbergLogic/docs/Validation.md#independent-measurement-checks) |
| `heisenberg/RunBenchmarks.lean` | [Exact source-scale GHZ/T/graph workloads](../HeisenbergLogic/docs/Validation.md#source-scale-workloads) |
| `heisenberg/benchmark_clifford.py` | [Isolated kernel-proof resource measurements](../HeisenbergLogic/docs/Validation.md#isolated-clifford-proof-resource-measurements); Linux, identical imports, separate single-worker processes |
| `voqc/ExportCancellationFixtures.lean`, `voqc/check_cancellation.py` | [SQIR/VOQC cancellation](../VOQC/docs/Validation.md) |
| `voqc/ExportVOQCFixtures.lean`, `voqc/check_voqc.py` | [Full optimizers, LCR and mapping](../VOQC/docs/Validation.md) |
| `vqo/ExportFixtures.lean`, `vqo/check_fixtures.py` | [OQASM and classical oracle arithmetic](../VQO/docs/Validation.md#oqasm-and-classical-arithmetic) |
| `vqo/ExportRZFixtures.lean`, `vqo/check_rz_fixtures.py` | [Literal Fourier arithmetic and source rejection checks](../VQO/docs/Validation.md#fourier-arithmetic) |
| `vqo/ExportOQIMPFixtures.lean`, `vqo/check_oqimp_fixtures.py` | [Imperative compiler, oracle and complete-word checks](../VQO/docs/Validation.md#imperative-compilation-and-oracles) |
| `vqo/ExportPQASMFixtures.lean`, `vqo/check_pqasm_fixtures.py` | [PQASM transforms, native inverses and source/domain checks](../VQO/docs/Validation.md#pqasm-extension) |
| `shor/ExportShorMathFixtures.lean`, `shor/check_shor_math.py` | [Exact Shor classical/bridge fixtures](../SQIR/Shor/docs/Validation.md) |
| `shor/ExportShorCircuit.lean`, `shor/check_shor_circuits.py` | [Actual native export and QASM checks](../SQIR/Shor/docs/Validation.md) |
| `shor/RunShorMeasurements.lean`, `shor/run_shor.py`, `shor/shor_sparse_backend.py` | [Checked receipts and backend runner](../SQIR/Shor/docs/contracts/Execution.md) |

`native_simulation.py` provides dense U3/CNOT interpretation shared by SQIR and VOQC.
`voqc/simulation.py` provides the local rational-gate interpreter. Shor's sparse simulator
and QASM validation live in `shor/native.py` and `shor/qasm.py`, shared by its checker and backend.
Keep shared simulation support outside command entry points.

Other Python tools use the standard library apart from the optional editor driver above.
Independent execution checks supplement Lean proofs;
backend/randomness/parser assumptions and experiment-mode guarantees remain explicit.
Preserve the numerical budgets and external-execution boundaries stated in the component guides.


