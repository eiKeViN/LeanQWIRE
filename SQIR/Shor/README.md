# Shor algorithm

This directory contains the mathematics, reversible arithmetic, actual native circuit generator
and complete sampling/postprocessing consumer for the source's odd non-prime-power factoring domain.

| Layer | Modules |
| --- | --- |
| Mathematical representations | `Registers`, `Widths`, `SamplingGrid`, `ContinuedFraction`, `Postprocess`, `ClassicalRecovery`, `RegisterRecovery` |
| Spectral/probability mathematics | `OrbitStates`, `QPEApproximation`, `AbstractOrderFinding`, `OrbitPowers`, `Probability`, `QuantumSampling`, `PhaseRecoveryProbability`, `GoodBases*` |
| Actual reversible arithmetic | `Reversible*`, `Arithmetic/Word*`, `Ripple`, `Compare`, `ModularAdd`, `ModularSum`, `ModularInverse`, `MultiplyCleanup`, `SwapWords`, `Endian`, `ModularMultiply` |
| Complete circuit and algorithm | `ModularPowers`, `Initialization`, `ConstructedCircuit`, `OrderRecovery`, `ExecutablePlan`, `Algorithm`, `SourceBounds` |
| Actual resources and execution | arithmetic `*Resources`, `Resources`, `CompleteResources`, `SymbolicNative`, `SymbolicQPE`, `QASM`, `Execution` |

`Algorithm.success` proves single-round success at least `1/[8(log2 N+1)]` for odd,
non-prime-power `N>1`, without a caller-supplied modular implementation premise.
`retry_failure`, `output_sound` and `retry_output_sound` complete the probability and factor contracts.
The actual gate plan uses efficiently generated modular powers and starts on all zeroes.
`Constructed.orderRecovery_default_success` separately guarantees exact order recovery for
every coprime base, including odd orders and period one; `SourceBounds` supplies the original
source-shaped algorithm and retry rates as corollaries.

The [implementation ledger](../../docs/ShorCompletion.md) records source correspondence,
canonical APIs, quantum resource formulas, executable commands and external trust boundaries.
The [mathematics ledger](../../docs/ShorMathematics.md) explains the reusable mathematical forms.

Import `SQIR` and run `lake build`. Executable entry points are
`scripts/ExportShorCircuit.lean`, `scripts/RunShorMeasurements.lean` and `scripts/run_shor.py`.
