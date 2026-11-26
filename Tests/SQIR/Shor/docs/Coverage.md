# Shor regression coverage

This index maps regression modules to the behavior they exercise. Paths are relative to
`Tests/SQIR/Shor/`; each integration test keeps one maintenance owner even when it exercises
several contracts. Declaration namespaces need not match paths. Use
[Shor validation](../../../../SQIR/Shor/docs/Validation.md) for focused Lean targets,
independent fixture execution and numerical budgets, and
[whole-project validation](../../../../docs/Validation.md) for final acceptance.

## Mathematical interfaces

The [mathematical contracts](../../../../SQIR/Shor/docs/contracts/Mathematics.md) own
representations, recovery and conditional circuit premises.

| Module | Responsibility |
| --- | --- |
| `Registers.lean` | BE/LE conversion, `QFT.value` agreement, width truncation modulo `2^n`, empty registers, leading zeros and valid residue embeddings. |
| `NumTheory.lean` | Source-shaped modular order, orbit-collision and proper-factor reduction interfaces on actual modular arithmetic. |
| `EulerTotient.lean` | Quantitative coprime-density bounds, including period one and several distinct prime factors. |
| `QPEGeneral/Grid.lean` | Exact non-dyadic nearest samples, upward ties, injective sample maps and strict Legendre accuracy. |
| `QPEGeneral/Approximation.lean` | Actual one-qubit non-binary eigenphase, both sides of a grid label and the width-zero approximation bound. |
| `ContFrac/Basic.lean` | Logarithmic candidate budgets, universal first-accepted/minimum equivalence, normalized-denominator monotonicity, noncoprime phase loss and zero precision. |
| `Reduction/Postprocess.lean` | Source/optimized gcd extraction, improper-output rejection, large bounded modular exponents, wrong-order soundness and positive order multiples that fail extraction. |
| `ContFrac/Integration.lean` | A composed `N=21,a=2` theorem sends the nearest eight-bit sample of non-dyadic phase `1/6` through actual convergents and modular validation to factor seven. The same consumer accepts the BE measured register; guards also exercise lost periods and failed factor extraction. |
| `Probability.lean` | Actual emitted QPE output, physical Born/PMF sampling, uniform classical choice, Option postprocessing and independent retry bounds. |

## Orbit and constructed order finding

These tests distinguish the [conditional mathematical body](../../../../SQIR/Shor/docs/contracts/Mathematics.md#conditional-mathematical-consumer)
from [constructed consumers](../../../../SQIR/Shor/docs/Contracts.md).

| Module | Responsibility |
| --- | --- |
| `OrderFinding/Orbit.lean` | An actual nine-CNOT `N=15,a=2` multiplier on all fifteen valid inputs, derived coherent Fourier eigenstates and normalization; a two-wire trailing-workspace extension retains spectators and native count. |
| `OrderFinding/Abstract.lean` | The actual native-QPE/Born/postprocessor consumer has success at least `1/16` at `N=15,a=2`, including the clean-workspace extension, with no eigenvector or probability premise. |
| `OrderFinding/OrbitPowers.lean` | A native replacement with different off-orbit action preserves the complete emitted QPE output and measured-integer distribution. |
| `OrderFinding/ConstructedCircuit.lean` | Actual all-zero preparation, width-zero behavior, generic arithmetic circuit generation and synthesized success at `N=15` and `N=21`; no supplied implementation/spectrum/probability premise. |
| `OrderFinding/OrderRecovery.lean` | Exact-order recovery independent of factorability, including odd order three for two modulo seven and period one. |
| `Reduction/GoodBases.lean` | Constructed favorable CRT bases and finite uniform-base sampling events. |
| `Reduction/Counting.lean` | Exact source half-count, repeated prime factors (`N=45`) and an explicit `N=65` counterexample to arbitrary-involution pairing. |
| `Main/ClassicalBody.lean` | Computed natural floor-log widths, typed `[1,N)` bases including one, gcd prechecks, source/optimized default-zero fallback on odd inputs and the even-modulus mismatch counterexample. |

## Reversible arithmetic

The [arithmetic contract](../../../../SQIR/Shor/docs/contracts/Arithmetic.md) owns every
scratch coordinate, restoration frame, valid-input premise and endian bridge.

| Module | Responsibility |
| --- | --- |
| `RCIR/Native.lean` | Actual reversible/native compilation and exact Boolean/native behavior; compute-copy-uncompute, dirty-scratch frames, mapped spectators, invalid aliases and empty/repeated-swap cases. |
| `RCIR/Optimized.lean` | Native CNOT/Toffoli peepholes and coherent outer controls. |
| `Arithmetic/Ripple.lean` | Physical ripple addition, incoming carry, dirty spectators, full output amplitudes, compute/uncompute overflow, dirty-flag XOR and width-zero boundaries. |
| `Arithmetic/ModularAdd.lean` | Actual modular addition, both reduction branches and full workspace/read-only restoration. |
| `Arithmetic/ModularSum.lean` | Emitted U3/CNOT modular accumulation, complete workspace cleanup, unreduced constants, zero input and unit modulus. |
| `Arithmetic/Endian.lean` | Data-only endian relabelling, fixed scratch coordinates and unchanged native gate count. |
| `Arithmetic/ModularMultiply.lean` | Actual clean multipliers, inverse-constant cleanup, unreduced unit constants, constant-one behavior and the nonunit collision obstruction modulo six. |

## Resources and execution

See [resource contracts](../../../../SQIR/Shor/docs/contracts/Resources.md) and
[execution contracts](../../../../SQIR/Shor/docs/contracts/Execution.md).

| Module | Responsibility |
| --- | --- |
| `Resources.lean` | Actual native instruction counts, including nontrivial coherent-control expansion. |
| `ExtrShor/SymbolicQPE.lean` | Computable exact-angle realization, Fourier-list lengths and edge-case resources. |
| `ExtrShor/Assembly.lean` | Typed angle/operand roundtrips, alias/out-of-range/foreign-register rejection and measurement mapping. |
| `Main/Execution.lean` | Rejected invalid bases/out-of-range measurements, first checked factor and receipt soundness independent of sampler correctness. |
| `Main/Algorithm.lean` | Final constructed success/retry/output contracts with no implementation premise, repeated-prime-factor inputs and actual emitted gate/qubit bounds. |
| `Main/SourceBounds.lean` | The smallest logarithmic boundary `sourceKappa <= 1/8`, source-rate lower bound at `N=15`, and axiom reports for the source constant and legacy success/retry bounds. |

## Independent exported evidence

The [validation procedures](../../../../SQIR/Shor/docs/Validation.md) separately run exact
classical/bridge fixtures, full native-amplitude and QASM checks, and backend receipt
experiments. These finite checks complement Lean theorem regressions. Current counts come
from the exporter/checker; revision-bound outcomes belong to the linked historical record.
