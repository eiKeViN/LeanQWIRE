# VOQC tests

Module names below are relative to `Tests/VOQC/`.

Semantic and executable regressions for the [complete VOQC capability scope](../../../VOQC/docs/Coverage.md).
All modules are imported by `Tests/VOQC.lean` and the default whole-project axiom audit.
The 24 test modules have one source-group home each; interoperability tests remain in one
place rather than being duplicated across gate bases. Public-interface smoke tests may import
the `VOQC` aggregate or a group facade deliberately.

| Test modules | Responsibility |
| --- | --- |
| `GateCancellation/Cancellation`, `GateCancellation/FullCancellation` | Actual cancellation output, all nine literal/gapped propagation families, phase addition/normalization, blockers and checked malformed inputs. |
| `NotPropagation/Basic` | Every control/target pending-X case, H flushing, inverse phase/scalar, cascading frames and actual gate-count growth. |
| `HadamardReduction/Basic` | Four source rules plus dnpm, first/last-touch guards, control-touching gaps, source five-case outputs and the changed-connectivity negative example. |
| `RotationMerging/Basic` | Actual forward/backward output, nonlocal matching parities, selective H cones, affine X offsets, complemented-parity blocker and raw rejection. |
| `BooleanCompilation/Basic` | Eager scratch layout, AND bound, actual native X/CX/CCX output, arbitrary targets, clean-scratch restoration and spectator amplitudes. |
| `FullGateSet/Conversions`, `ChangeRotationBasis` | All 21 names, raw arity/bounds/alias rejection, total IBM bridges, Y/global phases, all-real Euler/YZY singular cases and impossible exact real-to-rational conversion. |
| `Optimize1qGates/Basic`, `Optimize1qGates/Simplify` | General actual U3 merging through fresh gaps, touched-CNOT barriers, every trig simplification branch, nonprincipal angles, explicit -I versus identity and retained CNOT trace. |
| `UnitaryListRepresentation/Basic` | Noncontiguous oriented prefix/suffix matching, blacklist protection, equal/replacement APIs and actual LCR output with correctness for all iteration counts ≥ 2 and a failure case. |
| `NonUnitaryListRepresentation`, `RemoveZRotationBeforeMeasure/Basic` | Nested true-first lists, real block optimizer lifting, canonicalization, first-measurement interference guards, actual phase removal through independent branches and retained unmeasured phases. |
| `PropagateClassical/Basic` | All five source examples, known/disagreeing branch outputs, reset continuation, H/target-CNOT knowledge loss and non-Hermitian imaginary spectator coherence. |
| `Layouts/Basic`, `ConnectivityGraph/Basic`, `GreedyLayout/Basic` | Raw layout checks/round trips, non-involutive permutations, path errors, shortest search, all four shapes and actual preference-sensitive greedy assignments. |
| `SwapRoute/Routing` | Actual SWAP words/layout frames, reverse directed CNOT, independent validation, disconnected/path failures and emitted native semantics. |
| `SwapRoute/DecompositionTotality`, `SwapRoute/Totality` | 1/5-CNOT and 3/7-SWAP directed choices, support-scanned cleanup, absent-edge rejection, connected-graph success for generic and Full inputs and all four topologies. |
| `Main/Basic`, `Main/Statistics`, `Main/Embedding` | Actual Nam/light/IBM/LCR workflows, all counters/arity partitions/Clifford tests, checked raw casts, irrational-domain boundary, named-SWAP mapping and actual connected routing from smaller logical to larger physical registers. |
| `Main/PipelineTotality` | Exact rational-domain acceptance for strict workflows and connected-graph success of the total all-real optimization/mapping fallback. |

Finite instruction-list expectations use kernel reduction (`decide +kernel`), not `native_decide`.
General correctness theorems quantify over arbitrary register width, real parameters and complex
input matrices as stated. Use the [VOQC validation guide](../../../VOQC/docs/Validation.md) for
component builds and independent actual-output checks, and
[whole-project validation](../../../docs/Testing.md) for final acceptance, the project audit and
historical result links.
