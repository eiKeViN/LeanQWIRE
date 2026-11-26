# Shor source map

The pinned reference is
[`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/examples/shor):
the twelve `examples/shor/*.v` files listed below and their external-extraction README.
This scope covers reusable mathematics, reversible arithmetic, generated order finding,
classical factoring/retries, resources and executable export/receipt interfaces.

Source responsibilities are maintained counterparts, rather than a file-by-file Coq proof-term
translation. The [contracts](Contracts.md) distinguish conditional mathematical interfaces,
closed constructed theorems, checked execution and finite independent evidence. Seed-by-seed
identity with source real-entropy sampling, external backend verification, unrestricted-input
preprocessing and physical-noise guarantees are outside this scope.

## Responsibility map

Lean paths below are relative to `SQIR/Shor/` unless a full staging path is given. `X/*` denotes
Lean implementation files in the directory and subdirectories, excluding documentation and
the sibling facade. Partial correspondences retain explicit filenames. A Lean implementation
has one maintenance home; reuse rows identify shared infrastructure explicitly.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `RCIR.v` | `RCIR/*` | [Reversible compiler](contracts/Arithmetic.md#reversible-compiler) | Typed finite wires and explicit fresh-control validity; native controlled-gate decompositions reuse SQIR infrastructure. |
| `ModMult.v` | `Arithmetic/*` | [Arithmetic](contracts/Arithmetic.md) | Prepared residue accumulation replaces mutable doubling/history; full scratch layout and cleanup remain explicit. |
| `QPEGeneral.v` | `QPEGeneral/*`; reuses `Probability.lean` and `SQIR/Examples/QPE/*` | [Mathematics](contracts/Mathematics.md#implemented-interfaces) | General-QPE point constant `1/4`; no claim of the sharper source `4/pi^2`. |
| `ContFrac.v` | `ContFrac/*` | [Recovery and refinements](contracts/Mathematics.md#accepted-representation-refinements) | Executable bounded convergents; normalized-denominator monotonicity proves first-accepted/minimum equivalence. |
| `NumTheory.v` | `ForMathlib/Data/ZMod/Order.lean`, `ForMathlib/Data/Nat/ModEqFactor.lean`; checked factor application in `Reduction/Postprocess.lean` | [Mathematical interfaces](contracts/Mathematics.md#implemented-interfaces) | Reuses existing `orderOf`; [Mathlib placement record](../../../ForMathlib/docs/UpstreamPlacement.md) owns foundation searches and homes. |
| `EulerTotient.v` | `ForMathlib/Data/Nat/TotientBounds.lean` | [Coprime density](contracts/Mathematics.md#implemented-interfaces) | Proved inverse-logarithmic estimate implies the source fourth-power estimate, including period one. |
| `Reduction.v` | `Reduction/*`; explicit reuse of `ForMathlib/Data/Nat/Factorization/{CoprimeSplit,HalfLCM}.lean`, `ForMathlib/GroupTheory/SpecificGroups/Cyclic/OrderValuation.lean` and `ForMathlib/RingTheory/ZMod/OrderValuation.lean` | [Mathematics](contracts/Mathematics.md) | Constructs favorable bases and counts source interval `[1,N)`, including nonsquarefree moduli. |
| `Shor.v` | `OrderFinding/*`; reuses `Registers.lean`, `Widths.lean`, `Probability.lean` and `Arithmetic/*` | [Conditional mathematics](contracts/Mathematics.md#conditional-mathematical-consumer), [constructed exact-order recovery](Contracts.md#constructed-exact-order-recovery) | Weak orbit-basis replacement suffices; order recovery remains separate from favorable-order factor extraction. |
| `ExtrShor.v` / executable extraction | `ExtrShor/*`; reuses `QWIRE/QASM/{Syntax,Expression,Export,Validation}.lean` | [Execution](contracts/Execution.md) | Exact rational-times-pi native code generation and checked typed assembly; no real-number reflection. |
| `Main.v` | `Main/*` | [Constructed factoring body](Contracts.md#constructed-factoring-body), [receipt law](contracts/Execution.md#checked-receipts) | Fresh independent discrete samples; complete receipt/body distribution equality, without source seed identity. |
| `Resource.v` | `Resources.lean`; arithmetic `*Resources.lean` leaves | [Resources](contracts/Resources.md) | Counts actual native instructions, including controls and cleanup. |
| `ResourceShor.v` | `CompleteResources.lean` | [Complete resource bounds](contracts/Resources.md#native-gate-and-qubit-bounds) | Polynomial native-gate/linear-qubit bounds use the constructed layout and emitted lists. |

`Main/SourceBounds.lean` owns the original quantitative Main constant and single-round/retry
corollaries. These follow from the stronger constructed bound, without importing the sharp
source point-QPE constant. Register conversion lives in `Registers.lean`; arithmetic data-only
endian transport lives in `Arithmetic/Endian.lean` and emits no physical endian SWAP network.
General finite distribution/Born/orthogonality support uses the corresponding Mathlib/Physlib
namespaces and mirrored staging directories. The [Physlib placement record](../../../ForPhyslib/docs/UpstreamPlacement.md)
records its reuse searches and selected paths.

Use the [architecture](Architecture.md) for public facades, shared implementations and actual
module dependencies. Responsibility ownership is not a strict dependency layering.
