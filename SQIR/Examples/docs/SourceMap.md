# Algorithm and QEC source map

The pinned reference is
[`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f/examples`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/examples).
Source paths below are relative to that `examples/` directory; Lean paths are relative to
`SQIR/Examples/`. The reference has 27 Coq files outside extraction-helper directories, including
the twelve Shor files covered by [Shor's source map](../../Shor/docs/SourceMap.md).
The [SQIR core](../../docs/SourceMap.md) and [VOQC](../../../VOQC/README.md) have separate scopes.
External OCaml packaging and extraction helper directories are outside these circuit contracts.

## Source responsibilities

`X/*` means Lean implementation files in that directory and its subdirectories, excluding
documentation and the sibling `X.lean` facade. A reused implementation retains one maintenance home.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `ghz/GHZ.v`: GHZ preparation | `GHZ.lean` | [GHZ](Contracts.md#ghz-deutsch-bv-and-three-qubit-recovery) | Prefix preparation includes zero-width and spectator-register cases. |
| `ghz/ExtrGHZ.v`: alternate extraction gate-set GHZ and realization bridge | Reuses `GHZ.lean` and core `SQIR/UnitarySem/Native.lean` | [GHZ](Contracts.md#ghz-deutsch-bv-and-three-qubit-recovery) | `native_correct`/`native_length` expose actual U3/CNOT realization; no separate OCaml extraction build is claimed. |
| `examples/Deutsch.v` | `Deutsch.lean` | [Deutsch](Contracts.md#ghz-deutsch-bv-and-three-qubit-recovery) | Boolean-oracle contract plus four concrete gate words; global sign retained. |
| `examples/BernsteinVazirani.v` | `BernsteinVazirani.lean` | [Bernstein–Vazirani](Contracts.md#ghz-deutsch-bv-and-three-qubit-recovery) | Explicit hidden-string promise and concrete phase-oracle realization. |
| `error-correction/Common.v`, `error-correction/ThreeQubitCode.v` | `ThreeQubitCode/*` | [Three-qubit recovery](Contracts.md#ghz-deutsch-bv-and-three-qubit-recovery) | Existing core gates/semantics and actual decomposed Toffoli instructions are reused. |
| `examples/Utilities.v`, `examples/DeutschJozsa.v` | `DeutschJozsa/*` | [Deutsch–Jozsa](Contracts.md#other-algorithm-and-qec-contracts) | Truth-table/count/block certificates and leading/trailing target placements have explicit semantic bridges. |
| `examples/Superdense.v` | `Superdense.lean` | [Superdense coding](Contracts.md#other-algorithm-and-qec-contracts) | Actual Bell/X/Z/decoding circuit. |
| `examples/Teleport.v` | `Teleport.lean` | [Teleportation](Contracts.md#other-algorithm-and-qec-contracts) | Coherent, measured/reset, density and nondeterministic views share actual programs. |
| `error-correction/NineQubitCode.v` | `NineQubitCode/*` | [Nine-qubit recovery](Contracts.md#other-algorithm-and-qec-contracts), [error boundary](Contracts.md#state-oracle-and-error-boundaries) | Actual encoder/decoder, local-error expansion and genuine ancilla partial trace. |
| `examples/QPE.v` | `QPE/*` | [QFT and QPE](Contracts.md#other-algorithm-and-qec-contracts) | Physical Fourier cascade and SWAP reversal; general-phase approximation belongs to Shor. |
| `examples/Grover.v` | `Grover/*` | [Grover](Contracts.md#other-algorithm-and-qec-contracts) | Source reflection sign, padded oracle, kickback target and clean workspace remain explicit. |
| `examples/Simon.v` | `Simon.lean` | [Simon](Contracts.md#other-algorithm-and-qec-contracts) | Sampling law without classical hidden-string postprocessing. |
| `examples/Wiesner.v` | `Wiesner/*` | [Wiesner](Contracts.md#other-algorithm-and-qec-contracts) | Matching/mismatching basis laws include measured programs, without general unforgeability. |
| `shor/`: twelve source files | `SQIR/Shor/`; owned by the [local source map](../../Shor/docs/SourceMap.md) | [Shor contracts](../../Shor/docs/Contracts.md) | Quantitative arithmetic, order recovery, resources and execution contracts have a separate owner. |

Source helper lemmas are reused or reorganized rather than copied by name. Mathematical
capability correspondence does not assert machine-checked cross-assistant equivalence.
See [architecture](../../docs/Architecture.md#source-families-and-group-facades) for family facades,
reusable QFT/reversal leaves and stable declaration namespaces. Tests mirror these families
under `Tests/SQIR/Examples/`, with one owner for each integration regression.
