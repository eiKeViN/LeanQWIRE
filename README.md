# LeanQWIRE

## Overview

Lean 4 counterparts to the [inQWIRE ecosystem](https://github.com/inQWIRE) for constructing and
verifying quantum circuits, proving algorithm and error-correction examples, and verifying
optimization and routing transformations.

Mathematical, quantum and general computer-science foundations reuse Mathlib, Physlib and CSlib,
with staging areas in [ForMathlib](ForMathlib/), [ForPhyslib](ForPhyslib/) and [ForCSlib](ForCSlib/).

| Ecosystem project | Scope | Implementation status |
| --- | --- | --- |
| [QWIRE / ReQWIRE](https://github.com/inQWIRE/QWIRE) | Typed circuits, density semantics, ancillas and reversible synthesis | [Completed](QWIRE/) · source [`6cb3e5a`](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31) |
| [SQIR](https://github.com/inQWIRE/SQIR) | Fixed-register programs, [algorithm/QEC cases](SQIR/Examples/README.md) and [constructed Shor](SQIR/Shor/README.md) | [Completed](SQIR/) · source [`134fb942`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/SQIR) |
| [VOQC](https://github.com/inQWIRE/SQIR) | Optimization, compilation, layouts and routing | [Completed](VOQC/) · source [`134fb942`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/VOQC) |
| [QuantumLib](https://github.com/inQWIRE/QuantumLib) | Mathematical and quantum foundations | Covered via Mathlib/Physlib |
| [VQO](https://github.com/inQWIRE/VQO) | Oracle compilation, arithmetic and the PQASM extension | [Completed](VQO/) · source [`e57d3fc`](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2) |
| [Heisenberg-Logic](https://github.com/inQWIRE/Heisenberg-Logic) | Pauli/Hoare reasoning, stabilizer spaces, certified measured-program verification and applications | [Completed](HeisenbergLogic/) · source [`1eee6d7`](https://github.com/inQWIRE/Heisenberg-Logic/tree/1eee6d7faa7b1d3363974850533998b19592b7e3) |
| [VyZX](https://github.com/inQWIRE/VyZX) | Typed ZX diagrams, scalar-sensitive rules, SQIR import, matrix universality and 2×2 Euler decomposition | [Completed](VyZX/) · source [`10f8c16`](https://github.com/inQWIRE/VyZX/tree/10f8c16741952dbaa2bb7a73e13767945e696b8f) |
| [ViCAR](https://github.com/inQWIRE/ViCAR) | Categorical interfaces, diagrammatic reasoning, automation and live visualization | [Completed](ViCAR/) · source [`6f051b9`](https://github.com/inQWIRE/ViCAR/tree/6f051b9b5436712533e2db1792018f407f7aa1eb) |
| [TensorRocq](https://github.com/inQWIRE/TensorRocq) | Selected-domain tensor semantics, checked diagram reasoning, source examples and exact VyZX integration | [Completed: TensorLean](TensorLean/) · source [`b572f6f`](https://github.com/inQWIRE/TensorRocq/tree/b572f6f8d1d3551def05527692177806fb48317b) |

Project status tracks the initial implementation stage: `Completed` marks finished initial
implementation work; `In-progress` marks work underway. Reusable foundations can develop beyond
the source ports under [Foundation placement](docs/FoundationPlacement.md).

Language and ancilla references:
[QWIRE Practice](https://arxiv.org/abs/1803.00699) and [ReQWIRE](https://arxiv.org/abs/1901.10118).

## Code quality phase

The next phase is being prepared on [`quality/main`](https://github.com/eiKeViN/LeanQWIRE/tree/quality/main),
the integration branch for code quality improvements. Its initial baseline is
[`43c6283`](https://github.com/eiKeViN/LeanQWIRE/commit/43c628318429d55f6f668b484dfaff9b529e81a6).
Guides and agent harness designs are still being developed; optimization experiments will
begin as they become ready.

The primary goal is to make downstream development easier through coherent API families,
reusable proof structure and fuller use of automation. Areas of work include tactic selection,
typeclass design and instance registration, implicit and explicit parameters, and attributes
and other Lean facilities. Elaboration and compilation efficiency will be measured alongside
downstream usability. Code and documentation conventions will also be evaluated for their
effect on collaboration and the consistent understanding of semantic contracts.

Accepted improvements will accumulate on `quality/main`. Experiments with different harness
architectures or optimization strategies can branch from a specified commit into
`quality-exp/<experiment>`. Each experiment should record its code starting point and the
guide and harness versions used, so comparisons have an explicit basis. Existing
[development guidance](AGENTS.md) and [validation requirements](docs/Validation.md) apply.

## Getting started

- For guidance on extending the library and reusing foundations, read [Development](AGENTS.md).
- For build checks, semantic regressions and the axiom audit, read [Validation](docs/Validation.md).
- For documentation roles, naming and review, read [Documentation](docs/Documentation.md).
- For previous source reviews and validation records, read [History](docs/history/README.md).

Public import entry points:

```lean
import QWIRE
import SQIR
import VOQC
import VQO
import HeisenbergLogic
import VyZX
import ViCAR
import TensorLean
```

Start with [teleportation](SQIR/Examples/Teleport.lean) or
[gate cancellation](VOQC/GateCancellation/Basic.lean).
