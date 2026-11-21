# LeanQWIRE

An experimental Lean 4 project developing counterparts to the semantics, verification methods, and tools in the [inQWIRE ecosystem](https://github.com/inQWIRE).

The initial focus is quantum circuits. The longer-term purpose is to build experience and reusable foundations for larger, integrated formalizations across quantum computing.

## Working principles

- Work in one repository, with module boundaries guided by concrete verification tasks and actual dependencies.
- Reuse Mathlib, Physlib (including QuantumInfo), and CSLib, recording the dependencies used.
- Establish explicit semantic contracts and connect alternative representations through proved correspondence theorems.
- Develop mathematical interfaces and proof automation alongside applications that exercise them.
- Record upstream sources and revisions, intended coverage, and the precise statements established in Lean.

## Reference directions

The inQWIRE projects provide a source of problems, specifications, and implementation experience:

| Direction | Reference projects |
| --- | --- |
| Mathematical and quantum foundations | [QuantumLib](https://github.com/inQWIRE/QuantumLib) |
| Circuit languages and semantics | [QWIRE / ReQWIRE](https://github.com/inQWIRE/QWIRE), [SQIR](https://github.com/inQWIRE/SQIR) |
| Compilation and optimization | [VOQC](https://github.com/inQWIRE/SQIR/tree/main/VOQC), [VQO](https://github.com/inQWIRE/VQO) |
| Stabilizer-based reasoning | [Heisenberg-Logic](https://github.com/inQWIRE/Heisenberg-Logic) |
| Diagrammatic reasoning and automation | [VyZX](https://github.com/inQWIRE/VyZX), [ViCAR](https://github.com/inQWIRE/ViCAR), [TensorRocq](https://github.com/inQWIRE/TensorRocq) |

These directions are a reference inventory. Priorities and internal architecture will develop through experiments.

## Status

The first QWIRE/ReQWIRE implementation increment is checked:

- Finite wire shapes, typed primitive gates, sequential/tensor circuits, and dynamic lifting.
- Safe and asserted matrix-map semantics using Physlib's QuantumInfo.
- Ancilla validity, assertion-free validity, and compositional validity.
- Matching initialization/cleanup and arbitrary-unitary compute–uncompute cleanup.
- Typed circuit contexts implementing CSLib's `HasHContext`, with semantic substitution.
- Semantic regressions for incorrect assertions and weighted dynamic branching, plus transitive
  axiom checks for seven headline results.

Build with the pinned Lean 4.36.0 toolchain:

```sh
lake exe cache get
lake build
```

## Upstream staging

`ForMathlib/`, `ForPhyslib/`, and `ForCSLib/` hold missing foundational content at paths mirroring
the intended upstream library. Search candidate directories recursively before choosing a file;
reuse existing declarations whenever possible. See [AGENTS.md](AGENTS.md) and the
[placement record](docs/UpstreamPlacement.md).

The current additions are in `ForPhyslib/QuantumInfo/Channels/MatrixMap.lean`. The other staging
areas remain available without speculative Lean declarations.

See [sources and coverage](docs/Sources.md) for the correspondence to QWIRE/ReQWIRE and the remaining
implementation scope, and [validation](docs/Validation.md) for the checked results. This increment
provides a typed block core; full HOAS/pattern frontends and oracle compilation remain to be added.
