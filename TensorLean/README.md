# TensorLean

Selected finite-domain tensors, verified symbolic expressions, boundary hypergraphs, abstract
tensor theories and checked diagram automation: the Lean counterpart of TensorRocq within
LeanQWIRE.

The semantic APIs include typed APROPs, checked graph-context replacement, generated scalar
theories and reflective adapters for independent diagram clients. Source example modules cover
Frobenius, Hopf, Boolean, Clifford+T, abstract ZX and concrete VyZX reasoning. The abstract ZX
presentation has a preserved source defect: over two distinct supported values its scalar
theory collapses, so its abstract teleportation equation is not evidence of quantum correctness.
Read the [example contract](docs/contracts/Examples.md) before using that presentation.

The core public entry is `import TensorLean`; automation is separately available through
`import TensorLean.Tactic`. The theory and generic adapter can also be imported independently
as `TensorLean.Theory` and `TensorLean.Adapter`. The concrete bridge uses
`import TensorLean.Adapter.VyZX`; native diagram automation uses `import TensorLean.Tactic.VyZX`.
Read [Contracts](docs/Contracts.md) for semantic
conventions, [Source map](docs/SourceMap.md) for source responsibilities and adaptations,
[Architecture](docs/Architecture.md) for representations, and [Validation](docs/Validation.md)
for checks. Regressions live in [Tests/TensorLean](../Tests/TensorLean/).
The [T9/T10 record](../docs/history/2026-12-04-TensorLean-T9-T10.md) separates focused evidence
from the final acceptance gate.
