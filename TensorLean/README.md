# TensorLean

Selected finite-domain tensors, verified symbolic expressions, boundary hypergraphs, abstract
tensor theories and checked diagram automation: the Lean counterpart of TensorRocq within
LeanQWIRE.

The semantic APIs include typed APROPs, checked graph-context replacement, generated scalar
theories and reflective adapters for independent diagram clients. Concrete VyZX integration
and the full source example families remain the next scope in the
[implementation plan](../docs/history/2026-12-03-TensorLean-Plan.md).

The core public entry is `import TensorLean`; automation is separately available through
`import TensorLean.Tactic`. The theory and generic adapter can also be imported independently
as `TensorLean.Theory` and `TensorLean.Adapter`. Read [Contracts](docs/Contracts.md) for semantic
conventions, [Source map](docs/SourceMap.md) for source responsibilities and adaptations,
[Architecture](docs/Architecture.md) for representations, and [Validation](docs/Validation.md)
for checks. Regressions live in [Tests/TensorLean](../Tests/TensorLean/).
