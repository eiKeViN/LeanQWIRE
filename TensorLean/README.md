# TensorLean

Selected finite-domain tensors, verified symbolic expressions and boundary hypergraphs, developing
the Lean counterpart of TensorRocq within LeanQWIRE.

The current work covers T1 tensor foundations, T2 expression transformations and T3 boundary
hypergraphs with finite vertex gluing and tensor interpretation. Graph matching, diagram
rewriting tactics and concrete VyZX integration are subsequent packages in the
[implementation plan](../docs/history/2026-12-03-TensorLean-Plan.md).

The public entry is `import TensorLean`. Read [Contracts](docs/Contracts.md) for semantic
conventions, [Source map](docs/SourceMap.md) for source responsibilities and adaptations,
[Architecture](docs/Architecture.md) for representations, and [Validation](docs/Validation.md)
for checks. Regressions live in [Tests/TensorLean](../Tests/TensorLean/).
