# ViCAR

Categorical interfaces for raw diagram syntax, semantic equivalence and proof-producing
rewriting. Raw operations and their laws are separate; lawful hom-setoid quotients
reuse Mathlib categories and monoidal structures.

The public entry point is `import ViCAR`. C1 foundations are implemented; concrete
models and the later automation/display packages are tracked in the
[Source map](docs/SourceMap.md).

Read [Contracts](docs/Contracts.md) for semantics, [Architecture](docs/Architecture.md)
for interfaces and dependencies, and [Validation](docs/Validation.md) for checks.
Regressions live in [Tests/ViCAR](../Tests/ViCAR/).
