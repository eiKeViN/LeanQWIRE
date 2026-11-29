# VyZX

Typed ZX diagrams with exact complex-matrix semantics, scalar-sensitive equivalence,
structural equations, verified wire permutations, compact process/state duality and
complex scalars represented by ordinary ZX graphs, general spider/mixed-color rules,
and verified import of actual SQIR circuits with source application examples.

Implementation is in progress. Current V1–V5 scope and remaining work are recorded in
[Source map](docs/SourceMap.md). For conventions and guarantees read
[Contracts](docs/Contracts.md); for checks read [Validation](docs/Validation.md).
[Architecture](docs/Architecture.md) describes the module interfaces and reuse.

The public entry point is `import VyZX`. Regressions are under
[Tests/VyZX](../Tests/VyZX/).
