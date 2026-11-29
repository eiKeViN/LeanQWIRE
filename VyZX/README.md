# VyZX

Typed ZX diagrams with exact complex-matrix semantics, scalar-sensitive equivalence,
structural equations, verified wire permutations, compact process/state duality and
complex scalars and arbitrary linear maps between finite qubit registers represented
by ordinary ZX graphs, general spider/mixed-color rules, recursive controlizers and
addition, Euler decomposition of every 2×2 unitary, the five named source completeness
rules, and verified import of actual SQIR circuits with source application examples.

Initial implementation is complete. The V1–V8 source responsibilities are recorded in
[Source map](docs/SourceMap.md). For conventions and guarantees read
[Contracts](docs/Contracts.md); for checks read [Validation](docs/Validation.md).
[Architecture](docs/Architecture.md) describes the module interfaces and reuse.

The public entry point is `import VyZX`. Regressions are under
[Tests/VyZX](../Tests/VyZX/).
