# VQO

Oracle assembly, classical/Fourier arithmetic, imperative compilation, oracle examples and
the PQASM Hadamard extension. Source: [inQWIRE/VQO@e57d3fc](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).

- For source correspondence and contract ownership, start with [Coverage](docs/Coverage.md).
- For source state, typing, inverses and actual native lowering, read [OQASM](docs/OQASM.md).
- For word arithmetic, workspace and native guarantees, read [classical arithmetic](docs/ClassicalArithmetic.md).
- For Fourier word conventions, arithmetic guarantees and literal source issues, read [Fourier arithmetic](docs/FourierArithmetic.md).
- For imperative execution, compiler guarantees, program refinements and oracles, read [imperative compilation](docs/ImperativeCompilation.md).
- For Had-prefix rules and physical H/inverse domains, read [PQASM](docs/PQASM.md).
- To select regressions, read [test responsibilities](../Tests/VQO/docs/Coverage.md); for independent checks, read [validation](docs/Validation.md).
- For whole-project build/audit commands, read [project validation](../docs/Testing.md).

Use `import VQO` for the public aggregate; [VQO.lean](../VQO.lean) lists the narrower group facades.
