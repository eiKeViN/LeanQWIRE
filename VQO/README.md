# VQO

Oracle assembly, imperative compilation, native lowering, arithmetic and oracle examples.
The source reference is [inQWIRE/VQO@e57d3fc](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).

- For implemented capabilities, proof contracts and source adaptations, read [Coverage](docs/Coverage.md).
- For Fourier words, literal source issues and arithmetic conventions, read [Fourier arithmetic](docs/FourierArithmetic.md).
- For the imperative front end, program refinements and oracle examples, read [Imperative compilation](docs/ImperativeCompilation.md).
- For the Hadamard extension, literal source rules and native execution domains, read [PQASM](docs/PQASM.md).
- For semantic regressions and independent circuit checks, read [Validation](docs/Validation.md).
- For whole-project build and audit commands, read [Project validation](../docs/Testing.md).

Public imports are `VQO`, `VQO.OQASM`, `VQO.CLArith`, `VQO.RZArith`, `VQO.OQIMP`,
`VQO.OracleExample`, `VQO.Extraction` and `VQO.PQASM`.
Internal implementations import concrete leaves.
