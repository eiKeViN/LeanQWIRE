# VQO

Oracle assembly, verified native compilation, classical and Fourier arithmetic.
The source reference is [inQWIRE/VQO@e57d3fc](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).

- For implemented capabilities, proof contracts and source adaptations, read [Coverage](docs/Coverage.md).
- For Fourier words, literal source issues and arithmetic conventions, read [Fourier arithmetic](docs/FourierArithmetic.md).
- For semantic regressions and independent circuit checks, read [Validation](docs/Validation.md).
- For whole-project build and audit commands, read [Project validation](../docs/Testing.md).

Public imports are `VQO`, `VQO.OQASM`, `VQO.CLArith` and `VQO.RZArith`.
Internal implementations import concrete leaves.
