# LeanQWIRE

Lean 4 counterparts to the [inQWIRE ecosystem](https://github.com/inQWIRE), developing checked
circuit semantics, verification, compilation and reusable quantum foundations.

| Implementation | Scope | Regressions |
| --- | --- | --- |
| [QWIRE / ReQWIRE](QWIRE/README.md) | Typed circuits, density semantics, ancillas and synthesis | [QWIRETests](QWIRETests/README.md) |
| [SQIR](SQIR/README.md) | Fixed-register programs, algorithm/QEC cases and constructed Shor | [SQIRTests](SQIRTests/README.md) |
| [VOQC](VOQC/README.md) | Optimization, compilation, layouts and routing | [VOQCTests](VOQCTests/README.md) |

Source-responsibility groups have public import entry points; implementation and regression
files are organized under their owning groups. Public declaration namespaces remain unchanged.

Use the pinned toolchain from the repository root:

```sh
lake exe cache get
lake build
```

[Development](AGENTS.md) · [Validation](docs/Testing.md) · [Sources](docs/References.md) ·
[History](docs/history/README.md). Foundations are staged in [ForMathlib](ForMathlib/README.md),
[ForPhyslib](ForPhyslib/README.md) and [ForCSlib](ForCSlib/README.md).
