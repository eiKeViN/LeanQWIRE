# Lean regressions and project checks

[QWIRE](QWIRE/README.md) · [SQIR](SQIR/README.md) · [VOQC](VOQC/README.md) · [Project audit](Project/README.md).
Run `lake build Tests` for all suites, or `lake build +Tests.QWIRE` (likewise SQIR/VOQC) for one component.
Internal families mirror their implementations; named test declarations retain their existing namespaces.
See [validation](../docs/Testing.md) for the complete build and independent tools in `scripts/`.
