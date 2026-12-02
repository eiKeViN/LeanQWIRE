# Executable checks

Use the [script index](README.md) and the affected component's validation guide.
Run Python entry points from the repository root with
`python -B -m scripts.<component>.<module>`.

Export actual Lean outputs and keep expected results in independent checkers.
Place shared simulation support outside command entry points. Preserve declared numerical
budgets and the external-execution boundary.
