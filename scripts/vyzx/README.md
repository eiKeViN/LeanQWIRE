# Independent denotation checks

See [validation](../../VyZX/docs/Validation.md) for execution and acceptance,
and [regression coverage](../../Tests/VyZX/docs/Coverage.md) for the corpus and
the scalar-synthesis boundary.

`Export.lean` kernel-checks each normalization equality from an actual
`ZX.denote` entry before serializing its arithmetic expression. The serializer
and Python floating evaluation remain external checks; they introduce no Lean
axioms or numerical theorems.
