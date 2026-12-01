# Shared mathematical foundation examples

[RelCat.lean](RelCat.lean) exercises the native relation-category foundations without
importing ViCAR. It factors the natural-number order through an infinite dependent
family of finite ranks, tests empty products/coproducts and both explicit tensor choices,
and distinguishes correlated Boolean relations with equal coordinate projections.

Additional suites also import no ViCAR implementations:

- [Setoid.lean](Setoid.lean): parity representatives, quotient function completeness,
  order-sensitive and heterogeneous composition, disjoint tags, dependent-family descent
  and naturality of product/sum/Pi comparisons.
- [Exponential.lean](Exponential.lean): chosen exponentials in the category of infinite types,
  its absence of a terminal object, and native representability and naturality.
- [CatNatIso.lean](CatNatIso.lean): unequal naturally isomorphic functors share a class,
  while nonisomorphic empty/unit functors remain distinct.

For build, axiom-audit and source-coverage checks, read
[Whole-project validation](../../docs/Validation.md). The
[placement record](../../ForMathlib/docs/UpstreamPlacement.md#native-relation-category-structures)
explains the foundation's API and reuse decisions.
