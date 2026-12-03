# Shared mathematical foundation examples

[RelCat.lean](RelCat.lean) exercises the native relation-category foundations without
importing ViCAR. It factors the natural-number order through an infinite dependent
family of finite ranks, tests empty products/coproducts and both explicit tensor choices,
and distinguishes correlated Boolean relations with equal coordinate projections.

Additional suites also import no ViCAR implementations:

- [Setoid.lean](Setoid.lean): parity representatives, quotient function completeness,
  order-sensitive and heterogeneous composition, disjoint tags, dependent-family descent
  and naturality of product/sum/Pi comparisons.
  It also checks executable application with a chosen noncomputable setoid, kernel
  semantics, explicit-right-inverse computation and the exact dependent-sum relation.
- [Exponential.lean](Exponential.lean): chosen exponentials in the category of infinite types,
  its absence of a terminal object, reverse representability and compatibility across
  different product/representing-object choices.
- [Exponential/PairOnly.lean](Exponential/PairOnly.lean): the five-element diamond has
  one exponential pair while a second output admits no representing object.
- [Exponential/FunctorHom.lean](Exponential/FunctorHom.lean): the actual native internal
  Hom of walking-arrow diagrams is not the pointwise function space.
- [CatNatIso.lean](CatNatIso.lean): unequal naturally isomorphic functors share a class,
  nonisomorphic empty/unit functors remain distinct, quotient-object isomorphism means
  category equivalence, and isomorphism classes descend.
- [RelCat/Biproducts.lean](RelCat/Biproducts.lean): generic relational block composition,
  disjunction of paths and finite/infinite biproduct routing.
- [RelCat/Distributive.lean](RelCat/Distributive.lean): native product-tensor
  distributivity, zero absorption and the sum-tensor counterexample.
- [Paths.lean](Paths.lean): native cones/cocones built from generator equations and
  compatibility with composite paths.
- [Matrix.lean](Matrix.lean): native Kronecker symmetry, rectangular swap naturality,
  empty dimensions and trace contractions.
- [MatrixFiniteSupport.lean](MatrixFiniteSupport.lean): arbitrary rectangular matrices
  are determined by their bilinear response, including empty index types.
- [FiniteGenerated.lean](FiniteGenerated.lean): finite generated equivalence relations,
  transitive/repeated constraints, independent quotient classes, assignment factorization,
  sum transport and cached relation decisions; imports no TensorLean implementation.
- [PEquiv.lean](PEquiv.lean): consistent extension of native partial bijections, conflict
  rejection, preservation of old constraints and constructive totalization to embeddings
  or equivalences, including empty carriers.
- [Sum.lean](Sum.lean): kernel-computable equality and deduplication of tagged, genuinely
  equal quotient representatives, including both tags and nested sums; imports no TensorLean.

For build, axiom-audit and source-coverage checks, read
[Whole-project validation](../../docs/Validation.md). The
[placement record](../../ForMathlib/docs/UpstreamPlacement.md#native-relation-category-structures)
explains the foundation's API and reuse decisions.
