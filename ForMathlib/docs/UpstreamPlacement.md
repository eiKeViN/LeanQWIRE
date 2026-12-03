# Mathlib reuse and placement records

Search evidence uses the revisions pinned in `lakefile.toml` and `lake-manifest.json`.
Use the matching row when extending a staged module; a recorded search is evidence for that
revision, not a claim about every later upstream version. Follow the root development rules
and update the relevant record for each demonstrated gap. Staging paths are not namespaces.

| Work area / searched paths | Reuse, gap, destination and consumer |
| --- | --- |
| **Sum equality over quotient classes** — Lean `Init/Core.lean`, Mathlib `Data/Sum/Basic`, `Data/Fintype/Sum` | The pinned derived sum equality transports positive component equality, blocking kernel reduction for non-definitional quotient equalities. `ForMathlib/Data/Sum/Basic.lean` supplies the named, explicitly selected `Sum.decidableEq` using constructor injectivity without equality transport. TensorLean finite presentations and independent tagged-quotient consumers exercise it. |
| **Finite partial-bijection search** — Mathlib `Basic/PEquiv`, `Data/Fintype/{Basic,EquivFin,Perm}`, `Logic/Embedding/Basic` | Native `PEquiv` already stores mutually inverse optional maps, its inclusion order and total equivalence adapter. Missing consistent insertion and checked constructive totalization are in `ForMathlib/Basic/PEquiv.lean`, namespace `PEquiv`; consumed by TensorLean comparison/matching and independent partial-map examples. |
| **Finite generated equivalence relations** — Mathlib `Logic/Relation`, `Order/Setoid/Basic`, `Data/Fintype/{Basic,Quotient,Pi}` | Reuse `Relation.EqvGen.setoid`, native `Setoid.liftEquiv`, quotients and finite sums. No executable finite-pair class merge or cached generated-relation decider was found. / `ForMathlib/Order/Setoid/FiniteGenerated{,Decidable}.lean`, namespace `Setoid.FiniteGenerated`; used by TensorLean vertex gluing and independent finite quotient consumers. |
| **Matrix and channel basics** — Mathlib → LinearAlgebra → Matrix; LinearAlgebra → UnitaryGroup; Data → Fintype | Reuse genuine finite-index matrices, matrix operations, trace, basis entries, finite products and unitary groups. Reuse the existing operations; relational entry-support is handled in the additional search below. / Existing imports; additions stay below their matching Mathlib paths. |
| **Support and channel foundations** — Mathlib → Data → Matrix → Basic/Basis/Diagonal; LinearAlgebra → Matrix → IsDiag/Block | Matrix units, pointwise arithmetic and diagonal predicates exist. A general binary relation of allowed entries, with weakening/addition/scaling/submatrix and unit/product/adjoint lemmas, was not found in these modules. This has no quantum-specific dependency. / `ForMathlib/Data/Matrix/Support.lean`, namespace `Matrix`; consumed by mixed classical/quantum support soundness. |
| **Finite-coordinate embeddings** — Mathlib → LinearAlgebra → UnitaryGroup; LinearAlgebra → Matrix → Kronecker; Logic → Equiv → Prod; Logic → Function → Basic | Reuse `kronecker_mem_unitary`, `submatrix_equiv_mem_unitary`, `mul_kronecker_mul`, `Equiv.funSplitAt`, and `Function.update_comm`. No arbitrary-coordinate finite-product local-unitary embedding and disjoint-coordinate commutation API was found. / `ForMathlib/LinearAlgebra/Matrix/LocalUnitary.lean`: `Matrix.unitaryAt`, homomorphism/inverse laws, local update action and commutation, plus basis-permutation unitaries. Consumed by `SQIR/UnitarySem/Basic.lean` and therefore VOQC's concrete commutation proof. |
| **Unitary transport and phase gates** — Mathlib → LinearAlgebra → UnitaryGroup / Matrix → Kronecker; Physlib → QuantumInfo → ForMathlib → HermitianMat → Unitary | Mathlib supplies unbundled Kronecker unitarity and multiplication laws; Physlib already has a bundled tensor operation downstream. `ForMathlib/LinearAlgebra/Matrix/UnitaryTransport.lean` packages reindex/tensor group laws using only Mathlib, avoiding a forbidden Physlib dependency in the Mathlib staging layer. The same underlying Kronecker convention is retained. / Real-angle program tensor semantics, coherent control blocks, register/pair embeddings and native lowering. |
| **Unitary transport and phase gates** — Existing staged LocalUnitary; Mathlib → Logic → Equiv → Prod and Function → update | Add local diagonal embedding, coordinate-preserving diagonal/permutation commutation, permutation diagonal conjugation, and coordinate-transport naturality in `LocalUnitary.lean` and `LocalUnitaryRelabel.lean`. Coordinate and alphabet types remain arbitrary finite types. / SQIR relabeling, diagonal-phase/CNOT identities, arbitrary-register propagation equations. |
| **Measured-program semantics** — Mathlib → Analysis → InnerProductSpace → `PiL2`; LinearAlgebra → Matrix → Hermitian / PosDef | Reuse the finite-dimensional Euclidean norm, its zero characterization, positive outer products and matrix traces. The inductive program evaluation and multiplicity-preserving branch enumeration are syntax-specific and remain in `SQIR/NDSem`. |
| **Optimization and mapping** — Mathlib → Combinatorics → SimpleGraph → Connectivity / Walk / Paths / Product | Reuse graph reachability, shortest-walk facts, finite equivalences and the path-graph box product. Hardware edge direction, bounded operand paths, layout frames, source greedy preferences and gate-dependent routing remain VOQC-specific. / No new staging module; graph and routing APIs stay in `VOQC/`. |
| **Shor mathematical consumer bridges (2026-11-22)** — Boolean functions / bitvectors: Mathlib `Data/BitVec.lean`, `Data/Nat/{Bits,Bitwise}`, `Logic/Equiv/Fin/Basic`; core `Init/Data/BitVec/{Basic,Lemmas}` | Reuse `ofBoolListBE`, coordinate/extensionality/XOR laws and `BitVec.equivFin`. Missing finite-function equivalence goes in `ForMathlib/Data/BitVec/OfFn.lean`, namespace `BitVec`. Existing QFT.value and application endian/range laws stay in SQIR/Shor/Registers. |
| **Shor mathematical consumer bridges (2026-11-22)** — Modular order: Mathlib `Data/Nat/{ModEq,GCD/Basic,Totient}`, `Data/ZMod/{Basic,Units,Coprime}`, `GroupTheory/OrderOfElement` | Reuse `Nat.ModEq`, `unitOfCoprime`, `orderOf`, Euler totient and gcd. Missing source-shaped natural modular-power/order bridges go in `ForMathlib/Data/ZMod/Order.lean`, namespace ZMod; proper gcd reduction goes in `ForMathlib/Data/Nat/ModEqFactor.lean`, namespace Nat. |
| **Shor mathematical consumer bridges (2026-11-22)** — Efficient continued fractions: Mathlib `NumberTheory/DiophantineApproximation/{Basic,ContinuedFractions}`, `Algebra/ContinuedFractions/Computation/{Translations,Approximations}`, `Data/Rat/{Defs,Lemmas,Floor}`; core natural division/gcd | Reuse the real Legendre theorem and normalized Rat denominator. Missing executable natural recurrence/real-convergent equality and finite budget goes in `ForMathlib/NumberTheory/DiophantineApproximation/RationalConvergents.lean`, namespace Rat. The independent Euclidean-depth logarithmic bound goes in `ForMathlib/Data/Nat/GCD/EuclideanBound.lean`, namespace Nat. |
| **Shor mathematical consumer bridges (2026-11-22)** — Finite probability: Mathlib `Probability/ProbabilityMassFunction/{Basic,Monad,Constructions}`, `Probability/Distributions/Uniform`, finite sums and ENNReal conversions | Reuse PMF, bind/map and event outer measure. Missing finite-real/counting/first-success bridges go in `ForMathlib/Probability/ProbabilityMassFunction/{FiniteEvents,FirstSuccess}.lean`, namespace PMF. No new probability distribution type is introduced. |
| **Shor mathematical consumer bridges (2026-11-22)** — Matrix norm preservation: Mathlib `LinearAlgebra/UnitaryGroup`, matrix multiplication/inner-product APIs; Physlib `QuantumInfo/ForMathlib/Majorization` | A similar calculation existed only locally inside the Physlib proof. The missing reusable normSq-of-mulVec theorem is staged in `ForMathlib/LinearAlgebra/UnitaryGroup.lean`, namespace Matrix.unitaryGroup. It does not import physics or circuit syntax. |
| **Shor mathematical consumer bridges (2026-11-22)** — Normalized cyclic Fourier columns: Mathlib `Analysis/Fourier/ZMod`, `Analysis/Fourier/FiniteAbelian/{Orthogonality,PontryaginDuality}`, `NumberTheory/LegendreSymbol/AddCharacter` | Reuse `ZMod.stdAddChar`, its primitive character theorem and finite character sums. Missing counting-normalized coefficient/Gram/translation interfaces go in `ForMathlib/Analysis/Fourier/ZMod/Orthogonality.lean`, namespace ZMod. Actual register embeddings and matrix eigenvectors remain in [SQIR/Shor/OrderFinding/OrbitStates](../../SQIR/Shor/OrderFinding/OrbitStates.lean). |
| **Shor mathematical consumer bridges (2026-11-22)** — Coherent Born marginal: Mathlib `Analysis/InnerProductSpace/{PiL2,Orthonormal}` | Reuse EuclideanSpace, `orthonormal_iff_ite` and `Orthonormal.inner_sum`. The missing explicit-amplitude Parseval wrapper goes in `ForMathlib/Analysis/InnerProductSpace/OrthonormalAmplitudes.lean`, namespace Complex; no alternative inner product is defined. |
| **Shor mathematical consumer bridges (2026-11-22)** — General Fourier lower bound: Mathlib `Analysis/SpecialFunctions/Trigonometric/Bounds`, `Analysis/Real/Pi/Bounds`, `Analysis/Complex/Trigonometric`, `Algebra/BigOperators/Fin` | Reuse cosine Taylor lower bounds, proved pi bounds, complex exponential/norm and finite-index transport. Missing centered second-moment/Fourier-sum inequalities go in `ForMathlib/Analysis/SpecialFunctions/Trigonometric/FiniteSum.lean`, namespaces Real/Complex. Actual inverse-QFT and QPE consequences remain in SQIR. |
| **Shor mathematical consumer bridges (2026-11-22)** — Quantitative totient: Mathlib `Data/Nat/{Totient,PrimeFin,Factors,Factorization,Log}`, `NumberTheory/ArithmeticFunction/{Defs,Misc,Carmichael}`, `Data/Finset/Max` | Reuse Euler's product, prime-support divisibility, maximum induction and natural logarithm comparisons. Missing elementary product/density estimates go in `ForMathlib/Data/Nat/TotientBounds.lean`, namespaces Finset/Nat. The source fourth-power estimate follows from the stronger inverse-logarithmic bound. |
| **Shor mathematical consumer bridges (2026-11-22)** — Coprime decomposition/half lcm: Mathlib `Data/Nat/Factorization/{Basic,PrimePow}`, `Data/Nat/Prime`, `Data/ZMod/Basic` | Reuse minFac, ordProj/ordCompl, factorization multiplication/lcm and divisibility comparisons. Missing source-shaped prime-power splits and lower-depth divisibility into lcm/2 go in `ForMathlib/Data/Nat/Factorization/{CoprimeSplit,HalfLCM}.lean`, namespace Nat. |
| **Shor mathematical consumer bridges (2026-11-22)** — Two-adic order counting: Mathlib `GroupTheory/{FiniteAbelian,PGroup,Sylow,SpecificGroups/Cyclic,OrderOfElement,Coset/Card}`, `RingTheory/ZMod/UnitsCyclic`, `NumberTheory/Padics/PadicVal/Basic` | Reuse cyclic power-kernel cardinality, odd-prime-power unit cyclicity, order divisibility and multiplicity. Missing half-power kernel/valuation-stratum counting goes in `ForMathlib/GroupTheory/SpecificGroups/Cyclic/OrderValuation.lean`; its unit specialization goes in `ForMathlib/RingTheory/ZMod/OrderValuation.lean`. CRT transfer into the source base interval remains [SQIR/Shor/Reduction/Counting](../../SQIR/Shor/Reduction/Counting.lean). |


## Kernel-computable sum equality

The pinned Lean core derives `DecidableEq` for `Sum`. In a positive same-constructor case,
its decision transports along component equality. A generated quotient can identify two
different representatives, so that equality is proved but not definitional: the transport
then blocks kernel reduction of the sum decision. Compiled execution erases the proof and
does not expose the obstruction. Native product equality already uses direct decisions.
No alternative sum decision avoiding this transport was found in the inspected native paths.

[Data/Sum/Basic.lean](../Data/Sum/Basic.lean) provides a named decision procedure on native
sums, using `decidable_of_iff` and constructor injectivity. It installs no global competing
instance. Callers explicitly choose it where kernel computation of component equality matters.
[Independent consumers](../../Tests/ForMathlib/Sum.lean) decide both tags, mismatched tags,
nested sums and list deduplication over identified quotient representatives. TensorLean uses
the same choice in finite-presentation constructors; no component representation is imported
by this general mathematical utility.

## Compatible partial equivalences

The pinned native `Mathlib/Basic/PEquiv.lean` supplies optional forward/inverse maps with an
exact inverse law, empty/singleton maps, composition, the inclusion order, injectivity facts
and `Equiv.toPEquiv`. `Mathlib/Data/PEquiv.lean` is a deprecated facade. The inspected native
API does not supply consistent pair insertion or constructive checked promotion of a supplied
partial bijection to a total embedding/equivalence.

[Basic/PEquiv.lean](../Basic/PEquiv.lean) adds these operations on the native structure.
An existing identical pair is accepted; overwrites and target collisions are rejected.
Successful finite insertion preserves the original partial map and every requested pair.
Totalization uses `Option.get` and the stored inverse, without choosing new inverse data.
An embedding only requires forward totality; an equivalence also requires reverse totality.
These are general partial-bijection facts, independent of graph labels, incidence or search.

[Independent consumers](../../Tests/ForMathlib/PEquiv.lean) distinguish repeated constraints
from conflicting ones, forward totality from bijectivity and empty-source from empty-target
cases. TensorLean retains candidate traversal order, incidence checks and graph search in
the component. No second `Piso` representation is needed for the source's partial bijections.

## Finite generated equivalence relations

The pinned native `Relation.EqvGen` defines the least equivalence relation containing a
relation. `Setoid.liftEquiv` identifies quotient functions with relation-respecting functions;
the native quotient and `Fintype` interfaces supply classes and finite sums. The missing
capability is an executable generated equivalence for a finite list of pairs, including
a practical finite decision path and its bridge to those native interfaces.

[FiniteGenerated.lean](../Order/Setoid/FiniteGenerated.lean) constructs successive class merges,
proves agreement with native equivalence closure, and specializes `Setoid.liftEquiv` to
assignments agreeing on the supplied pairs. Its sum theorem abstracts the quotient's finite
enumeration, so a different correct enumeration does not obstruct downstream rewriting.
[FiniteGeneratedDecidable.lean](../Order/Setoid/FiniteGeneratedDecidable.lean) proves that
cached finite-relation tables decide the same relation and shares the table throughout
quotient enumeration. Neither module imports TensorLean or other components.

This is general setoid mathematics: it applies to arbitrary carrier values and compatible
functions, independent of labels, graph incidence or scalar semantics. The
[independent consumers](../../Tests/ForMathlib/FiniteGenerated.lean) check transitive and
repeated identifications, surviving unrelated classes, empty types, assignment counting,
sum transport and cached decisions. TensorLean retains the choice of boundary pairs and
the interpretation of the resulting quotient as a graph.

## Local linear insertion and single-qubit errors

Consumer: the arbitrary-local-error contract of the nine-qubit SQIR case study.
Searched Mathlib `LinearAlgebra/Matrix/`, especially `Kronecker.lean`, `Data/Matrix/` and
`Equiv.funSplitAt`. Existing staged `LocalUnitary` accepts only bundled unitaries. The missing
general local linear map is `ForMathlib/LinearAlgebra/Matrix/LocalOperator.lean`, namespace
Matrix: existing Kronecker/submatrix operations give linearity, identity and multiplication;
its value on a unitary equals `unitaryAt`.

## Shor arithmetic and executable inverses

- Searched `Data/Nat/{ModEq,Bitwise}`, `Algebra/BigOperators/{Fin,Group/Finset/Defs}` and core
  `Init/Data/Nat/{Mod,Bitwise/Lemmas}` / `Init/Data/BitVec/Bitblast`. Reused `Nat.mod_pow_succ`,
  `Nat.toNat_testBit`, `Finset.sum_nat_mod`. Missing modular-adder flag and weighted-prefix
  bridges are in `ForMathlib/Data/Nat/ModEqArithmetic.lean`, namespace Nat.
- Reused Mathlib `ZMod.inv`, its `Nat.gcdA` implementation and coprime multiplication theorem.
  Only application representative/range/cleanup bridges are added in
  `SQIR/Shor/Arithmetic/ModularInverse.lean`; no factor/order oracle supplies constants.
- Reused core `BitVec.ofBoolListLE`, bit/add/carry laws and explicit equality bridges to
  register/list word values, rather than introducing another word type.
- Mathlib already provides exact rounding. Shor-specific nearest samples, validators and
  bounded factor consumers stay in `SQIR/Shor/`.
- `of_den_mono` concerns unreduced generalized-CF denominators. The normalized rational
  denominator monotonicity used for earliest/minimum selection is proved in the staged
  `RationalConvergents` module using upstream rational arithmetic.

## Native relation-category structures

Search baseline: Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as pinned in the
manifests. A recursive `RelCat` search through `Mathlib/` found references only in
`CategoryTheory/Category/RelCat.lean`. That module supplies the category of relations,
`graphFunctor`, its characterization of isomorphisms and `opEquivalence`. It does not
supply the product, coproduct or monoidal structures used here.

Inspected `CategoryTheory/Limits/Shapes/{Products,FiniteProducts,Terminal}`,
`Limits/Shapes/BinaryProducts/BinaryFan`, `Monoidal/{Transport,Braided/Basic}` and
`Monoidal/Cartesian/Basic`. Reuse their `Fan`/`Cofan`, `IsLimit`/`IsColimit`,
`HasProducts`/`HasCoproducts`, chosen-finite-product construction and faithful monoidal
transport. The graph of an equivalence reuses `graphFunctor.mapIso`.

| Native module, namespace `CategoryTheory.RelCat` | Addition and consumers |
| --- | --- |
| [Category/RelCat/Products.lean](../CategoryTheory/Category/RelCat/Products.lean) | Binary products and coproducts on disjoint sums, terminal/initial empty object, and indexed products/coproducts on dependent sums. `I : Type u` and `F : I → RelCat.{u}` give `HasProducts.{u}` and `HasCoproducts.{u}`, with finite instances. ViCAR's sum-model projections and pairings reuse the native proofs through `toRelCat`. |
| [Category/RelCat/Monoidal.lean](../CategoryTheory/Category/RelCat/Monoidal.lean) | Explicit symmetric structures for conjunction on carrier products and summand-preserving relations on disjoint sums. The sum structure derives from chosen categorical products. ViCAR's product coherence and symmetry derive by faithful transport; its concrete predicates and tensor tags remain component-owned. |
| [Category/RelCat/Biproducts.lean](../CategoryTheory/Category/RelCat/Biproducts.lean) | Reuses the two sum universal properties as `BinaryBicone.IsBilimit` and `Bicone.IsBilimit`, with empty-relation zero morphisms. Native binary/finite/indexed biproduct interfaces support generic relational block composition and infinite routing; no preadditive instance is asserted. |
| [Category/RelCat/Distributive.lean](../CategoryTheory/Category/RelCat/Distributive.lean) | Uses `Monoidal.Distributive` and preservation of coproducts to equip the existing carrier-product tensor with `IsMonoidalDistrib`. Explicit carrier isomorphisms compare with native chosen maps. Tests distinguish this from the sum tensor, whose corresponding distribution would require a one-point/two-point isomorphism. |

These are general categorical constructions on arbitrary relations, including
nondeterministic ones; their statements require no circuit or quantum object. The
native indexed coproduct API extends the original ViCAR relational product scope.
The object constructors `sumObj`, `indexedSumObj` and `productObj` keep `RelCat`
visible to type inference in generic categorical composition and rewriting proofs.
The [independent mathematical examples](../../Tests/ForMathlib/RelCat.lean) use only
the shared foundations: they factor the order on naturals through an infinite dependent
family of finite ranks, and distinguish Boolean correlations lost by ordinary coordinate
projections. The [ViCAR models](../../ViCAR/Models/Relations.lean) and
[sum-model bridge](../../ViCAR/Models/RelationsSum.lean) supply concrete consumers.

The two native tensor structures are explicit values, selected locally. Disjoint sum
is the categorical product in `RelCat`; the conjunction tensor on ordinary carrier
products is a different structure. The indexed constructions prove products and
coproducts over the stated universe, rather than arbitrary diagram limits or colimits.

## Setoid maps and quotient constructions

Inspected Mathlib `Order/Setoid/Basic`, `Order/RelIso/Basic`, `Logic/Relation`,
`Basic/FunLike/Basic` and the category quotient APIs at the pinned revisions.
`RelHom` already bundles a relation-preserving function, and `RelHomClass` supplies
its shared interface. The initial narrower search missed this native API; absence
of the particular name `Setoid.Hom` was not evidence of a missing morphism concept.
Existing `Setoid.prod`,
`piSetoid`, `prodQuotientEquiv`, `piQuotientEquiv` and `liftEquiv` already supply
product/Pi constructions and quotient elimination. ViCAR now reuses these directly.
A recursive search found no disjoint-sum `Setoid.sum` or `Setoid.sigma` API for the
remaining constructions; `sigmaQuotientEquivOfLe` treats refinement of two setoids
on one carrier, rather than an arbitrary tagged family.

[Order/Setoid/Map.lean](../Order/Setoid/Map.lean) retains a setoid-indexed wrapper
with the existing `toFun`/`respects` constructor interface. It implements native
`RelHomClass`; its conversions to/from `RelHom` retain exactly the representative
function and reuse native identity/composition. The parity-refinement consumer
uses native `RelHom.ofLE` to construct its quotient map. A direct alias would
replace the existing named `respects` constructor field with `map_rel'`, so the
wrapper is retained for that explicit compatibility contract, rather than as a
new morphism hierarchy. The added mathematics is pointwise target equivalence,
induced quotient functions and the equivalence between map classes and quotient functions.
Its inverse chooses representatives; the forward interpretation is computable.
`Hom.setoid_eq_ker` exposes the standard kernel of that forward interpretation.
`quotientHomEquiv` uses Mathlib's explicit-right-inverse kernel equivalence, retaining
representative computations in both directions. The function-like instance is
`macro_inline`, matching native `RelHom` and allowing executable application even
when endpoint setoids are noncomputable choices.
Product, sum and Pi maps come with quotient-comparison naturality.
`Hom.comp g f` follows function-composition order and exposes identity/associativity
laws. Dependent-sum injections and descent retain the actual tagged representatives,
with both equality and pointwise-relation uniqueness. ViCAR's wrappers keep its
source-first composition convention and reuse this shared descent construction.
[Order/Setoid/Sum.lean](../Order/Setoid/Sum.lean) supplies binary/dependent disjoint-sum
setoids and their choice-free quotient equivalences, preserving tags.
`SigmaStep.equivalence` and `sigma_rel_iff_step` identify the existing generated
presentation with its exact fiber relation; `sigma_mk_rel_iff` exposes same-fiber
compatibility. This simplification applies to sums of setoids, whereas a diagram
colimit's generating-edge relation still needs its equivalence closure.

These constructions concern arbitrary equivalence relations and functions.
[Arithmetic and dependent-family examples](../../Tests/ForMathlib/Setoid.lean)
use parity, finite families and infinite sequences. ViCAR retains its bundled
objects and raw diagrams; its [quotient interpretation](../../ViCAR/Models/Setoids/Quotient.lean)
uses these foundations to construct an equivalence with Type and transfer small
native categorical (co)limits. This does not require new category laws for raw indices.

## Pair-specific exponentials

Inspected `CategoryTheory/Monoidal/Closed/{Basic,Cartesian}`, the binary-product
APIs and `CategoryTheory/Yoneda`. `Closed A` provides a right adjoint for all output
objects in a chosen monoidal category. `Functor.RepresentableBy` already supplies
the general representation API, but no selected-product interface for a single
pair with the source's weaker assumptions was found.

[Limits/Shapes/Exponential.lean](../CategoryTheory/Limits/Shapes/Exponential.lean)
expresses that pair-specific universal property using `BinaryFan.IsLimit`. It
derives product functoriality, parameter naturality and a `RepresentableBy` witness.
`ChosenProductsWith` independently exposes the product family and evaluation presheaf;
`ExponentialWitness.ofRepresentableBy` reverses the bridge. Native representation
uniqueness compares representing objects across different product choices, with explicit
evaluation/transpose/uncurry equations. This adds chosen-product mathematics without
requiring a new global closedness class.
ViCAR re-exports the interface and retains its argument-order conventions.
The [independent example](../../Tests/ForMathlib/Exponential.lean) constructs
exponentials in the full category of infinite types and proves that it has no
terminal object. It directly exercises the weaker assumptions.
The companion diamond-lattice example separates a single exponential pair from all
outputs for a fixed input. A native `Functor.HomObj` walking-arrow example demonstrates
why an internal hom of functors cannot generally use pointwise function spaces. The
diamond lattice was not found by a recursive search of the pinned order/lattice files;
its small construction remains test-owned, rather than being staged without a consumer.

## Cat modulo natural isomorphism

Inspected `CategoryTheory/Category/Cat`, `IsomorphismClasses`, `Quotient` and
`Whiskering`; a recursive category-theory search found no existing natural-isomorphism
hom-congruence or its quotient on Cat. Reuse `isIsomorphicSetoid` on each functor
category, whiskering of isomorphisms and the native category quotient.
[Category/Cat/NatIso.lean](../CategoryTheory/Category/Cat/NatIso.lean) owns this
congruence and exact-reflection projection. [Independent consumers](../../Tests/ForMathlib/CatNatIso.lean)
check that unequal naturally isomorphic functors agree and that nonisomorphic
empty/unit functors remain distinct. ViCAR supplies its raw adapters and their
equivalence with the shared quotient; its raw functor and product constructions stay local.
The projection's public `Full` and `EssSurj` instances expose existing quotient
capabilities at the named API. Quotient objects are isomorphic exactly when their
categories are equivalent. The existing native `isomorphismClasses` functor descends
by `Quotient.lift`, with an explicit comparison on representatives.

## Free-path cones and cocones

Inspected `CategoryTheory/PathCategory/Basic`, `Combinatorics/Quiver/Prefunctor`
and `Limits/Cones`. `Paths.lift`, induction and uniqueness already construct free-category
interpretations. No generator-equation characterization for both cone/cocone directions
was found in these files. [PathCategory/Cones.lean](../CategoryTheory/PathCategory/Cones.lean)
supplies those equivalences and constructors on arbitrary quivers and ordinary categories.
[Independent consumers](../../Tests/ForMathlib/Paths.lean) extend generator equations to
composite paths. ViCAR's raw diagrams and their representative setoid limits/colimits
consume this API through separate component-owned adapters. The native foundation
does not depend on raw syntax, quantum objects or program semantics.

## Kronecker finite matrices

Inspected the pinned `CategoryTheory/Preadditive/Mat`, `CategoryTheory/Monoidal`,
`Data/Matrix/{Basis,PEquiv,Kronecker}` and `LinearAlgebra/Matrix/{Kronecker,Vec,Trace}`
recursively. Native `Mat R` already supplies the finite-matrix category, and
`Matrix` supplies arithmetic, basis reconstruction, permutation multiplication,
column vectorization and trace identities. Reuse those interfaces directly.
No native Kronecker monoidal structure on `Mat R` was found.

[Monoidal/Mat.lean](../CategoryTheory/Monoidal/Mat.lean) adds that structure using
product index types and the graph matrices of ordinary equivalences. It proves
the monoidal, braided and symmetric laws over arbitrary commutative semirings.
The choices remain explicit values. Native `FintypeCat` uses a chosen finite
enumeration, while concrete products may have a different enumeration; the proofs
compare the resulting sums rather than relying on definitional equality.

[Matrix/Kronecker.lean](../LinearAlgebra/Matrix/Kronecker.lean) adds rectangular
swap naturality and trace contractions with the product-swap matrix. These are
general linear algebra over arbitrary finite index types, including empty types.
They depend only on Mathlib. Existing native `Matrix.vec` and trace/basis lemmas
need no parallel local implementation.

[Independent matrix consumers](../../Tests/ForMathlib/Matrix.lean) distinguish
forward/inverse permutation actions and bilinear/Hermitian contractions, and
exercise non-square matrix vectorization. The separate
[bilinear-response example](../../Tests/ForMathlib/MatrixFiniteSupport.lean)
reconstructs arbitrary rectangular operators, including empty-index cases.
ViCAR's concrete matrix adapters and ZX register/scalar conventions remain in
their component. `MatrixProjective` selects the native units-orbit relation to
serve that scalar policy while retaining zero morphisms; it is not a replacement
for native projective space, whose carrier excludes zero.
