# ViCAR Mathlib-study implementation

This implements the complete recommendation set from the
[open-ended Mathlib study](2026-12-01-ViCAR-MathlibStudy.md), including its optional
mathematical developments. PR #20 was merged first at
[`437afa4`](https://github.com/eiKeViN/LeanQWIRE/commit/437afa48a53e67e2552e6ad9d2232dc3a7b43acf).
The study and its archived probes remain historical records of the earlier baseline.
Lean and all dependency revisions are unchanged.

## Recommendation coverage

Paths in the table are relative to the repository root. Tests consume the installed
APIs rather than the historical scratch probes.

| Recommendation | Implementation | Evidence of use |
| --- | --- | --- |
| Executable application for chosen setoids | `ForMathlib/Order/Setoid/Map.lean`: `macro_inline` function-like instance | `Tests/ForMathlib/Setoid.lean` defines `runChosen` with noncomputably chosen endpoint setoids and checks actual evaluation to `7`. |
| Kernel and explicit representative computations | `Hom.setoid_eq_ker`; `quotientHomEquiv` uses `quotientKerEquivOfRightInverse` | Both directions compute on supplied representatives by `rfl`; unequal parity representatives retain the same quotient function. |
| Exact dependent-sum relation | `ForMathlib/Order/Setoid/Sum.lean`: `SigmaStep.equivalence`, `sigma_rel_iff_step`, `sigma_mk_rel_iff` | Same-fiber equivalence and different-tag separation; infinite/dependent consumers remain. Diagram colimit edges retain their required closure. |
| Public projection capabilities | `ForMathlib/CategoryTheory/Category/Cat/NatIso.lean` and `ViCAR/Models/Cat.lean` export `Full` and `EssSurj` | Instance synthesis and generic lifting use both named projections without unfolding their definitions. |
| Cat quotient object meaning and descent | `nonempty_natIsoProjection_obj_iso_iff`, `equivalenceToNatIsoQuotientIso`, `moduloNatIsoIsomorphismClasses` | `Tests/ForMathlib/CatNatIso.lean` uses a non-strict category equivalence and checks descent against ordinary isomorphism classes. |
| Raw functor and product generalization | `ViCAR/Classes/Functor/Category.lean`, `Classes/Category/Pi.lean`; old model aliases retained | Lawless-source transformation composition/category, law-free product assembly and selected-target-only component laws in `Tests/ViCAR/Cat.lean`. |
| Raw/native functor-category equivalence | `ViCAR/Classes/Functor/Quotient.lean` | Fully faithful/essentially surjective comparison; explicit representative lifts and round trips. Choice occurs in the reverse construction. |
| Exponential representation in both directions | `ForMathlib/CategoryTheory/Limits/Shapes/Exponential.lean`: `ChosenProductsWith`, reverse representation constructor, evaluation universal element | `Tests/ForMathlib/Exponential.lean` independently supplies product data and a representation, changes both product order and representing carrier, and compares evaluation/transposes in both directions. |
| Native exponential on the existing setoid carrier | `ViCAR/Models/Setoids/Exponential.lean`: `curryHom`, `exponentialWitness` and quotient comparison laws | `Tests/ViCAR/SetoidExponential.lean` uses parity addition, unequal representative transposes, native beta/eta and ordinary quotient-function evaluation. |
| Pair-specific mathematical counterexample | `Tests/ForMathlib/Exponential/PairOnly.lean` | In the five-element diamond, atom/atom has exponential top, while atom/bottom has none for any object or product selection. |
| Actual functor internal hom | `Tests/ForMathlib/Exponential/FunctorHom.lean` | On `0 → 1`, `(∅ → 1)` and `(∅ → Bool)` have at least two native internal-Hom values at `0`; the pointwise function space is unique, so even an arbitrary equivalence is impossible. |
| Exact quotient interpretation interface | `ViCAR/Classes/Functor/Native.lean` | Functor, transformation and natural-isomorphism lift/restrict equivalences, restriction uniqueness and relation composition helpers; `Tests/ViCAR/RawInterpretation.lean`. |
| Lawless diagrams and free-path universal properties | `ForMathlib/CategoryTheory/PathCategory/Cones.lean`; `ViCAR/Classes/Category/Paths.lean`; `Models/Setoids/PathLimits.lean` | Generator/all-path compatibility in both directions, exact leg-setoid quotient correspondence, native limit/colimit properties of the retained raw constructions, and Type interpretation. Independent quiver tests have no possible identity family. |
| Tagged Cartesian structure and relation boundaries | `ViCAR/Models/Relations{,Sum}.lean`; native RelCat product/monoidal leaves | Sum Cartesian inference, exact projection/tensor formulas, graph/iso interpretation and native associator/symmetry proof reuse. Arbitrary relational naturality remains covered. |
| Native relational biproducts and real block consumers | `ForMathlib/CategoryTheory/Category/RelCat/Biproducts.lean` | `Tests/ForMathlib/RelCat/Biproducts.lean` proves generic two-by-two block multiplication has disjunction of composed relations as its entry, plus finite/infinite routing and zero off-diagonal entries. |
| Product-tensor distributivity and zero absorption | `ForMathlib/CategoryTheory/Category/RelCat/Distributive.lean`; source relation bridge | Native coproduct preservation and `IsMonoidalDistrib`, both carrier-map comparisons, finite coproducts and zero absorption; tests use arbitrary relations. A one-point/two-point counterexample excludes Cartesian distributivity for the sum tensor. |
| Pure structural coherence reflection | `ViCAR/Classes/Monoidal/Coherence.lean` | `Tests/ViCAR/Coherence.lean` compares five-factor reassociation/unit-removal paths, derives the tensor-unit unitor equation, specializes to Type and checks that arbitrary gates stay distinct. |

## What changed for a consumer

The improvements cross previously disconnected representation boundaries. The native
setoid exponential witness now consumes any quotient arrow while keeping the original
raw function carrier. A proof can change its chosen products and compare transposes
using public equations. A raw functor category no longer needs indexing laws introduced
only by the old proof route. Native transformations and functors lift back through a
clearly marked representative-choice boundary.

For lawless diagrams, generators now suffice to construct native cones and cocones;
the existing compatible-family and generated-edge objects satisfy full native universal
properties of the free-path diagram. For relations, the new biproduct instances make
Mathlib's block/routing interfaces available. The block entry theorem identifies the
resulting operation as disjunction of paths. These are concrete uses of the added
abstractions, rather than solely more instance declarations.

The new negative examples constrain further API design: one exponential pair does not
provide every output, internal hom need not be pointwise, and the sum tensor's Cartesian
structure does not imply the distribution property of the carrier-product tensor.
Structural coherence retains formal words; equal interpreted objects alone do not
justify identifying arbitrary parallel arrows.

## Placement and scope

Native quiver, relation, setoid and representability mathematics stays in `ForMathlib`.
Raw data, tensor selection, source compatibility names and representative interpretation
bridges stay in ViCAR. No new physics or shared CSlib-semantic requirement emerged, so
this work adds no forced `ForPhyslib` or `ForCSlib` content. The maintained
[placement record](../../ForMathlib/docs/UpstreamPlacement.md) contains the reuse evidence.

The future coherence reifier/foliation/tactic packages, matrix/ZX models and editor
integration remain separate work. This round installs pure structural proof support,
not those complete packages. It makes no claim of upstream acceptance or measured
runtime/elaboration improvement; executable coercion and new abstraction-level consumers
are the demonstrated effects.

## Validation and independent review

Focused builds pass for each completed group. An independent reviewer compiled new
scratch consumers for mod-three representative maps, exact sigma relations, generic
lawless raw APIs, Cat projection properties, exponential comparisons and structural
coherence. The reviewer also reran the installed mathematical/semantic suites and found
no defect in those reviewed groups.

The relational reviewer separately compiled generic split/merge idempotence for arbitrary
relations, finite routing, both tensor selections, zero absorption and cone/cocone
uniqueness. A negative instance check confirmed that selecting the native sum tensor
cannot silently make the product-tag interpretation monoidal. The discriminating
free-diagram example was retained as
`Tests/ViCAR/RawInterpretation/Closure.lean`: its source is provably lawless, its limit
is empty, and a reverse edge missing from the generating relation is present in the
colimit equivalence closure.

| Integrated check | Result |
| --- | --- |
| Default `lake build`, all configured targets | Passed, 9,933 jobs. The original pinned compiler was invoked serially using the existing local wrapper. |
| Transitive axiom audit | Passed for 24,972 imported project declarations; only `propext`, `Classical.choice`, `Quot.sound`. |
| Fresh `scripts.check_audit_coverage` | All 894 source modules loaded and selected, including all 20 new modules. |
| `scripts.sync_project_audit --check` | Passed; the library-root wiring remains unchanged, and the owning facades import the new leaves. |
| Project Python regressions | All 22 passed. |
| Targeted `simpNF` | All 17 touched foundation/interpretation modules checked passed after correcting the findings below. |
| Dependency directions, documentation paths, whitespace | No component/physics/CSlib import in `ForMathlib`; changed relative document links resolve; `git diff --check` passes. |

The simp check found useful integration issues beyond compilation: a graph-composition
lemma was preempted by native relation normalizations, structural-object rules used raw
constructors which Mathlib already normalizes to tensor notation, and several setoid
exponential rules were redundant or had non-normal implicit endpoints. The final change
retains the named semantic theorems, removes redundant simp registration, adds a normalized
raw evaluation rule and states the structural/endpoint rules in the existing normal form.
Actual simplification consumers cover evaluation, transpose, uncurry and parameter maps.

An initial integration attempt overlapped a worker's Lake rebuild and reached the audit
while a rebuilt RelCat artifact was temporarily absent. All worker builds finished before
the successful final serial run. Existing warnings from unrelated components remain;
the new focused suites and targeted lint checks pass without warnings.

## Observed effect and limits

The concrete gain is compositional reuse. Ordinary representation uniqueness now compares
both chosen product cones and representing carriers; arbitrary native cones feed the
existing representative limit constructions; generic biproduct/distributivity operations
consume the relation models; and Mathlib structural coherence proves a raw relation goal
without reproducing the coherence proof. Public functor capability instances and weaker
source assumptions make previously unavailable generic consumers elaborate directly.

The negative examples preserve the intended generality boundaries: one exponential pair
does not supply every output, internal Hom is not pointwise functions, the sum tensor is
not distributive, and structural coherence does not identify arbitrary gates. These are
kernel-checked distinctions rather than proposed uses.

No proof-search or compilation speedup was benchmarked, and no numerical quality score is
claimed. The larger extensions add theory and test code; their benefit is demonstrated by
the consumers above. C3 matrix/ZX models, a structural reifier/foliation engine, general
automation and editor display remain separate packages. No upstream submission is part
of this experiment; the mathematics is developed in `ForMathlib`, with raw representations
and their bridges retained in ViCAR. No new Physlib or CSlib capability was needed.
