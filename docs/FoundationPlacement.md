# Foundation placement and development

This guide covers reusable foundations developed against Mathlib, Physlib and CSlib.
Extensions may go beyond source ports; upstream PRs are not required.

## Placement principles

Place each capability by its subject and intended uses.

| Home | Principle |
| --- | --- |
| `ForMathlib/` | General mathematics on compatible objects and APIs, useful beyond the motivating quantum-information or program-semantics setting. |
| `ForPhyslib/` | Reusable physics or quantum-information APIs on native domain objects. Broad use within quantum projects is sufficient; current additions follow `QuantumInfo/...`. |
| `ForCSlib/` | Shared syntax, computational models, semantics, program equivalences and verification infrastructure integrated with CSlib abstractions. |
| Owning component | Concrete languages, source conventions, chosen representations, specialized constructions and component-level bridges, including those shared across inQWIRE components. |

A capability may split into mathematics, domain results and a component bridge. Explain
ambiguous placements. Proof length and consumer counts do not decide the home.

## Foundation development

- **Reuse before extending.** Search relevant subject directories recursively in the pinned
  dependencies and inspect candidate declarations before adding objects or APIs.
- **Preserve dependency direction.** Mirror suitable upstream paths and namespaces:
  `Mathlib/...`, Physlib / `QuantumInfo/...`, or `Cslib/...`. `For*` modules never import
  component implementations. `ForMathlib` imports only Mathlib and its own modules. Other
  areas use their intended dependencies and appropriate `ForMathlib` additions; no chain
  through all three libraries is required.
- **Record the reasoning once.** In the destination's reuse/placement record, state searched
  paths and pinned revision, reused API, missing capability or proposed extension, intended
  home, actual or proposed uses, and unresolved choices. Keep detailed searches there,
  or in the area's README while empty, and link from this guide's examples.

Placement records: [Mathlib](../ForMathlib/docs/UpstreamPlacement.md),
[Physlib](../ForPhyslib/docs/UpstreamPlacement.md) and [CSlib](../ForCSlib/README.md).

## Examples

Developed cases link to implementations and uses; retained cases explain component placement.
Hypothetical cases suggest future work.

| Example | Placement or possible split | Evidence or next step |
| --- | --- | --- |
| **Developed:** relation-category products, coproducts and two tensors | [Native `RelCat` structures](../ForMathlib/CategoryTheory/Category/RelCat/Products.lean) and [tensors](../ForMathlib/CategoryTheory/Category/RelCat/Monoidal.lean) in `ForMathlib` concern arbitrary types and relations. ViCAR retains tensor tags, curried predicates and [representation bridges](../ViCAR/Models/Relations.lean). | [Order-factorization and correlated-relation examples](../Tests/ForMathlib/RelCat.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#native-relation-category-structures). |
| **Developed:** setoid maps and quotient constructions | [Maps/quotient functions](../ForMathlib/Order/Setoid/Map.lean) and [disjoint sums](../ForMathlib/Order/Setoid/Sum.lean) live in `ForMathlib`. ViCAR reuses native product/Pi constructions and retains its object/diagram representations. | [Parity and dependent-family uses](../Tests/ForMathlib/Setoid.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#setoid-maps-and-quotient-constructions). |
| **Developed:** a single pair's exponential universal property | The [shared interface](../ForMathlib/CategoryTheory/Limits/Shapes/Exponential.lean) connects selected products with native representability. ViCAR retains source names and input-order adapters. | [Exponential without a terminal object](../Tests/ForMathlib/Exponential.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#pair-specific-exponentials). |
| **Developed:** functors modulo natural isomorphism | The [native Cat congruence/quotient](../ForMathlib/CategoryTheory/Category/Cat/NatIso.lean) uses ordinary categories and functors; ViCAR keeps raw adapters. | [Positive and negative functor examples](../Tests/ForMathlib/CatNatIso.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#cat-modulo-natural-isomorphism). |
| **Developed:** generator equations for free-diagram cones | [Native path cones/cocones](../ForMathlib/CategoryTheory/PathCategory/Cones.lean) in `ForMathlib` concern arbitrary quivers and categories. [Lawless raw-diagram interpretation](../ViCAR/Models/Setoids/PathLimits.lean) and representative choices stay with ViCAR. | [Composite-path examples](../Tests/ForMathlib/Paths.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#free-path-cones-and-cocones). |
| **Retained:** raw category/tensor data, lawless-index diagrams and concrete representations | [Component interfaces](../ViCAR/docs/Architecture.md#foundation-ownership) retain operations before laws, semantic relations and source representations; [equivalence bridges](../ViCAR/Classes/Category/Native.lean) support ordinary categories and congruences. | Native Mathlib categories require equality laws. Existing native Type/functor/Pi/limit APIs supply the remaining general interfaces. |
| **Hypothetical:** representation transport for operators or channels | Linear algebra may fit `ForMathlib`; native quantum results, `ForPhyslib`; register-language conventions, the component. | Identify a concrete requirement and inspect existing APIs. |
| **Hypothetical:** compositional preservation of program behavior | Shared transition-system or simulation results may fit `ForCSlib`; a circuit language's interpretation stays with its component. | Establish a useful result fitting existing semantic abstractions. |

As candidates develop, update their API, rationale, use and validation links, including changed
conclusions. Add cases when they clarify a placement decision.
