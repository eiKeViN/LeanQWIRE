# Foundation placement and development

This guide defines LeanQWIRE's standard for developing and placing reusable foundations.
The `ForMathlib`, `ForPhyslib` and `ForCSlib` directories develop against the corresponding
libraries' objects, interfaces and subject areas. Submitting upstream PRs is not a current
goal or a prerequisite for this work.

## Placement principles

Choose the home by the natural mathematical or domain meaning of the API and its intended
uses. This includes supplements to existing theories and natural extensions built on them.

| Home | Principle |
| --- | --- |
| `ForMathlib/` | General mathematics expressed through compatible mathematical objects and existing APIs, useful for mathematical development beyond the motivating quantum-information or program-semantics setting. |
| `ForPhyslib/` | Reusable physics or quantum-information content expressed through native domain objects and interfaces. Serving many quantum projects can be the appropriate generality. Current quantum-information additions follow `QuantumInfo/...`. |
| `ForCSlib/` | Shared computer-science foundations, including syntax, computational models, semantics, program equivalences and verification infrastructure, integrated with relevant CSlib abstractions. |
| Owning component | Concrete languages, source conventions, chosen representations, specialized constructions and their bridges at the component's level. They can remain shared across inQWIRE components without belonging in `For*`. |

Apply these principles per capability; one may split into mathematics, domain results and
a component bridge. Explain ambiguous choices where subjects overlap. Mathematical notation,
proof length and consumer counts do not decide placement: a short `simp`, `rw` or `rfl`
proof can provide a useful API. An empty `For*` directory is a valid outcome.

## Foundation development

- **Reuse before extending.** Search the pinned dependencies recursively through relevant
  subject directories and inspect candidate declarations. Reuse suitable objects and APIs.
- **Preserve dependency direction.** Mirror the closest suitable upstream paths and use
  namespaces: `Mathlib/...`, Physlib / `QuantumInfo/...`, or `Cslib/...`.
  `For*` modules never import component implementations. `ForMathlib` imports only Mathlib
  and its own modules. Other areas use their intended dependencies and appropriate
  `ForMathlib` additions; there is no mandatory chain through all three libraries.
- **Record the reasoning once.** In the destination's reuse/placement record, state the
  searched paths and pinned revision, reused API, missing capability or proposed extension,
  intended home, actual or proposed uses, and unresolved choices. Link from this guide's
  examples; keep detailed searches in that record, or the area's README while empty.

The placement records are [Mathlib](../ForMathlib/docs/UpstreamPlacement.md),
[Physlib](../ForPhyslib/docs/UpstreamPlacement.md) and
[CSlib](../ForCSlib/README.md).

## Examples

Developed cases link to their implementations and uses. Retained cases record a
component-level placement decision; hypothetical examples guide future work.

| Example | Placement or possible split | Evidence or next step |
| --- | --- | --- |
| **Developed:** relation-category products, coproducts and two tensors | [Native `RelCat` structures](../ForMathlib/CategoryTheory/Category/RelCat/Products.lean) and [tensor structures](../ForMathlib/CategoryTheory/Category/RelCat/Monoidal.lean) live in `ForMathlib`: they concern arbitrary types and relations. ViCAR retains tensor tags, curried predicates and [representation bridges](../ViCAR/Models/Relations.lean). | [Independent mathematical uses](../Tests/ForMathlib/RelCat.lean) factor the natural-number order through dependent finite ranks and distinguish correlated Boolean relations. [Placement evidence](../ForMathlib/docs/UpstreamPlacement.md#native-relation-category-structures) records reuse and the extension beyond the port. |
| **Developed:** maps of setoids and quotients of their constructions | [Maps and quotient functions](../ForMathlib/Order/Setoid/Map.lean) and [disjoint sums](../ForMathlib/Order/Setoid/Sum.lean) live in `ForMathlib`. ViCAR reuses native product/Pi constructions and retains its object/diagram representations. | [Parity and dependent-family uses](../Tests/ForMathlib/Setoid.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#setoid-maps-and-quotient-constructions). |
| **Developed:** a single pair's exponential universal property | The [shared interface](../ForMathlib/CategoryTheory/Limits/Shapes/Exponential.lean) connects selected products with native representability. ViCAR retains source names and input-order adapters. | [Infinite-type example](../Tests/ForMathlib/Exponential.lean) proves there is no terminal object while constructing the exponential; [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#pair-specific-exponentials). |
| **Developed:** functors modulo natural isomorphism | The [native Cat congruence/quotient](../ForMathlib/CategoryTheory/Category/Cat/NatIso.lean) uses ordinary categories and functors; ViCAR keeps raw adapters. | [Positive and negative functor examples](../Tests/ForMathlib/CatNatIso.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#cat-modulo-natural-isomorphism). |
| **Developed:** generator equations for free-diagram cones | [Native path cones/cocones](../ForMathlib/CategoryTheory/PathCategory/Cones.lean) concern arbitrary quivers and ordinary categories, so live in `ForMathlib`. The [lawless raw-diagram interpretation](../ViCAR/Models/Setoids/PathLimits.lean) and representative choices stay with ViCAR. | [Composite-path examples](../Tests/ForMathlib/Paths.lean); [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#free-path-cones-and-cocones). No program-specific semantics is required. |
| **Developed:** Kronecker finite matrices | [Native matrix tensor](../ForMathlib/CategoryTheory/Monoidal/Mat.lean) and [swap/trace formulas](../ForMathlib/LinearAlgebra/Matrix/Kronecker.lean) concern arbitrary finite index types. ViCAR keeps diagram syntax, registers and scalar policy. | [Independent matrix consumers](../Tests/ForMathlib/Matrix.lean) distinguish action direction and bilinear/Hermitian conventions; [placement evidence](../ForMathlib/docs/UpstreamPlacement.md#kronecker-finite-matrices). |
| **Retained:** raw category/tensor data, lawless-index diagrams and selected concrete representations | The [component interfaces](../ViCAR/docs/Architecture.md#foundation-ownership) retain operations before their laws, semantic relations and source representations. Ordinary categories and congruences have [equivalence bridges](../ViCAR/Classes/Category/Native.lean). | Native Mathlib categories require equality laws; the raw APIs serve a different representation level. Existing native Type/functor/Pi/limit APIs already supply the remaining general interfaces. |
| **Hypothetical example:** representation transport for operators or channels | Linear algebra may fit `ForMathlib`; native quantum results may fit `ForPhyslib`; register-language conventions stay with the component. | Identify a concrete requirement and inspect existing APIs. No new gap is asserted. |
| **Hypothetical example:** compositional preservation of program behavior | Shared transition-system or simulation results may fit `ForCSlib`; a circuit language's interpretation stays with its component. | Establish a useful result fitting existing semantic abstractions. No CSlib addition has been selected. |

As a candidate is developed, replace the provisional account with links to the resulting API,
its placement rationale, representative uses and validation. Record changes of conclusion too.
Keep the catalogue small and add cases when they clarify a real placement decision.
