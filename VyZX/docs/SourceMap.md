# VyZX source map

Upstream: [inQWIRE/VyZX, 10f8c16741952dbaa2bb7a73e13767945e696b8f](https://github.com/inQWIRE/VyZX/tree/10f8c16741952dbaa2bb7a73e13767945e696b8f).
This fixed tree has 56 Rocq/Coq `.v` files and 19,740 physical source lines.

Current implementation work covers V1 (syntax and semantic foundations) and V2
(structural equations and finite-wire permutations). Source folders name maintenance
responsibility; their Coq aggregate-import graph is not copied into Lean. This map
records semantic responsibility, not a machine-checked translation between languages.
[Contracts](Contracts.md) owns representation and guarantee details.

## V1 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `CoreData/QlibTemp.v`: finite basis/matrix helper facts | `SQIR.Syntax.RegisterSplit`, pinned Mathlib matrix/finite-sum APIs; `CoreData/Tensor.lean`, `CoreData/SpiderSemantics.lean` | [Matrices](Contracts.md#graphs-and-matrices) | Finite-index matrices have no out-of-range cells; source well-formedness wrappers disappear. Arithmetic search helpers are reused, not recreated. |
| `CoreData/SemanticCore.v`: sparse and Dirac spider semantics | `CoreData/SemanticCore.lean`, `CoreData/SpiderSemantics.lean`, `CoreData/XSpiderSemantics.lean` | [Matrices](Contracts.md#graphs-and-matrices) | Boolean register labels; explicit sparse/rank-two/Dirac equality, including coincident nullary contributions. |
| `CoreData/ZXCore.v`: graph syntax, semantic operations, tensor powers and triangle | `CoreData/ZXCore.lean`, `CoreData/Hadamards.lean`, `CoreData/HadamardGenerators.lean`, `CoreData/SpiderSemantics.lean`, `CoreData/Triangle.lean` | [Matrices](Contracts.md#graphs-and-matrices) | Source ten-constructor syntax; exact normalized H powers. Triangle is a derived basic graph, not a new primitive. |
| `CoreData/Proportional.v`: relations, context transport and witness quotient | `CoreData/Proportional.lean`, `CoreData/Transformations.lean`, `CoreRules/Equivalence.lean` | [Relations](Contracts.md#three-distinct-relations) | Chosen nonzero denominator coordinate replaces `last_nonzero`; same witness guarantee, not pointwise equality on unrelated matrix pairs. Setoid helpers are replaced by Lean relation/context APIs. |
| `CoreData/StrongInduction.v`: strong natural induction and predecessor monotonicity | Pinned Mathlib/Lean `Nat.strong_induction_on`, `Nat.pred_le_pred` | [Reuse](Contracts.md#trust-and-current-boundaries) | Standard upstream facts replace the Coq-local utility/tactic. |
| `CoreData/Stacks.v`: associator and inverse associator | `CoreRules/Associators.lean`, `CoreData/Transport.lean`, `ZX.wires` | [Structural clients](Contracts.md#structural-clients) | Both source convenience graphs are explicitly represented by transported identity wires; stack-association equations are proved in Structure. |
| `DiagramRules/Soundness.v`: semantic proportionality witness | `ZX.soundness`, `ZX.proportionalWitness` in `CoreData/Proportional.lean` | [Relations](Contracts.md#three-distinct-relations) | This source result unfolds a semantic relation; it is not soundness of a separate inductive derivation system. |

## V2 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `CoreData/Swaps.v`: wire moves and swaps | `Permutations/Routing.lean`, `Permutations/Factors.lean`, `Permutations/Embedding.lean`, `Permutations/SynthesisCore.lean`, `Permutations/Synthesis.lean` | [Structural clients](Contracts.md#structural-clients) | Bounded indices and verified swap words replace total natural-number permutation functions. |
| `CoreRules/CastRules.v`: width transports and compatibility | `CoreData/Transport.lean`, `CoreRules/Structure.lean`, `CoreRules/Equivalence.lean` | [Structural clients](Contracts.md#structural-clients) | Transports explicitly reindex Boolean-basis matrices; proof irrelevance absorbs proof-argument distinctions. |
| `CoreRules/ComposeRules.v`: sequential associativity and identities | `CoreRules/Structure.lean` | [Structural clients](Contracts.md#structural-clients) | Exact matrix equations; sequential order retained. |
| `CoreRules/StackRules.v`: stack association, vacuum and repeat equations | `CoreRules/Structure.lean`, `CoreData/StackSemantics.lean` | [Structural clients](Contracts.md#structural-clients) | Matrix transport across `Nat.add_assoc` is explicit. |
| `CoreRules/StackComposeRules.v`: interchange and disjoint blocks | `CoreData/Tensor.lean`, `CoreRules/Structure.lean` | [Structural clients](Contracts.md#structural-clients) | General rectangular matrix tensor laws. |
| `CoreRules/SpiderInduction.v`: six grow/wrap lemmas | `CoreRules/SpiderInduction.lean` | [Structural clients](Contracts.md#structural-clients) | General Boolean-basis sum-collapse proofs replace source flat-index arithmetic. |
| `CoreRules/WireRules.v`: wires, zero spiders, cup/cap, yanking and loop | `CoreRules/Wires.lean`, `CoreRules/Structure.lean`, `CoreData/StackSemantics.lean` | [Structural clients](Contracts.md#structural-clients) | Exact amplitudes retained; general cup/cap families beyond these initial identities belong to V3. |
| `CoreRules/CoreAutomation.v`: cleanup/cast/transform proof support | `CoreRules/Automation.lean`, semantic-transform and transport lemmas | [Structural clients](Contracts.md#structural-clients) | Lean proof-producing macros and rewrite interfaces replace Ltac; no external equality oracle. |
| `Permutations/ZXperm.v`: permutation diagrams and construction | `Permutations/Extraction.lean`, `Permutations/Boundary.lean`, `Permutations/SynthesisCore.lean`, `Permutations/CertifiedSynthesis.lean` | [Structural clients](Contracts.md#structural-clients) | An indexed structural certificate exposes only genuine permutation diagrams; PermutationWitness retains arithmetic equality between differently written input/output widths. |
| `Permutations/ZXpermSemantics.v`: extraction and matrix interpretation | `Permutations/Matrix.lean`, `Permutations/Extraction.lean`, `Permutations/Boundary.lean`, `Permutations/Synthesis.lean` | [Structural clients](Contracts.md#structural-clients) | Forward renaming convention is the inverse of source pullback extraction. |
| `Permutations/ZXpermFacts.v`: inverse/composition/block/naturality families | `Permutations/Matrix.lean`, `Permutations/Extraction.lean`, `Permutations/Boundary.lean`, `Permutations/Synthesis.lean`, `Permutations/Blocks.lean`, `Permutations/Coherence.lean`, `Permutations/Faithfulness.lean` | [Structural clients](Contracts.md#structural-clients) | Generic finite-equivalence algebra absorbs source helper families. Applicable boundaries and source-specific convenience wrappers remain explicit. |
| `Permutations/ZXpermAutomation.v`: certified permutation reasoning | `Permutations/Extraction.lean`, `CoreRules/Automation.lean` | [Structural clients](Contracts.md#structural-clients) | Finite permutation computation is reflected through proved matrix semantics. |

## Later packages

V3 covers the remaining `CoreData/CapCup.v`, `Gadgets.v`, `States.v` and corresponding
cup/cap, scalar, state and Choi rules. V4 covers remaining general spider/mixed-color
and bialgebra rules. V5 covers gates, SQIR ingestion and source application examples.
V6 covers controlizers, addition and arbitrary-matrix universality. V7 covers Euler
and the five named rules in `Completeness.v`; V8 completes aggregate/source/client
review. These packages are not covered by current V1/V2 status.

IDE visualization, separate ViCAR/TensorRocq projects, an e-graph engine and a
PyZX-scale optimizer are separate scopes. A proof of the five completeness-named
rules is not itself the metatheorem that all semantically equal diagrams are
interderivable in a specified rule system.
