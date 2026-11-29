# VyZX source map

Upstream: [inQWIRE/VyZX, 10f8c16741952dbaa2bb7a73e13767945e696b8f](https://github.com/inQWIRE/VyZX/tree/10f8c16741952dbaa2bb7a73e13767945e696b8f).
This fixed tree has 56 Rocq/Coq `.v` files and 19,740 physical source lines.

The implementation covers V1 (syntax and semantic foundations), V2
(structural equations and finite-wire permutations) and V3 (compact duality, scalars
and basis states), V4 (general spider and mixed-color rules), and V5 (gates, SQIR
import and circuit examples), V6 (controlizers, addition and universality), V7
(Euler decomposition and the five completeness-named rules), and V8 (public entries
and joint acceptance). Source folders name maintenance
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

## V3 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `CoreData/CapCup.v`: generalized pair constructors | `CoreData/CapCup.lean` | [Compact duality](Contracts.md#compact-duality) | Pair two same-order contiguous blocks; retain separate reversed-block and adjacent-pair layouts. Source `n_cap` is the state and `n_cup` the effect, opposite its primitive naming. |
| `CoreData/Gadgets.v`: scalar generators, arbitrary constants, scale and zero | `CoreData/ScalarGenerators.lean`, `CoreData/ScalarDecomposition.lean`, `CoreData/Gadgets.lean` | [Scalar graphs](Contracts.md#scalar-graphs) | Archimedean power bounds, arccos and complex polar decomposition replace log/floor. Every result is an ordinary ten-constructor graph, including zero. |
| `CoreData/States.v`: process/state constructors, basis and uniform states | `CoreData/Choi.lean`, `CoreData/States.lean` | [Compact duality](Contracts.md#compact-duality), [basis states](Contracts.md#basis-states) | Boolean-register labels replace natural-number encodings and out-of-range cases. |
| `CoreRules/SwapRules.v`: routing growth, transforms and swap pullthrough | `CoreRules/SwapRules.lean`, `CoreRules/RoutingGrowth.lean`; V2 permutation synthesis, coherence and block naturality | [Structural clients](Contracts.md#structural-clients) | Exact finite-map equations replace source pullback arithmetic and graph-shape identities. Generic naturality covers both spider colors at every phase. |
| `CoreRules/CapCupRules.v`: generalized pair semantics, yanking and bending | `CoreRules/CapCupRules.lean`, `CoreRules/PairSplit.lean`, `CoreRules/PairNaturality.lean`, `CoreRules/StackedPairs.lean`, `CoreRules/NestedPairs.lean`, `CoreRules/PairContractions.lean`; `CoreRules/ChoiJamiolkowski.lean` for yanking | [Compact duality](Contracts.md#compact-duality) | Finite-register contraction replaces flat-index sum arithmetic; normalization and each wire layout remain explicit. Four-map naturality quantifies over independent rectangular diagrams. Direct transpose contractions also cover arbitrary matrices. |
| `CoreRules/ChoiJamiolchosky.v`: reversible process/state conversion and context laws | `CoreData/Vectorization.lean`, `CoreRules/ChoiJamiolkowski.lean` | [Compact duality](Contracts.md#compact-duality) | Reuse Mathlib column vectorization and Kronecker/vector identities through register reindexing. Both roundtrips retain exact amplitudes. |
| `CoreRules/GadgetRules.v`: scalar algebra and relation transport | `CoreRules/GadgetRules.lean`, `CoreRules/GadgetChoi.lean`, `CoreRules/ScalarAutomation.lean` | [Scalar graphs](Contracts.md#scalar-graphs) | General complex scaling laws; cancellation explicitly requires a nonzero scalar. Scalar proof helpers consume proved semantic equations. |
| `CoreRules/StateRules.v`: basis amplitudes, split/merge and extensionality | `CoreRules/StateRules.lean` | [Basis states](Contracts.md#basis-states) | Arbitrary-width basis clients include the unique empty assignment. |
| `CoreRules/SemanticsComp.v`: small-generator matrix computations | `CoreRules/SemanticComputations.lean`; existing `CoreData/Triangle.lean` | [Generator computations](Contracts.md#generator-computations) | Entrywise formulas quantify over real angles; duplicated source facts share one Lean home. |
| `CoreRules/ScalarSemanticsComp.v`: phase-general Hopf, copy and contraction identities | `CoreRules/SemanticComputations.lean` | [Generator computations](Contracts.md#generator-computations) | Exact amplitudes and arbitrary row operands are retained. These source-specific low-arity rules are included in V3. |

## V4 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `CoreRules/ZRules.v`: general green spider rules | `CoreRules/SpiderRules.lean`, `CoreRules/SpiderRulesDerived.lean`, `CoreRules/SpiderRulesCrossing.lean`, `CoreRules/SpiderGeometry.lean`, `CoreRules/SpiderBending.lean`, `CoreRules/SpiderCompact.lean`, `CoreRules/SpiderPush.lean` | [Spider rules](Contracts.md#spider-rules) | General sparse contractions retain positive-connection premises and exact vacuum contributions. One finite-equivalence theorem covers the source's many specific routing absorptions. |
| `CoreRules/XRules.v`: general red spider rules | Same shared rule modules; Hadamard/color-swap bridges | [Spider rules](Contracts.md#spider-rules) | Color exchange and transpose derive the dual families without duplicating scalar reasoning. |
| `CoreRules/ZXRules.v`: mixed copying and π-phase movement | `CoreRules/MixedCopy.lean`, `CoreRules/SpiderStateRepeats.lean` | [Mixed-color rules](Contracts.md#mixed-color-rules) | Arbitrary natural π-multipliers, real target phases and output arities retain source normalization factors, including the vacuum case. |
| `CoreRules/ZXStateRules.v`: basis, NOT, H, uniform and triangle rules | `CoreRules/SpiderStatesBasic.lean`, `CoreRules/SpiderStatesDuality.lean`, `CoreRules/SpiderStatesAdvanced.lean`, `CoreRules/SpiderStateRepeats.lean` | [Mixed-color rules](Contracts.md#mixed-color-rules) | Boolean registers replace flat natural-bit encodings. Repeated merge and permutation contracts are universal in width and basis labels. |
| `DiagramRules/Bialgebra.v`: bialgebra and general Hopf families | `DiagramRules/Bialgebra.lean`, `DiagramRules/BialgebraHopf.lean`; `CoreRules/MixedMatrices.lean` | [Mixed-color rules](Contracts.md#mixed-color-rules) | Actual source graphs retain √2 and 1/√2 factors. Vertical Hopf keeps arbitrary bypass blocks; repeated contractions keep the 1/2 factor per pair of shared wires. |
| `Examples/ZFusion.v`: general source fusion client | `Examples/ZFusion.lean` | [Spider rules](Contracts.md#spider-rules) | A genuine client of positive-width fusion, with all external widths allowed to vanish. |

## V5 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `Gates/GateDefinitions.v`: phase, Pauli, source H and controlled-NOT graphs | `Gates/GateDefinitions.lean` | [Gate graphs](Contracts.md#gate-graphs) | Literal source CNOT orientations/R forms remain base graphs; normalization explicitly adds the derived √2 scalar. |
| `Gates/GateRules.v`: gate matrix bridges, directions and basis rules | `Gates/GateRules.lean`, `Gates/GateIdentities.lean` | [Gate graphs](Contracts.md#gate-graphs) | Raw CNOT is `1/√2` times the unitary; source ZXZ H is `exp(iπ/4)` times the standard box. Exact and specified-factor relations remain distinct. |
| `Gates/Gates.v`: public gate entry | `Gates.lean` | [Gate graphs](Contracts.md#gate-graphs) | Lean public facade re-exports the owning modules. |
| `Ingest/ZXPad.v`: rectangular padding and composition laws | `Ingest/Padding.lean`; existing `CoreRules/Structure.lean` | [SQIR import](Contracts.md#sqir-import) | Explicit finite-register transports replace flat-index dimension arithmetic. |
| `Ingest/Ingest.v`: arbitrary coordinates, CNOT routing, gates, circuits and operand lists | `Ingest/Placement.lean`, `Ingest/Circuit.lean`, `Ingest/Operands.lean` | [SQIR import](Contracts.md#sqir-import) | Verified finite permutations replace min/max/subtraction routing. Actual `SQIR.Circuit` is reused. Invalid raw operands return `none`, replacing the source identity fallback. |
| `Ingest/SQIRIngest.v`: SQIR-facing entry | `Ingest.lean`, `Ingest/Circuit.lean` | [SQIR import](Contracts.md#sqir-import) | The source aggregate is replaced by the public facade and native SQIR matrix bridge. |
| `Examples/Bell.v`: Bell resource and first teleportation construction | `Examples/Bell.lean`, `Examples/FiniteSemantics.lean` | [Source examples](Contracts.md#source-examples) | Actual source graphs; teleportation is proved for all natural outcome labels. |
| `Examples/Teleportation.v`: Bell effect, contextual yanking and second teleportation | `Examples/Teleportation.lean` | [Source examples](Contracts.md#source-examples) | Arbitrary rectangular yanking and a stronger all-natural-label theorem include the source Boolean cases. |
| `Examples/ThreeCNOTs.v`: raw and normalized triple-CNOT swap | `Examples/ThreeCNOTs.lean` | [Source examples](Contracts.md#source-examples) | Raw amplitude `1/(2√2)` is explicit; separately normalized gates implement exact swap. |
| `Quarantine.v`: sixteen provisional helper declarations | `CoreRules/RepeatRules.lean`; existing `CoreRules/Wires.lean`, `CoreRules/SwapRules.lean`, `CoreRules/CapCupRules.lean`, `CoreRules/SpiderRules.lean` | [Structural clients](Contracts.md#structural-clients), [spider rules](Contracts.md#spider-rules) | Repetition bridges/composition and H pullthrough have maintained rule homes. Compact, swap and integer-period helpers reuse stronger general APIs; no new quarantine module. |

## V6 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `CoreData/Controlizer.v`: controlled states, scalar seeds, recursive construction and controlled sums | `CoreData/Controlizer.lean`; `CoreData/AdditionControl.lean` for controlled sums | [Controlizers](Contracts.md#controlizers), [addition](Contracts.md#addition-and-universality) | Empty, wire, cup/cap and swap use simpler semantically checked seed adapters; box/X/half/two retain the source graph constructions. Controlled sums use a derived splitter and routed register merge. |
| `CoreRules/ControlizerRules.v`: seed equations, recursive correctness and controlled-sum branches | `CoreRules/ControlizerContracts.lean`, `CoreRules/ControlizerSeeds.lean`, `CoreRules/ControlizerComposition.lean`, `CoreRules/ControlizerTransport.lean`, `CoreRules/ControlizerBase.lean`, `CoreRules/ControlizerRecursive.lean`, `CoreRules/ControlizerTransforms.lean`, `CoreRules/ControlizerRules.lean`; `CoreRules/AdditionControlRules.lean` for the source's controlled-sum tail | [Controlizers](Contracts.md#controlizers), [addition](Contracts.md#addition-and-universality) | Boolean register columns replace source flat-index arithmetic. The inverse-normalized source process contract is explicitly equivalent to the Choi-column contract. Controlled sums retain the uniform zero column and add only the one column. |
| `CoreData/Addition.v`: diagram sums and matrix constructions | `CoreData/Addition.lean`; explicit reuse of `CoreData/AdditionControl.lean` | [Addition and universality](Contracts.md#addition-and-universality) | The independently constructed controlled sum avoids an addition primitive or cyclic dependence on matrix universality. Both matrix construction families are retained. |
| `CoreRules/AdditionRules.v`: exact sums, matrix construction correctness and state decompositions | `CoreRules/AdditionRules.lean`, `CoreRules/AdditionDecompositions.lean`, `DiagramRules/Universality.lean`; reuse of `CoreRules/AdditionControlRules.lean` | [Addition and universality](Contracts.md#addition-and-universality) | Exact matrix addition includes empty and singleton sums. Vector/matrix representation proofs and the source state/spider decompositions use the maintained algebra interfaces. |
| `DiagramRules/Universality.v`: arbitrary vectors and both arbitrary-matrix constructions | `DiagramRules/Universality.lean` | [Addition and universality](Contracts.md#addition-and-universality) | Unconditional exact representability includes zero, nonunitary and rectangular operators. Exact-real scalar synthesis is mathematical and noncomputable. |

## V7 responsibilities

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `DiagramRules/Euler.v`: general unitary helpers, 2×2 decomposition and color-exchanged Euler words | `CoreData/EulerDecomposition.lean`, `DiagramRules/Euler.lean`; pinned Mathlib unitary, determinant and inverse APIs below | [Euler decomposition](Contracts.md#euler-decomposition) | Determinant-phase normalization, complex argument and arccos produce a total construction, including diagonal and antidiagonal cases. Exact global phase is retained as a derived scalar graph. |
| `DiagramRules/CompletenessComp.v`: nine C/N calculation helpers | `DiagramRules/CompletenessComputations.lean`, `DiagramRules/CompletenessCComputations.lean`, `DiagramRules/CompletenessNComputations.lean`, `DiagramRules/CompletenessCHelpers.lean`; actual graphs in `DiagramRules/CompletenessData.lean` | [Named completeness rules](Contracts.md#named-completeness-rules) | Sparse entry formulas retain all source angles and normalizations. C's addition helpers use the actual graph addition interface. |
| `DiagramRules/Completeness.v`: SUP, E, C, BW and N | `DiagramRules/CompletenessBasic.lean`, `DiagramRules/CompletenessC.lean`, `DiagramRules/CompletenessN.lean`, `DiagramRules/Completeness.lean`; shared graph definitions and calculation helpers | [Named completeness rules](Contracts.md#named-completeness-rules) | Five semantic graph equations retain their source premises and specified factors. No independent inductive derivation system or general completeness metatheorem is asserted. |

Euler's arbitrary-width inverse and determinant helpers reuse
`Matrix.mem_unitaryGroup_iff'`, `Matrix.det_of_mem_unitary`,
`CStarRing.norm_of_mem_unitary`, `Matrix.inv_eq_left_inv` and
`Matrix.det_ne_zero_of_left_inverse` from the pinned Mathlib unitary-group,
C*-algebra and nonsingular-inverse modules. The local matrix argument specializes
these foundations to the 2×2 graph client.

## V8 public entries

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `CoreData/CoreData.v`: public data entry | `CoreData.lean` | [Architecture](Architecture.md) | Public Lean imports expose maintained concrete data modules. |
| `CoreRules/CoreRules.v`: public core-rule entry | `CoreRules.lean` | [Architecture](Architecture.md) | Public Lean imports expose maintained core contracts and proved rule families. |
| `DiagramRules/DiagramRules.v`: public diagram-rule entry | `DiagramRules.lean` | [Architecture](Architecture.md) | Public Lean imports expose universality, Euler and the named rules as well as bialgebra. |

These rows account for all 56 pinned `.v` source paths, including aggregate entries.
Shared implementations and upstream reuse are explicit; this is a responsibility
ledger rather than a claim of identical declaration counts or cross-language proof.

IDE visualization, separate ViCAR/TensorRocq projects, an e-graph engine and a
PyZX-scale optimizer are separate scopes. A proof of the five completeness-named
rules is not itself the metatheorem that all semantically equal diagrams are
interderivable in a specified rule system.
