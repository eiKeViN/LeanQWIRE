# ZX implementation architecture

`CoreData/Tensor` reuses SQIR Boolean registers and the existing split equivalence.
It gives rectangular matrix tensor algebra independently of graph syntax.
`Hadamards`, `SemanticCore` and `HadamardGenerators` build exact generator semantics.
`ZXCore` interprets the source graph grammar and relates semantic transformations.
`SpiderSemantics` and `Triangle` provide alternate basis views and derived graphs.

`CoreData/Proportional` states matrix relations and extracts scalar witnesses.
`CoreRules/Structure` adds typed transports and compositional graph clients;
`Equivalence` connects these transports to the semantic relations. Internal imports
use concrete leaves, keeping the mathematical basis usable without high-level rules.

`Permutations/Factors` factors finite permutations into executable swap words.
`Embedding` and `SynthesisCore` lower these words to ordinary basic ZX graphs;
`Synthesis` proves their actual matrix action. `Extraction` independently describes
structural permutation graphs and extracts their wire action. Coherence/naturality
and proof-generating automation build on these bridges.

`CoreData/ScalarGenerators` proves the small scalar graphs independently of
arbitrary scalar synthesis. `ScalarDecomposition` contains the exact complex
factorization; `Gadgets` combines them and derives scale/zero. This split lets
basis states use explicit normalization without importing all scalar rule clients.

`CoreData/CapCup` constructs the three compact layouts through verified wire
synthesis. `Choi` defines actual bending graphs. `Vectorization` reuses Mathlib's
matrix vectorization and Kronecker identity; `CoreRules/ChoiJamiolkowski` bridges
those operations to graph semantics. Compact contraction, scalar algebra, basis
extensionality and small-generator computations have separate rule modules.

`SpiderRules` proves sparse contractions; `SpiderRulesDerived` and
`SpiderRulesCrossing` expose typed graph clients. Routing and compact geometry live
in `SpiderGeometry`, `SpiderBending`, `SpiderCompact` and `SpiderPush` so applications
can use general boundary operations independently of phase-copying proofs.
`MixedMatrices`, `MixedCopy` and `DiagramRules/Bialgebra*` retain scalar-sensitive
mixed-color rules. `SpiderStateRepeats` supplies repeated-state entries independently
of those copy rules; basis/NOT/H and advanced state clients build on that interface.

`Gates` retains source graph definitions, exact matrix bridges and scalar-sensitive
identities. `Ingest/Padding` handles contiguous blocks; `Placement` routes finite
coordinates around a local graph; `Circuit` folds actual SQIR sequences and proves
normalized/raw semantics; `Operands` supplies the checked source-style list boundary.
`Examples/Bell`, `Teleportation` and `ThreeCNOTs` are actual downstream graph clients.
`RepeatRules` gives the former provisional repetition and H-context helpers a formal home.

`Controlizer` constructs the recursive control graphs. `ControlizerContracts`
exposes the two matrix columns; finite seeds and generic composition/stack
contractions are proved separately before `ControlizerRules` closes recursion.
`ControlizerTransport` handles casts, exact-process congruence and output routing;
`ControlizerBase` and `ControlizerRecursive` separate primitive adapters from the
arity and grammar inductions.
`AdditionControl` supplies its own base-language splitter and register merge;
`AdditionControlRules` proves both branches without importing matrix universality.
`Addition` builds normalized graph addition and both matrix constructors, with
exact algebra in `AdditionRules` and source state decompositions in
`AdditionDecompositions`. `DiagramRules/Universality` closes their unconditional
representation theorems.

`EulerDecomposition` contains the 2×2 complex-matrix argument, using the pinned
Mathlib determinant, unitary, argument and trigonometric APIs. This specialized
bridge serves ZX clients in the owning component. `DiagramRules/Euler` connects
the chosen angles to actual graph words. `CompletenessData` defines the source
graphs independently of their sparse calculations; `CompletenessComputations`,
`CompletenessCComputations` and `CompletenessNComputations` expose the sparse
stages, while `CompletenessCHelpers` connects the C stages to graph addition.
`Completeness` collects the five named equations.

The public `VyZX` facade exposes the implemented library. Test modules live under
`Tests/VyZX`, and actual-output validation programs under `scripts/vyzx`.
[Contracts](Contracts.md) owns conventions; [Source map](SourceMap.md) owns scope.
