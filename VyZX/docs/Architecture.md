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

The public `VyZX` facade exposes the implemented library. Test modules live under
`Tests/VyZX`, and actual-output validation programs under `scripts/vyzx`.
[Contracts](Contracts.md) owns conventions; [Source map](SourceMap.md) owns scope.
