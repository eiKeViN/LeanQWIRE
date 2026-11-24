# VQO implementation contracts and source correspondence

Reference: [inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).
The initial implementation covers OQASM, arithmetic, the imperative front end, oracle examples
and the PQASM extension. Source correspondence
tracks mathematical and executable responsibilities; auxiliary Coq proof scripts are not APIs.

## Source groups

| Source responsibility | Lean home | Implemented contract |
| --- | --- | --- |
| `BasicUtility.v`, `MathSpec.v` used by this milestone | Existing Mathlib, SQIR and `OQASM/Phase`, `FourierArithmetic` | Finite words, modular arithmetic, updates and exact dyadic phases; existing foundations are reused. |
| `OQASM.v` | `OQASM/{State,Syntax,Semantics,Typing,TypeCheck,Layout}` | Every source instruction, independent executable symbolic evaluation, finite register schema, source modes, bounded operands and bijective layouts. Executable mode inference is sound and complete for `Typed`. |
| `OQASMProof.v` type/state results | `OQASM/{ModePreservation,Inverse,FourierSemantics,FourierArithmetic,InvariantPreservation}` | Mode preservation, constructive Fourier-consistency closure under SR/SRR, complete source inverse, phase interpretation and explicit precision bounds. |
| `OQASMProof.v` compilation | `OQASM/{Compiler,Acceptance,Soundness,Series,QFTSoundness,Correctness}` | Executable actual U3/CNOT lists; total compilation of typed/well-formed expressions; exact source-to-native vector equality including phases, spectators, coherent controls and changing layouts. Arbitrary physical-subregister laws reuse `SQIR/UnitaryOps/NativeSubregister`. |
| `CLArith.v` | `CLArith/*`, `OQASM/{Reversible,ReversibleNative}` | Real Boolean gate constructions, word arithmetic, classical oracle adapters, and equality of the actual OQASM compiler's full operator with the existing reversible compiler. Detailed guarantee levels follow below. |
| `ExtrOQASM.v` | `Extraction`, existing `SQIR.Shor.SymbolicNative`, `OQIMP/Native`, `OracleExample/Compilation` and `scripts/vqo/` | Rational coefficients of π, actual U3/CNOT reification and checked imperative/example entry points. The existing exact OQASM compiler replaces the source alternate-gate-set adapter; the primitive gate-equivalence/freshness responsibilities are reused. |
| `RZArith.v` | `RZArith/*` | Genuine Fourier arithmetic, universal main-word and modular contracts, checked literal late constructions and explicit source defects. See the guarantee table below and [source conventions](FourierArithmetic.md). |
| `OQIMP.v` | `OQIMP/*` | Source syntax, types, histories, execution, partial evaluation, both compiler flags and whole-program/native entry points; explicit literal-source and executable-refinement boundaries. Detailed guarantees follow below. |
| `OracleExample.v` | `OracleExample/*` | Source constant initialization, ChaCha core/collision, Taylor/power and division recipes, compile adapters and independent actual-output checks. Source invalid entry points remain observable; no universal cryptographic/analytic correctness claim. |
| `Testing.v`, `ArithTesting.v` | `Tests/VQO/*` and `scripts/vqo/` | Semantic, word-conversion, inversion, arithmetic and actual-native test responsibilities use deterministic regressions and independent fixtures. Coq QuickChick generator/shrinker machinery is adapted rather than copied. Source conjectures remain distinct from universal theorems. |
| `PQASM.v` | `PQASM/*`, `OQASM/{Domain,Hadamard}` | Literal syntax, inverse, evaluation, extended source typing, invariant preservation, complete mode inference, exact actual-native compilation and all three source constructions. See [PQASM](PQASM.md) for source-rule and execution-domain boundaries. |

`Estimate.v` is not in the pinned `_CoqProject` default build and is not included in this milestone.
Generated OCaml and QASM files in `experiments/` are outputs, rather than additional proof libraries.

## OQASM state and execution

`Pos sizes = Σ x : Fin r, Fin (sizes x)` identifies each logical bit. `Phase k` is the residue ring
`ZMod (2^k)`, measured in full turns. `Val.nor bit phase` and `Val.phi phase relative` retain scalar
phases explicitly. `State.denote` is the independently defined product of the actual local complex
amplitudes, indexed through a finite logical-to-physical equivalence.

The source evaluator contains no native compiler or matrix execution. RZ/RRZ update exact phase
residues; QFT/RQFT act on binary suffix phases; shifts/reversal permute source values. A Phi
register's `FourierConsistent` invariant exhibits an actual Boolean word whose suffix fractions
produce every relative phase, including the Hadamard tail. It is not an assumed implementation
correctness predicate.

`Typed.eval_invariant` proves mode and Fourier consistency for the actual symbolic evaluator.
`Typed.eval_inverse` proves `e.inverse.eval (e.eval s) = s`, retaining every complete symbolic value.
The SR/SRR case constructs the updated finite Boolean word using BitVec addition/subtraction,
including wraparound.

## Native compiler and final theorem

`Compiler.compile L e : Option (Compiled sizes)` generates ordinary executable rational-angle
U3/CNOT instructions and returns `layoutOut`. It validates prefix lengths, control freshness
of the emitted circuit and exact layout neutrality. QFT uses the existing **unreversed** Fourier
core on the selected prefix and actual H gates on the remaining coordinates. RQFT emits its
actual adjoint. Shifts/reversal emit no physical gates and change the layout; later operands use
that changed placement.

`Typed.compile_exists` proves that every typed, well-formed expression passes these checks.
`Typed.compile` is the total proof-indexed interface: it retrieves data from this same ordinary
executable compiler. It does not choose an unspecified implementation.

For `Typed sizes env e final`, source well-formedness, `e.Precise k`,
`env.WellFormed k sizes` and `State.Invariant env s`, `Typed.compile_sound` proves

\[
\operatorname{matrix}(\operatorname{compile}(e,L))\,
  \operatorname{denote}(L,s)
=\operatorname{denote}(L_{\mathrm{out}},\operatorname{eval}(e,s)).
\]

The equation is exact complex-vector equality. It includes scalar phases and spectators;
sequential and controlled cases derive intermediate invariants and body correctness internally.
No premise assumes a correct quantum implementation or correct intermediate execution.

### Precision and source-rule adaptations

- `Precise` retains the conservative source bounds: rotation index `q<k`, series `q+1<k`,
  and QFT prefix `b<k`. Existing Phi modes additionally satisfy `b≤sizes x` and `b<k`
  through `ModeEnv.WellFormed`. The latter condition applies even to untouched Phi spectators;
  the source's general compiler theorem did not require that global spectator precision bound.
  The closed finite-precision theorem therefore has an explicit conservative input restriction;
  primitive skip/layout/rotation bridges have their individually stated broader domains.
- `Neutral` is exact finite-permutation neutrality. It accepts safe bodies beyond the original
  syntactic shift-stack check. Typed controls still require a fresh normal-mode control and a
  body that returns to the same mode environment.
- Intrinsic coordinates replace unbounded source operands. Empty skip needs no dummy wire;
  zero-width identities and total natural-number edge behavior are explicit extensions.
- This is a Lean counterpart with source-reviewed contracts, not a machine-checked Coq-to-Lean
  equivalence theorem or an assertion of identical helper declarations and emitted gate lists.

## Classical arithmetic contracts

`CLArith.read word input` uses the existing little-endian BitVec interpretation. `AdderLayout`
supplies a carry and arbitrary wire views for addend/target; its `Valid` condition proves distinct
coordinates. All real circuit instructions come from the existing X/CNOT/control/SWAP syntax.
There are no arbitrary permutation instructions used to implement arithmetic.

| Capability / public endpoints | General proved arithmetic behavior | Other guarantees and tested scope |
| --- | --- | --- |
| `init_v`, `negator0`, `adder01`, `constantAdder` | Bounded word initialization/complement; carry-in addition modulo `2^n`; constant addition with full constant-workword restoration. | Arbitrary placements, spectators, carries, overflow, oversized constants and zero width; exact native bridges. |
| `controlledAdder`, `one_cl_cu_adder` | Actual branch-dependent addition, with fresh control retained and clean constant workspace where required. | Both branches and dirty spectators; native bridges. |
| `subtractor01`, `comparator01` | Modular subtraction with zero carry; dirty-flag XOR of **addend > target**. | Complete word/carry frames. Source strict polarity is implemented by explicitly complementing the reused `≤` comparator. |
| `modadder21` | Target becomes `(A+B)%M`, with read-only addend/modulus and both flags restored. Requires reduced operands, clean flags, and `2*M≤2^n`. | Exact emitted native list and conservative resource bound. |
| `doubler1`, `moddoubler01` | Cyclic left rotation; integer doubling when the high bit is zero. Modular doubling returns `(2*x)%M` and retains flag `M≤2*x`, with source capacity/clean-flag premises. | Complete modulus/carry/spectator frame, actual native instructions and resource bounds. |
| `modsummerPrefix`, `modmult_half` | Prefix accumulates `(y+C*(x%2^k))%M`; full clean accumulation returns `(y+C*x)%M`, preserving `x`, with arbitrary reduced initial `y` and **no coprimality requirement on C**. | Complete prepared modulus/constant/flag cleanup, padding and spectators; loaded-modulus view, exact native and resource contracts. |
| `modmultInPlace`, `modmult` | Clean multiplication for unit `C mod M`. Source `modmult` clears its input and transfers `(C*x)%M` to the separate output word; in-place form is a separate API. | Entire allocated workspace/spectator result and exact native/resource contracts. |
| `adder_i`, `cl_nat_mult`, `cl_full_mult` | Shifted-adder suffix addition is proved. Whole natural product arithmetic is independently checked on finite operands; no universal whole-product value theorem is claimed. | General layout validity, input preservation, non-target frames, exact native basis bridges and quadratic native bounds. |
| `cl_flt_mult` | General weighted, finitely truncated source contribution sum is proved; this is not silently replaced by ideal real-number multiplication. | Source repeated `cut_n` after halving is preserved, including oversized constants. |
| `cl_full_mult_out_place`, `clf_full_mult`, `cl_nat_con_add_mult` | Actual source-family copy/shift/uncompute/benchmark constructions; arithmetic behavior checked independently for finite operands. | Gate-validity/native bridges; cleanup is independently checked for the tested separate clean workword layouts. The benchmark requires the swapped-input layout to be valid too. |
| `divisionStage`, `cl_div_mod` | Stage subtraction decision and scratch restoration; **general remainder** `input % M` for all natural widths/moduli from stated clean workspace/quotient premises. | General non-result frame and native bridges. The full quotient is checked independently; no universal quotient value theorem is claimed. `M=0` yields zero quotient and unchanged remainder. |
| `cl_moder`, `cl_div` | General compute/copy/uncompute bit-XOR output and full non-output restoration under global fresh/injective output conditions; general copied-remainder arithmetic follows. | Dirty-output XOR checked independently. Quotient arithmetic remains independently tested. Structural `.Valid` alone is not a numeric or cleanup specification. |

The source's late general-product, division and benchmark endpoints were definitions/property
tests, not universal proved theorems. The Lean contracts above preserve that distinction and
add universal remainder and cleanup results where stated. Exact native-to-Boolean-evaluation
bridges alone are not presented as proofs of a numerical multiplication or quotient formula.

### Physical arithmetic adaptations

- Modular multiplication/accumulation use the existing Shor weighted-residue additions with
  actual preparation and cleanup. This replaces the old mutable doubling/history algorithm.
  The clean prefix theorem has explicit output semantics; it does not reproduce the old
  `modsummer` intermediate mutated-input/history state contract.
- The standalone clean modular implementation uses `4*n+8` wires and padded `n+2` arithmetic
  working words, rather than the source's `4*n+1` layout. `ModularMultiplyLayout` maps every
  data and scratch wire injectively into a caller's register. Inverses use the proved existing
  Euclidean computation rather than an unchecked supplied inverse parameter.
- Constant addition may use an explicitly prepared clean workword. Allocation and gate counts
  are those of the actual construction; source benchmark counts are not reused.
- Source compiler embedding is explicit: `OQASM.Reversible.ofCircuit` produces X/CU/sequence
  source syntax. `ReversibleNative.compile_matrix` proves that its **actual OQASM-compiled**
  operator equals the already verified reversible backend on all basis vectors and therefore
  on arbitrary amplitudes and coherent contexts.
- Gate and qubit bounds describe exact constructed circuits and conservative costs. Hardware
  optimization remains outside this initial implementation stage.

## Fourier arithmetic contracts

The [Fourier source guide](FourierArithmetic.md) records word conventions, responsibility groups,
finite-schema adaptations and literal source issues. `Raw.Expr.check` returns a certificate of
checked elaboration, structural well-formedness and source typing. `Raw.Checked.compile_sound`
uses the existing exact native compiler theorem; acceptance itself supplies no numeric formula.

| Capability | General proved arithmetic behavior | Additional evidence and boundaries |
| --- | --- | --- |
| `rz_adder'`, `rz_sub'`, full loops and normal wrappers | Partial low-constant-bit addition/subtraction, full modular word addition/subtraction, and exact inverse behavior. Complete symbolic states retain every local phase and spectator. | Generic typing, bounds, precision and native arithmetic corollaries; explicit raw-to-bounded correspondence. Constants above the word size are cut. |
| `rz_full_adder`, `rz_full_sub` and normal wrappers | Variable little-endian controls add/subtract their finite word into the big-endian Phi target; normal wrappers expose little-endian arithmetic. Complete controls and spectators survive. | Control/target separation and source bounds are explicit; structural and native contracts are separate from numeric evaluation. |
| `qft_cu`, `qft_acu`, `rz_compare` | Dirty-flag XOR of the high bit or its complement; compare restores the Fourier word. Signed `A<M` interpretation has the explicit half-word and `A<2*M` restrictions. | Equality and dirty-flag cases checked in actual native circuits. An unrestricted unsigned comparator is not claimed. |
| `mod_adder` | Reduced sum `(A+B)%M`, clean flag restored, all phases and spectators retained. Requires reduced inputs and `M<2^(width-1)`. | Actual SR/QFT/RQFT construction, general typing/precision/native bridge; modulus-one extension is allowed where the theorem's premises hold. |
| `rz_modmult'`, `rz_modmult_half` | Every prefix accumulates `(B+A*(X%2^n))%M`; full half-multiplier gives `(B+A*X)%M` with arbitrary reduced initial `B`. | No coprimality or reduced-constant condition; clean flag, endian placement and headroom remain explicit. |
| `rz_modmult_full` | From reduced `X` and zero second word, transfers `(A*X)%M` to the second word and clears the original input, given `A*Ainv%M=1`. | Complete-state equality and source inverse proof with genuine typing/precision/invariant premises; no intermediate arithmetic-correctness premise. |
| Alternative modular construction | Literal controlled alternative and half/full source loops are retained. | Independent native finite checks; no universal alternative numeric theorem is claimed. |
| Natural products and benchmarks | Literal source loops and wrappers are implemented. | Actual native product/dirty-accumulator/benchmark arithmetic independently checked on finite operands. No universal whole-product value theorem is claimed. |
| Fixed-point products | Literal source truncation, reversal, scratch and cleanup sequences are retained. | `flt_mult` has an invalid normal-entry mode sequence. `flt_full_mult` has a tested input-reversal/cleanup discrepancy; no ideal fixed-point or complete symbolic workspace-restoration theorem is claimed. |
| Remainder/division | Literal stage, oracle and divmod constructions, with checked bounds/modes. | Signed-payload divmod is independently tested. `rz_moder` rejects Phi copy controls; `rz_div` has a concrete accepted-but-wrong quotient counterexample. No general Fourier quotient/remainder formula is claimed. |
| Approximate add/sub/divmod | Literal partial-QFT, retained-prefix, shift and SWAP constructions. | Independent finite prefix-arithmetic checks and rejected bad swap/allocation schemas. No analytic error bound or universal approximate-division arithmetic theorem is claimed. |

`Correspondence` and `ModularCorrespondence` connect the literal raw recipes used by extraction
to the bounded constructors used by the main arithmetic proofs. Sequencing association is
handled explicitly. This is a checked connection between the Lean representations; the overall
Coq-to-Lean correspondence remains source-reviewed, rather than machine-translated.

## Imperative compilation and examples

The [imperative source guide](ImperativeCompilation.md) owns detailed responsibility mappings,
literal defects, program-assembly refinements and extraction conventions.

| Capability | General proved contract | Tested scope and limits |
| --- | --- | --- |
| Syntax, finite stores and typing | Exact factor inference, checker environment preservation, argument arity, finite-slot initialization and lookup/update/frame laws. | Every source operator and statement form is present. Type acceptance alone is not compiler totality or arithmetic safety. |
| Runtime and partial evaluation | `ClassicalAgreement` relates partial reads to arbitrary runtime histories, including checked errors. Full fuel-interpreter soundness covers statements, loops, calls and literal programs. History restoration is proved. | Literal binary/global-tag defects and a separately named binary-operand correction are explicit. Fuel exhaustion and unavailable lookup remain distinct from `Value.error`. |
| Classical unary compilation | Every supported classical unary operator, scalar/array/constant arguments and classical aliases: actual CStore update agrees with the source history push under stated typing/read/history premises. | No generated circuit is needed in the classical branch. |
| Fourier unary arithmetic | Actual constant/variable add/sub selectors have universal complete-state arithmetic and exact native contracts. Fixed-point selectors select the same finite-word circuits after partial normalization. Actual `comUnary` selection/history equations are proved. | Finite words, wraparound, precision, source bounds and source mode invariants remain explicit; no ideal real-arithmetic interpretation is substituted. |
| Classical unary circuits | Actual MAJ/UMA add/sub recipes are related to the existing verified ripple backend. Variable and constant selectors have universal word arithmetic and exact native action; constant wrappers restore every non-target wire. Both backend XOR selectors have general dirty-target word/frame laws. | Carry, workspace and placement requirements remain explicit. The correspondence concerns the actual emitted raw recipes, not an unrelated arithmetic implementation. |
| Conditions | Universal classical `lt`/`eq`/Nat-parity partial-evaluation correspondence; quantum parity rejection; actual Q/Q and mixed C/Q `lt`/`eq` selectors have dirty-flag arithmetic, restored carry/data/workspace and exact native contracts. | Both flags use the source classical comparator. Mixed selectors require a clean temporary word. Alias checks, numeric-operand failure and complete branch scope are explicit in the source guide. |
| Full compiler | Every source-supported arithmetic, control-flow, inverse and function-call branch is executable. Diagnostics reject selected known source defects; checked lowering proves exact actual OQASM/native semantics. | There is no universal whole-OQIMP-compiler semantic theorem in the pinned source or this milestone. An empty diagnostic list and native acceptance do not prove high-level arithmetic correctness. |
| Program assembly | Allocation intervals/injectivity, initialization, reserved-register separation, finite schema bounds, actual translation provenance and exact native semantics. | Literal body-dropping/allocation defects are preserved. Explicit executable wrappers repair program assembly; tested functional calls have no arguments. Statement-level source defects remain separate. |
| Oracle examples | All source example families and adapters are present; explicit Pi/4 input introduces no axiom. | Full 32-bit ChaCha core is checked by actual compiled classical AST execution; small actual native circuits cover both flags. Taylor/collision/security/analytic correctness is not inferred from syntax or test definitions. |

Source condition/unary compiler correspondence is represented by branch-specific proof APIs
and explicit premises. General map/helper scripts are consolidated. No theorem claims that
every source-valid program compiles, that every accepted source recipe implements its advertised
arithmetic, or that source-only conjectures were proved. Source issues have rejection cases or
literal counterexamples alongside independently valid end-to-end examples.
