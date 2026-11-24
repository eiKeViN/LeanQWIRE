# Imperative compilation and oracle examples

Reference: `OQIMP.v`, `OracleExample.v`, `Testing.v`, `ArithTesting.v` and
`ExtrOQASM.v` at [VQO e57d3fc](https://github.com/inQWIRE/VQO/tree/e57d3fcbe91265285cd6f75f03706f0366fe7bd2).
The Hadamard extension has its own [PQASM guide](PQASM.md).

## Source responsibilities

| Source responsibility | Lean home |
| --- | --- |
| Tagged global/local variables; C/Q modes; scalar/array types; all twelve operators; expressions/functions/programs | `OQIMP/Syntax` |
| Finite stores, histories, environment generation and initialization | `OQIMP/Store`, `Typing` |
| Type inference, subtyping and statement/function/program checking | `OQIMP/Typing` |
| Unbounded bit functions, explicit finite cuts, source value evaluation and classical partial evaluation | `OQIMP/{Values,Evaluation,PartialEvaluation}` |
| Source statement/loop/program relations and executable interpreters | `OQIMP/Semantics` |
| Actual classical MAJ/UMA circuits and both arithmetic compiler flags | `OQIMP/{RawClassical,Arithmetic}` |
| Comparison construction, constant condition evaluation and statement compilation | `OQIMP/{Conditions,Compiler}` |
| Function maps, allocation, program construction and actual native lowering | `OQIMP/{Layout,Program,Native}` |
| Arithmetic/condition correctness interfaces | `OQIMP/Verified*`, `ClassicalEvaluation`, `ClassicalCorrespondence` |
| SHA initialization constants, ChaCha quarter/double/core rounds, collision recipe, Taylor/power and division examples | `OracleExample/*` |
| Alternate extraction gate-set responsibility | Existing exact OQASM compiler, `OQIMP/Native`, `OracleExample/Compilation` and public `Extraction` entry point |
| Source semantic/property-test responsibilities | `Tests/VQO/OQIMP*`, `OracleExamples` and `scripts/vqo/` actual-output checks |

Coq ordered-map/equality/update proof plumbing is represented by finite-map APIs and ordinary
Lean equality. Public group imports are navigation entry points; implementations use concrete
leaves. Source allocation tables become explicit finite register schemas and bijective layouts.
Generated OCaml/QASM experiment outputs are not additional proof-library obligations.

## Values, stores and execution

`Bits = Nat → Bool` retains the source's unbounded bit-function representation. Finite cuts,
fixed-point reversal, Boolean widths and natural-number division-by-zero behavior are explicit.
`FMap` is an executable finite association map; an absent binding is not an implicit zero.
`Store` contains nonempty value histories where required, while `CStore` contains compile-time
classical values and `EStore` contains inverse-circuit histories.

The outer `Option` and `Value.error` are different outcomes. Missing data or unavailable partial
evaluation yields `none`; a detected source-language error yields `some .error`. Executable
interpreters additionally use explicit fuel, whose exhaustion is `none`.

`SemQExp` and `SemFor` preserve the source rules, including alias restrictions, history push/pop,
loop indexing, function evaluation and error branches. `evalSourceQExp` retains the source binary
rule's repeated left operand. `evalQExp` uses the right operand at that one documented defect;
other source restrictions remain. Neither name promises an unrestricted conventional imperative
language. Global source-program initialization retains its literal local-tag behavior.

`ClassicalAgreement` equates compile-time values with heads of arbitrary runtime histories.
Partial-evaluation correspondence therefore permits arbitrary older history entries. The type
checker preserves the source's accepted/rejected cases; acceptance alone is not type safety,
termination, numeric correctness or compiler completeness.

## Compiler and program assembly

`transQExp` is the literal compiler, including constant folding, both backend flags, statement
sequencing, inverse history, conditionals, bounded loops and precompiled function calls. Classical
outputs use real X/CU MAJ/UMA syntax. Fourier outputs use real QFT/SR/RQFT syntax. Conditions use
the source's classical comparator under both flags. There are no abstract arithmetic gate nodes.

`transQExpGuarded` rejects a conservative list of known source defects. An empty diagnostic list
does not establish compiler correctness. Subsequent `Raw.Expr.check` independently validates
physical bounds, modes, fresh controls and neutral control bodies; it cannot detect every
source-level arithmetic error.

The literal `transFuns`, `transProg` and `compileProgram` preserve source program assembly.
The separately named `transFunsExecutable`, `transProgExecutable` and `compileProgramExecutable`
provide an explicit refinement for working program assembly:

- Keep the generated function body, including when the returned value is classical.
- Start globals consistently at register 3, reserving registers 0, 1 and 2 for both temporaries
  and the stack; allocate required locals consistently.
- Initialize global classical values and size maps with global tags.

Both native routes use a checked finite schema including both temporaries and the stack.
This adapts the source extraction metadata, whose literal counterpart remains available through
`progToSQIR`; it is separate from the executable program-assembly repairs above.

The assembly repairs do not silently change the literal statement
compiler's loop, call, rotation, arithmetic or quantum-conditional behavior.

`NativeProgram.compile_eq` proves that extraction retrieves the ordinary actual OQASM compiler
result. `NativeProgram.compile_sound` proves exact complex-vector equality with its accepted
OQASM expression, under precision and input-state invariants. The result retains phases,
workwires and spectators. It does not assume correct intermediate execution, and it does not
by itself equate a complete OQIMP program with its source-level imperative semantics.

## Proof contracts

The pinned source proves condition and unary-statement compiler correspondences under detailed
typing, store, precision and scratch premises. It contains no complete statement-, function-
or program-compiler semantic-correctness theorem. The Lean guarantees are:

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

## Literal-source issues

The following behaviors are retained in the literal APIs and have source review or explicit
regressions. Program-assembly refinements are named separately above.

| Area | Literal behavior |
| --- | --- |
| Binary semantics | The source success rule evaluates the left operand twice; it also requires target nonaliasing for classical binary assignments. |
| Function assembly/calls | Function assembly drops emitted bodies; calls ignore actual arguments and the classical return branch retains the old target. |
| Loops | The compiler repeatedly uses the initial classical loop index, while the source execution rule increments it; history treatment also differs. |
| Globals | Functional allocation starts at 2 while its extraction list starts at 3; source runtime globals use local tags. |
| Numeric operands | The alias precheck cannot resolve `Num`, so literal numeric initialization and many literal conditions return `none`. |
| Products/division | The all-Q product branch permutes the target; a Q target with C dividend may receive the dividend without division. Classical subtraction uses natural subtraction in one binary branch. |
| Quantum conditions | The statement compiler exchanges condition scratch/stack arguments and then controls the other register. |
| Rotation | Literal imperative rotation and emitted quantum rotation have opposite directions. |
| Oracle entry points | The original quarter-round uses a history key outside its initialized range; collision examples mix local/global tags; DMC/DMQ extraction schemas have missing or mismatched registers. |
| Histories | A source inverse can pop the last history entry, leaving later reads unavailable. |

The source's `no_rot`/`has_c_exp` helpers are unused; the latter's conjunction does not mean
“contains any classical assignment.” Diagnostic availability is distinct from a proof that every
source defect is rejected.

## Example and extraction boundaries

The SHA initializer contains all 64 source round constants and eight source initial words.
Those eight words are the SHA-224 initial state despite the source's `sha256_init` identifier;
the library does not rename that data into SHA-256. Taylor cosine takes its π/4 bits as an
explicit parameter, replacing the source's unconstrained `Parameter` without introducing an axiom.

ChaCha examples implement the source core before feed-forward, rather than a complete cipher
or hash construction. Valid quarter-round instances and small compiled programs have actual
native checks. Full 32-bit checks execute the actual compiled classical gate AST on Boolean
arrays and compare against independent integer references and RFC vectors. They are not
full-state simulations of 512-qubit circuits. Literal rejected example entry points remain
separate from explicitly valid demonstration schemas.
The source's `qr_pexp`/collision extraction fallbacks silently return SKIP after failed
compilation. Checked adapters expose the underlying failure as `none`, so that such fallbacks
cannot be mistaken for a verified oracle.

The source QuickChick generators/shrinkers are adapted to deterministic semantic regressions
and actual-output fixture checks. Existing classical/Fourier arithmetic checks supply the
`ArithTesting.v` family responsibilities; its conjectures and mostly commented QuickChick
invocations are not represented as proved theorems or as recorded successful source test runs.
Commands and numerical limits are in [Validation](Validation.md).
