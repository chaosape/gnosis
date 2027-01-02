# Architecture

Gnosis has six component directories and a separate `libraries/` directory.
The root Makefile coordinates builds. A component can use its own construction
tools behind a Make target. The root Lake package builds Logic and
`logic-check` by default. The root Makefile also builds the Prover library, language,
verifier, compiler and Linux runtime. The [stream application](stream-copy.md)
uses its own Makefile in the sibling utilities checkout.

Gnosis programs should build from ordinary Makefiles. Each tool should
accept explicit input and output paths, report failure with a nonzero
exit status and expose dependencies to Make. Lake builds the Lean tools.
An application using installed tools should need no Lake project or
dedicated Gnosis build daemon. See the [build plan](roadmap.md#makefile-builds).

## Two logical levels

The [two-level design](two-level-logic.md) gives Gnosis authors one
language for specifications and theorems with two distinct judgments.
Lean 4 remains the external metalogic for defining and verifying both.
The [context investigation](context-shape.md) shows that Lean can already
express the structural claims we tested. The aim of a dedicated reasoning
calculus is to let authors state, prove and replay such claims in Gnosis.

| Part | Responsibility | Status |
| --- | --- | --- |
| Linear specification logic | Resource assertions, linear sequents and admissible definitions | Typed rules, semantics, metatheory and certificates checked in Lean |
| Intuitionistic reasoning logic | Quantify over syntax, contexts, evidence, configurations and runs | Generated-data induction and finite recursive theories use explicit realizations. [Higher-order R](higher-reasoning.md) separately checks typed binders, generic names, mutual induction and coinduction. [Shared tensor](propositional-bridge.md) uses positive relations in higher-order R |
| Operational theories | Define Language and API steps in the specification logic | [Initial API theory](api-adequacy.md), trace adequacy and passive framing checked. [SL statement evaluation](statement-execution.md) covers all pure operators and checks linked buffer transfers |
| Lean | Check both calculi and the correspondence between them | Existing specification reference, proof heights and abstract transition experiments. Propositional and quantified correspondence are checked |
| Prover | Construct proofs interactively and export evidence | [Sessions](proof-sessions.md) produce R and quantified SL certificates. Logic checks these and the two JSON formats independently |

The linear checker can validate a particular sequent directly. To reason
about that judgment, represent its syntax and proof conditions inside
the reasoning logic. Prove agreement in both directions with the Lean
reference. This lets us [reuse existing metatheory](two-level-logic.md#what-we-can-reuse)
while keeping general reasoning lemmas subject to their own proof rules.
A reasoning proof can close a particular linear goal only via checked
linear evidence or a proved correspondence for that goal.

## Repository layout

The [component manuals](../README.md#components) give the accepted
languages and commands. The root Makefile coordinates these directories.

```text
gnosis/
  logic/          # calculus, models, metatheory and checked certificates
    Logic/        # Lean modules in the Logic namespace
    Tests/        # proof regressions, CLI tests and dependency audits
    Examples/     # existing certificate fixtures
  prover/         # specification and proof tooling
  language/       # programming syntax, types and internal operational theory
  verifier/       # program logic and verification obligations
  compiler/       # compilation and preservation proofs
  runtime/        # concrete services and refinement evidence
  libraries/      # reusable theories, data structures and logical APIs
  examples/       # small complete programs with checked contracts
  tests/integration/  # checks spanning components
  docs/
  Makefile
  lakefile.toml
  lean-toolchain
```

### Source dependencies

The [Lake package](../lakefile.toml) gives each library a public root.
Start with that root to find an interface. Import a narrower module
when proving a theorem whose dependencies matter. For example, the
proof checker can use derivations without importing a program compiler.

| Lean root | Other components imported directly by its modules | Owns |
| --- | --- | --- |
| [Logic](../logic/Logic.lean) | None | Judgments, models, metatheory and certificate checking |
| [Prover](../prover/Prover.lean) | Logic | Proof construction, replay and application proof terms |
| [Libraries](../libraries/Libraries.lean) | Logic | Reusable SL theories and models |
| [Language](../language/Language.lean) | Logic, Libraries | Typed AST, parsers, operational semantics and interpretation |
| [Runtime](../runtime/Runtime.lean) | Language | ABI descriptions, models and adapter generators |
| [Compiler](../compiler/Compiler.lean) | Language, Runtime | Translation and the decoded IR model |
| [Verifier](../verifier/Verifier.lean) | All six above | Contract elaboration, evidence checks and proofs connecting models |

The last row is where proofs about different components meet. A source
tool reads files and reports a judgment. A reusable theorem should use
the parsed inputs and checked evidence without depending on file paths,
console output or a particular utility. For example, follow a reviewed
driver from [release checking](../verifier/Verifier/Release.lean) through
[the theorem](../verifier/Verifier/ReleaseDriver.lean) to
[the file behavior it promises](../verifier/Verifier/FileBehavior.lean).

The [workflow dispatcher](../verifier/WorkflowMain.lean) selects a
command. Its [handlers](../verifier/Verifier/Workflow/) isolate I/O for
proof libraries, review snapshots, streams, commands, linked writers,
memory and devices. [Shared options](../verifier/Verifier/CommandLine.lean)
keep fuel, device and proof-library input consistent across tools.

Keep a library's specifications, bindings, implementations and proofs
together by purpose. A library can omit roles it does not need.
See [library examples](../libraries/README.md).

The first runtime services live in `runtime/platforms/posix/` and
`runtime/testing/`. They provide memory, RNG and stream calls and
support fault injection. Their logical API contracts belong in the libraries. The runtime
is responsible for concrete implementations and refinement evidence.

Tests for one component stay with that component. Root `tests/integration/`
holds checks spanning components. The [reference application](stream-copy.md)
lives in the separate `gnosis-linux-utilities` repository. The existing
logic fixtures remain under `logic/Examples/`. The logical kernel must not
depend on standard libraries, platform services or the programming language.

## Gnosis source files and review

Gnosis uses four source roles. Humans audit what the program must do
and which functions carry those obligations. The [program grammars](../verifier/README.md#accepted-specifications-and-proofs)
support different contract families. An interactive [single goal](../prover/README.md#accepted-languages)
uses a separate grammar even though the file suffix is shared.

| File | Contents | Review policy |
| --- | --- | --- |
| `.spec` | Linear definitions, contracts, allowed effects and failures, and required theorem statements at either level | Human audit |
| `.bind` | Language function signatures and the Logic formulas that apply to each, with explicit mappings for parameters, results and outcomes | Human audit |
| `.impl` | Executable Language definitions of the functions | AI may edit autonomously |
| `.proof` | Prover proofs, helper lemmas and tactics that establish the required claims | AI may edit autonomously |

The [CLI policy](../libraries/cli/README.md#reviewed-commands) in
`.spec` defines successful invocations. The executable command, its
help text and examples belong in `.impl`. The [command rule](cli-exits.md)
checks successful parser exits and terminal output against the linked
entry, including failure replies. Application use of the resulting
options requires its own proof.

A client can also define a [finite transition graph](protocol-loops.md)
and a reply policy in `.spec`. The `.proof` file maps individual states
to program locals. The shared checker validates the loop against each
edge and checks coverage at every request inside an iteration. The claim
covers every finite path to the declared exit. A service may block or
fail indefinitely.

Each declaration in a `.bind` file selects a specification and a typed
function. Several specifications can apply to the same function. They may
have different preconditions and each creates a separate proof obligation.
For example, given two specification predicates on functions, binding
both to `copy` should require both R theorems independently.

```text
R |- copyBytes copy
R |- releaseBuffer copy
```

Combining the preconditions would weaken the obligations. A proof for
one binding cannot waive another. The [stream checker](stream-copy.md#multiple-bindings)
implements name resolution and per-binding checks for its restricted
contracts. General R theorem generation, reusable specifications across
functions and explicit mappings for logical parameters remain planned.

The [stream source format](stream-copy.md#namespaces-and-imports) uses
namespaces and explicit imports. An imported definition closes over its
declared dependencies. The client supplies all library texts. The checker
rejects ambiguous short references and cycles. The checked build feeds the
same typed AST to verification and LLVM emission. A trusted backend and
runtime are still required for execution.

### Proposed verification workflow

1. Humans audit the specifications and bindings together. Include their
   resolved imports in the audit so that a changed definition or a redirected
   name cannot silently change an approved contract.
2. Language elaborates the implementation to a typed AST. Check the exported
   functions against the audited signatures. Verifier derives the obligations
   from the audited bindings and the logical encoding of that AST.
3. An agent can revise the implementation, the proofs or both. Prover
   checks the resulting certificates against the exact required judgments.
   The agent can use local definitions and proved lemmas. Neither editable
   file can supply trusted axioms, change bindings or waive obligations.
4. Accept a revision automatically only when all affected obligations check
   against the current inputs. Reject missing bindings for public functions,
   missing proofs and stale evidence. Compiler must compile the same typed AST
   that Verifier verified. A change to the effective specification or binding
   requires a new human audit.

Human review must cover what the contracts leave possible. For example, a
postcondition that constrains only a return value can leave an unwanted
write to a second stream unconstrained. The [stream example](logical-apis.md#first-instances-streams-and-standard-io)
shows how to make the permitted events explicit.

The [stream workflow](stream-copy.md) resolves explicit imports and
checks multiple bindings. [Review snapshots](stream-copy.md#reviewed-interfaces)
record the resolved inputs and support exact comparison. The human
approval decision remains external. Source grammars cover the supported
contract families. General theorem generation for new bindings remains open.

### Module boundary

A client should compile against exported type signatures and verify
against audited contracts without access to the provider's `.impl` or
`.proof`. Use the resolved `.spec` and `.bind` files to generate the
interface. The compiler and verifier must identify the same typed
implementation and imported interfaces. A client's proof remains
conditional until the selected providers discharge its assumptions.

Start with explicit imports and exports. See the roadmap for
[independent proof checking and rebuilds](roadmap.md#separate-verification)
and [separate compilation and linking](roadmap.md#separate-compilation-and-verified-linking).
The [first test](../tests/integration/imported-writer.sh) replaces a
buffer writer without recompiling its caller. The
[link theorem](../verifier/Verifier/WriterLink.lean) covers resources,
failures and observations for one checked imported service. The separate
[emission theorem](../verifier/Verifier/StreamUnits.lean) connects
the two LLVM definition texts to the checked program. Erasing embedded
callee bodies and looking up symbols preserves all interpreter outcomes.
The [structured stream target](stream-copy.md#structured-target) preserves
requests and exit status with bit-vector values and fresh numeric frames.
Its rendering must match the compiled definitions. The
[typed scalar pass](../compiler/README.md#scalar-emission) relates block
temporaries to printed operands under a live named frame. Preservation
through LLVM block execution, physical memory and native calls remains open.

## Logical APIs and the execution boundary

The established architectural direction is to define computational
abstractions as logical APIs inside Logic. These provide the common
interface for verification and execution: streams and standard I/O, files,
sockets, allocation/free, threads and synchronization, networks, accelerators
and arbitrary additional devices. New APIs must use admissible definitions
and proved rules, without modifying Logic's trusted logical kernel.

Language's operational semantics and API transitions will be defined at
the specification level. General properties of configurations, derivations
and all permitted executions are targets for the reasoning level.
This supersedes the earlier plan for a separate authoritative Language semantics
defined directly in Lean. The language theory and API theories will use
a common operational framework. Lean remains the metalogic for the deeply
embedded calculus, the generic framework's interpretation and adequacy, and
verification/compiler metatheorems. Concrete implementation and target-machine
models remain necessary for refinement. Defining a language or device theory
does not itself prove any implementation conforms to it.

For the stream subset, [positive SL clauses](statement-execution.md)
now define structured execution directly. The same linked source is
checked against this domain in the CLI copy and scan workflows. Lean
connects the SL query to the executable evaluator. SL checks every
operator result. A [service link](statement-execution.md#service-steps)
checks each consumed call against a selected transition theory. The
[transfer instance](statement-execution.md#buffered-transfers) recovers
linear ownership for buffer lifetimes and byte transfers. The copy
entry also checks descriptor ownership on the same calls. The
[argument instance](statement-execution.md#argument-access) checks
immutable byte reads. The [explicit driver](../verifier/Verifier/InputDriver.lean)
calls the selector and requests the new argument view. Successful
invocation proofs include the entire driver and copy schedule.
[Symbolic paths](symbolic-paths.md) connect the linked option parser
to inductive block proofs and check the surrounding statements against
the service calls specified in Gnosis. [Ordered folds](stream-fold.md)
check repeated blocks under a loop invariant supplied in the proof.
They combine descriptor ownership, buffer replay, argument reads and
output on one schedule. [Direct output](statement-execution.md#direct-output)
tracks accepted bytes on that trace. These SL services use independent
states. Shared state across aliased streams, native refinement, named
operand projections and legacy services remain open.

The intended dependency flow is as follows.

```text
Specification calculus with Lean-checked semantics
  -> Language operational theory and logical API theories
  -> Verifier verification rules and Compiler source/ABI preservation
  -> Runtime implementations with explicit conformance evidence
```

This is a division of responsibilities, not an implemented compilation
pipeline. API contracts describe typed calls, abstract state, nominal
identities, capabilities, pre/postconditions, labeled transitions, observable
events, environmental choices and invariants. Verifier reasons about these
contracts; Compiler lowers calls through a formally specified ABI; Runtime
implements them. Native, simulated, deterministic testing, record/replay,
remote and lower-level-API-based implementations share a model only when
their conformance obligations justify that substitution.

The proposed execution framework uses multiset configurations of linear facts
and distinct operational transitions. CPU threads and devices participate as
agents. Asynchronous requests distinguish submission, pending ownership,
completion and result collection, including failure and cancellation races.
The initial scheduling target is nondeterministic sequential consistency.
Safety must hold for all permitted executions. Neither fairness nor liveness
follows from linear accounting.

Runtime correctness requires refinement of the logical model, including
related initial states, ownership, observable traces and failures. Classify
implementations as verified, isolated/enforced or explicitly assumed conformant.
An enforcement boundary guarantees only the behavior it actually constrains.
Keep hardware, firmware, OS, native-library and LLVM assumptions explicit.
The stronger progress and termination claims require separate proofs.

See [logical APIs, asynchronous I/O and concurrent execution](logical-apis.md)
for proposed mechanisms, research precedents, required metatheorems, open
questions and trust boundaries. The [checked API fragment](api-adequacy.md)
separates reusable SL clauses in Libraries from typed event encodings in
Language and submitted execution evidence in Verifier.
Language-specific theories and runtime implementations
must not become dependencies of Logic's generic logical kernel.

## Current library

Import `Logic` for the complete public fragment. For smaller dependencies use
the following modules, relative to `logic/Logic/`.

| Module | Responsibility | Direct project imports |
| --- | --- | --- |
| Syntax | Formulas, list contexts and the promotion condition | None |
| Derivation | Sequent rules and the two derivability judgments | Syntax |
| Semantics.Partial | Partial composition, exact predicates and residuation | Syntax |
| Semantics.Resource | Discardable resources, persistence, resource validity and exact embedding | Semantics.Partial |
| Semantics.Algebra | Ordered algebraic models and validity | Syntax |
| Semantics.ResourceAlgebra | Stable predicates as an algebra | Semantics.Algebra, Semantics.Resource |
| Semantics.Diamond | Six-element countermodel to additive distributivity | Semantics.Algebra |
| Semantics | Exact total models and their embedding in exact partial models | Semantics.Resource |
| Semantics.Budget | Disposable and strictly accounted token counts | Semantics |
| Semantics.Slots | Exclusive resources under disjoint union | Semantics.Partial |
| Metatheory.Occurrence | Decomposition of a permuted context | Syntax |
| Metatheory.Exponential | Reusable contexts and simultaneous substitution | Derivation |
| Metatheory.Cut | Cut admissibility and elimination | Derivation, Metatheory.Occurrence, Metatheory.Exponential |
| Metatheory.Additives | Inversion of the two shared-context rules | Metatheory.Cut |
| Metatheory.AlgebraSoundness | Algebraic soundness for both modes | Derivation, Semantics.Algebra |
| Metatheory.Lindenbaum | Canonical algebra of formulas modulo mutual derivability | Derivation, Semantics.Algebra |
| Metatheory.Completeness | Reflection, completeness and canonical countermodels | Metatheory.AlgebraSoundness, Metatheory.Lindenbaum, Metatheory.Cut |
| Metatheory.Soundness | Resource soundness and its exact specializations | Metatheory.AlgebraSoundness, Semantics, Semantics.ResourceAlgebra |
| Metatheory.Distribution | Incompleteness of pointwise resource semantics | Metatheory.Soundness, Semantics.Diamond |
| Countermodels | Tokens, separation of model classes and underivability | Metatheory.Soundness, Semantics.Slots, Semantics.Budget |
| Metatheory.Exactness | Incompleteness of exact models with the exponential | Countermodels, Metatheory.Cut |

Tests import the library. No library module imports tests. In particular, the cut
proof can be checked without choosing any resource model. Soundness handles cut
directly, so a flaw in the semantic treatment of cut would surface independently.
The algebraic model laws are independent of the inference rules. Only the
construction of the canonical algebra needs the derivability relation.

The [first-order indexed semantics](first-order-completeness.md) supplies
algebraic completeness and embeds the pointwise resource models.
The [nominal prefix](nominal-prefix.md) and [mutual datatype](positive-declarations.md#mutually-recursive-datatypes)
libraries are separate extensions of Logic. Prefix soundness interprets
typed ordered histories in first-order resource models. The mutual calculus
uses the positive declaration semantics with sort-indexed constructor trees.

The [higher-order term library](higher-order-terms.md) is another independent
foundation. It separates typed syntax and substitution from conversion,
reduction, confluence and full function-space interpretation. Reducibility
proves strong normalization without semantic assumptions, and supports a
total executable beta normalizer. An exact beta-equivalence checker combines
normalization with proved-injective finite encodings. Full beta/eta checking
remains open.

The [higher-order linear formula layer](higher-order-linear.md) uses explicit
beta/eta conversion classes as atom labels. `Labelled` supplies an inductive
propositional calculus over arbitrary labels and transports the established
cut theorem through a faithful finite atom abstraction. Its algebraic
semantics and completeness are separate modules. `HigherOrder.Linear`
provides term substitution, theorem application and soundness in models
combining higher-order values with stable resource predicates.
`HigherOrder.Quantified` adds nested typed universal/existential binders, with
separate substitution, derivation, resource semantics, soundness and cut
modules. Its bang-cut proof restores reusable omissions when crossing binders.
A conservative embedding connects it to `HigherOrder.Linear`. Its `Indexed`
modules separate algebraic model laws, soundness, canonical algebras,
completeness, resource embedding and the resource-incompleteness separation.
Uniform observation replacement separates syntactic proof transport from
resource and algebraic revaluation. The later combined kernel integrates
nominal and inductive rules, and its predicate templates support general
formula-valued substitution. Object predicate quantification remains open.
See [higher-order quantification](higher-order-quantifiers.md).

## Using a specification theorem

A future Prover tactic can build proof steps from Logic admissibility
theorems. For example, to apply a saved proof of `[] |- A -o B` to a goal
`D |- B`, it suffices to prove `D |- A`. If the saved proof itself requires
linear assumptions G, the result requires `G ++ D`. Each invocation must
supply those assumptions. Typed substitution instantiates the saved proof
and its assumptions together. The checked first-order
[application rule](../logic/Logic/FirstOrder/Apply.lean) proves this
operation produces a cut-free derivable sequent using implication left and
cut admissibility. The [nominal application theorem](../logic/Logic/Nominal/Entailment.lean)
also composes prefix theorems and removes cuts on generic middle formulas.

A tactic can record a theorem reference, an instantiation, a context split
and an argument certificate. The [propositional and first-order reference checkers](certificates.md) resolve each reference
to a previously checked theorem and validates its premise sequents.
Derivability lives in Lean's Prop, while certificates are executable data.
First-order checking validates the variable scope of every premise, including
eigenvariable scopes. Both ASCII JSON checkers bind acceptance to an
independently supplied expected sequent, with text acceptance theorems checked
in Lean. First-order decoding checks raw variable indices, argument counts
and sorts before producing typed syntax. Verified tree-to-reference export
preserves acceptance and cut flags for both calculi. The command-line IO
wrapper and compiled execution are tested and remain outside the kernel
proof. General typed-to-raw first-order round trips and preservation of raw
document acceptance are now checked. General JSON text round-trip proofs
remain open.

[Propositional certificate cut elimination](certificate-cut-elimination.md)
reconstructs executable evidence from checked trees or references, performs
Gentzen cut reduction, and exports accepted cut-free certificates of the exact
input claim. Its evidence datatype erases to the existing object judgment;
the logic and its semantic metatheory do not depend on the cut eliminator.
Theorem application with cut elimination preserves both premise contexts. The API is
total on finite data, with rejection exactly matching the existing checker.
[First-order cut elimination](first-order-cut-elimination.md) extends this path
to quantified evidence. Substitution lifts through binders, and the cut
algorithm retains its invariant for every target substitution. Saved theorems
can be instantiated into another variable scope and applied while preserving
all substituted assumptions. The older nominal reference and inductive
certificate formats remain separate.

The [full quantified certificate algorithm](quantified-certificates.md#total-executable-cut-elimination)
handles all accepted typed trees, including higher-order and nominal rules.
It combines single sweeps with a fair search for checked free trees at each
cut. The termination proof uses the mathematical candidate cut theorem and
checker coverage. The executable steps and their preservation proofs are
independent of those results. The checked
[innermost reduction](quantified-certificates.md#termination-of-innermost-cut-elimination)
allows any order among cuts whose two premises are already cut-free.
Each replacement runs the whole single-cut algorithm. Every order
terminates with the same certificate on accepted input.

The [inductive checker](inductive-certificates.md) composes the same component
checkers for positive and mutually recursive datatype induction. Its caller
fixes the declaration, family and result sort. A certificate supplies the
invariants and all branch obligations. Soundness and certificate completeness
are checked for the existing induction calculus. Raw declaration parsing and
inductive JSON support remain open.

The [nominal prefix checker](nominal-certificates.md) reuses first-order
certificates while keeping the shared history explicit. Its separate freshness
certificates encode the existing side-condition rules. Checked proof plans
retain source certificates for theorem application and legal instantiation,
substituting their linear contexts together with their goals. The plans have
soundness and completeness proofs. A [reference checker](nominal-reference-certificates.md)
exports their full evidence into a shared table whose judgment matching
includes each ordered history. Direct reference-table application, composition
and instantiation preserve acceptance and the required linear contexts.
Reference soundness, completeness and cut-free certificate existence are
checked; raw nominal input and an interactive frontend remain open.

## Planned interfaces

- **Logic** owns both logical levels and the Lean proofs relating them.
  Its specification calculus is higher-order nominal intuitionistic
  linear logic. Nominal types should work for
  any class of names. It will supply the justified generic machinery for
  defining language and API operational theories internally, not special
  trusted rules for particular devices or programs.
- **Prover** will offer [one interactive prover and standalone checking](../prover/README.md)
  for both levels. Logic supplies verified typed checkers, including the
  [full quantified core](quantified-certificates.md). The existing
  `logic-check` file interface accepts propositional, first-order and
  quantified SL proofs and higher-order R proofs. The
  [embedding](indexed-replay.md#full-correspondence) relates all 37
  quantified SL rules to one R definition. The interactive layer still
  needs to elaborate quoted sequents with the intended signature and
  export proofs for the resulting claims.
- **Language** owns syntax, typing and its operational theory defined in Logic.
  The theory uses the proposed common execution/API framework; its interpretation
  and adequacy must be justified in Lean. The language plan
  includes Hindley-Milner inference, parametric polymorphism, algebraic data
  types, pattern matching, higher-order functions, general recursion, mutable
  references and eventually a full module system. Use curried signatures
  and the [64-bit target plan](roadmap.md#word-sizes-and-function-signatures).
  The selection of a sound generalization
  discipline for polymorphism with mutation remains open. Verification should
  require no linear types, dependent types or ownership restrictions in Language.
- **Verifier** consumes the Logic definitions of Language and logical APIs.
  A candidate is a weakest precondition calculus with a Lean-checked bridge
  from proved conditions to all permitted executions of those interpreted
  definitions. Keep absence of faults, partial correctness,
  termination and resource usage separate. Neither proof search nor a compiler
  optimization may supply a missing semantic argument.
- **Compiler** consumes Language's internal operational theory and targets a specified subset of LLVM IR
  through one or more intermediate languages. Each pass needs a preservation
  statement covering observable behavior and runtime calls. Typed API invocations
  lower to Runtime entry points through a formally specified ABI, including
  asynchronous completion, representation and ownership. The intended Lean
  proof ends at LLVM IR. Clang and the LLVM backend initially remain outside it.
- **Runtime** supplies implementations of logical APIs, including allocation,
  streams, concurrency and devices. Keep the logical contract independent of
  representation and of any particular implementation. A compiler proof relative
  to that contract still requires a separate refinement argument, enforcement
  guarantee or explicit conformance assumption for the linked runtime.

## Memory boundary

The [reference application](stream-copy.md) begins with inherited
descriptors and no private buffer. Its contract includes allocation, input selection,
short writes, error reporting and cleanup. Every acquired input has a
close obligation. A client borrows stdin without closing it.

The [byte memory model](memory.md) uses a live allocation identity and
offset for every access. Allocation, zeroed allocation and resize establish
the bounds. A separate allocation never changes earlier bounds. Each byte
has one exclusive key in the finite context. Indexed language layouts can
share a byte range, provided each use establishes the required interpretation
and access rights. The SL allocator and stdout theories now share a
checked buffer operation. Its read uses the same bytes as the stream
event and preserves ownership. The Linux executable uses an opaque buffer token. Native representations, the program-wide correspondence
and lowering from arbitrary source data types still require proofs.

Verifier should relate live allocations to ownership resources. For example, a
function can transfer ownership to a caller in its postcondition. A compositional
leak-freedom theorem must account for retained, returned and released resources
across calls. For suitable terminating closed systems the target is an empty live
allocation set at exit. This needs an adequacy argument connecting the logical
accounting to the entire operational heap. The token countermodel alone says
nothing about Language executions.

Asynchronous requests and child/device agents may temporarily own allocations.
Leak freedom must account for those resources and for error/cancellation
cleanup, not just resources currently held by the caller. Returning from a
function or receiving a cancellation request does not prove a device stopped
accessing its buffers. See the proposed [API ownership protocol](logical-apis.md#asynchronous-request-lifecycle).

## Generic connective integration

The [generic connective calculus](nominal-connectives.md) shares typed
first-order terms and gives `nabla` unrestricted formula positions. Its
simultaneous rules choose one name for a finite group of linear assumptions.
A separate checked single-assumption subcalculus records the underivability
that motivated these rules. The revised calculus has independent soundness,
cut elimination, conservativity and completeness-boundary theorems. The
[equational nominal calculus](equational-nominal-logic.md) combines generic
rules, ordered histories and formula-level equality/freshness. Worlds pair
histories with explicit reusable facts; their legal maps preserve history
and syntactically transport those facts. Side-theory cut and formula-level
cut elimination are proved independently of semantic validity. General
equality transport is derived for every formula constructor. Conservativity
uses test-free cut-free proofs instead of erasing contradictory tests to
`one`. The [supported higher-order model](nominal-higher-order-model.md) now
supplies finite-permutation spaces, supported arrows, lambda interpretation,
ordered histories and stable resource assertions. A higher-order equational
side theory and world maps have checked soundness and assumption cut. The
[combined judgment](higher-order-nominal-logic.md) now has independent
soundness, cut elimination, equality transport, consistency and
propositional conservativity. Syntactic cut proofs do not import the
combined model or its soundness theorem. Supported least fixed points form
separate [semantic infrastructure](supported-fixed-points.md) for future
inductive binders; they add no rules to this judgment.

The [typed predicate foundation](predicate-induction-foundation.md) keeps
syntax and proof transport under `HigherOrder/Nominal/Inductive` separate
from its interpretation and supported fixed points. Formal predicate
arguments use ordinary histories and may be instantiated in nominal
worlds. Predicate-body substitution, functoriality, invariant soundness
and finite principal reductions are checked. Actual inductive rules and
cut elimination are now checked in `Inductive.Kernel`; these earlier
foundation modules remain independent of that extension.

## Positive fixed-point proof kernel

`Logic.Inductive.General` is a separate propositional extension with
positive least-fixed-point formulas, arbitrary invariant induction and a
checked phase-candidate cut theorem. Syntax and derivability, independent
model semantics, continuation semantics and metatheory are separate modules.
It includes native bang and is conservative over the existing propositional
calculus. Its completeness theorem covers admissible Henkin models, with
ordinary complete resource algebras as a concrete subclass. See
[fixed-point cut elimination](fixed-point-cut-elimination.md) for the rules,
proof, dependency bounds and exact restrictions. The
[combined inductive kernel](combined-inductive-kernel.md) now supplies a separate
typed nominal extension with actual rules and its own cut theorem.

## World-indexed induction candidates

`HigherOrder.Nominal.Inductive.Phase` implements continuation closure indexed
by typed arguments and shared legal worlds. Candidate preservation covers
all existing positive-body constructors, with interpretation substitution
and composition laws. A conditional fixed-point candidate theorem exposes
exactly the fold/induction rule evidence needed by a future object binder.
It neither adds those rules to the combined calculus nor assumes its cut
theorem. See [world-indexed candidates](world-indexed-candidates.md) for the
checked claims and remaining integration.

[Structural equality conversion](equality-conversion.md) now transports
arbitrary derivations across same-shape formula equality, including all
ordinary/generic binders and reusable test assumptions. The proof is by
induction on the derivation generalized over legal world maps; it does not
use cut admissibility. Equality-respecting candidate operators commute
with substitution and predicate composition, and their conditional least
candidate theorem is checked. The
[combined inductive kernel](combined-inductive-kernel.md) now adds actual
typed fixed-point formulas, independent soundness, cut elimination and
conservativity. Its candidate proof uses rule constructors directly; the
earlier conditional interface remains available as a separate foundation.


## Combined typed nominal inductive kernel

`HigherOrder.Nominal.Inductive.Kernel` separates mutual formula/body syntax,
explicit rule constructors, independent supported resource semantics,
world-indexed continuation semantics and metatheory. It reuses the existing
typed terms, ordered histories and equational side theory. All current core
rules and positive fixed-point rules share one judgment. Core embedding and
reflection prove conservativity, and the inherited additive-distribution
counterexample rules out completeness for pointwise supported resource models.
See [combined inductive kernel](combined-inductive-kernel.md) for the exact
rules, principal/commuting cut argument, dependency audit and remaining gaps.


## Typed predicate templates

`Kernel.Predicate` provides explicit predicate slots and mutually defined
formula templates and parameterized positive definitions. Syntax, term
substitution, predicate replacement, scope lifting, variance checking,
proof transport and supported semantics are separate modules. Instances
are formulas of the existing combined kernel, so no new derivability rule
is assumed. The semantic variance and candidate proof-transport theorems have transitive
dependency checks excluding cut theorems. See [predicate templates](predicate-templates.md)
for checked statements and the remaining predicate-quantifier obligations.


## Simultaneous definition semantics

`Nominal.Sets` now supplies heterogeneous finite sums, packing/unpacking of
supported relation families, simultaneous least fixed points and checked Bekic
decomposition. `Kernel.Predicate.Family` separates positive family syntax,
kernel invariant obligations, joint supported interpretation, semantic
induction and cut elimination for the obligations. Its invariant-soundness proof is
independent of the cut theorem; eliminating cuts uses that theorem explicitly.
These modules add no family-call constructor to the kernel. See
[simultaneous definitions](simultaneous-definitions.md) for the remaining
object-rule and candidate obligations.


## Predicate candidates and family continuations

`Kernel.Predicate.Candidates` separates interpretation, representation,
substitution, variance, proof application, family intersections, invariant
continuations and solution criteria. The public `Predicate.Proof` API delegates
to its cut-independent transport proof. Candidate application uses the existing
kernel's `candidateSoundness`, whose proof graph excludes all cut theorems;
resource semantics remains separate.

General intersection representation is unresolved. Explicit solution proofs
supply it for concrete cyclic families, and a checked counterexample shows
that an upper invariant alone is insufficient. These modules add no new
inference rules. See [predicate candidates](predicate-candidates.md) for the
exact unfolding hypothesis and the remaining family-call proof obligations.


## Simultaneous inductive calculus

`HigherOrder.Nominal.Inductive.Mutual` generalizes the checked single-definition
kernel to heterogeneous finite families. Syntax/body operations, judgments,
legal-world and equality transport, supported resource semantics, continuation
candidates and metatheory remain separate modules. `Single` provides a
proof-mode-preserving embedding from the old kernel. The existing component
build entry points include the new calculus.

The family candidate theorem now uses actual object fold and simultaneous
induction constructors; its graph contains no earlier cut theorem. Resource
soundness has a separate graph with no candidates or cut. Primitive family
declarations remain closed. `Mutual.Nested` now compiles dependent nested
blocks into these declarations using typed outer capture, with syntactic
Bekic equivalence, nested induction and independent semantic agreement for
arbitrary finite hierarchies. Predicate quantifiers are not implemented. See
[the simultaneous kernel](mutual-inductive-kernel.md) and
[dependent nesting](dependent-nesting.md).


`Mutual.Template` bridges the existing explicit predicate-template syntax to
arbitrary new formula assignments. Syntax/substitution, derived proof
transport/variance, singleton semantic compatibility and full supported
template agreement are separate modules. This bridge accepts nested family
solutions as parameters without adding predicate quantifiers or relaxing
primitive recursive-body positivity. See the
[template bridge](simultaneous-template-bridge.md).

`Mutual.Lowering` separates executable acceptance/translation, source-derived
rules, arbitrary-valuation semantic correctness, examples and boundary
theorems. Direct heterogeneous families, positive supplied parameters and
one captured local fixed point at the root of a singleton equation compile
to the existing kernel. No new judgment constructor or parser is added.
The compiler's success is proved correct; unsupported inputs return `none`.
See [specification lowering](specification-lowering.md) for exact coverage.

`Mutual.Lowering.Extraction` adds a structured source of equation contexts
and finite groups of captured local definitions. Syntax, derived rules,
proof comparison, evaluation, diagonal least-point decomposition and full
semantic correctness remain separate modules. The pass targets the same
existing family syntax and introduces no new derivability constructor. See
[contextual extraction](contextual-extraction.md).

`Mutual.Lowering.Automatic` supplies typed catalogue construction, structural
template and family traversal, literal source reconstruction, coverage and
compatibility theorems, derived source rules and independent semantic
agreement in separate modules. It accepts the old template-family input
directly and targets the existing contextual extraction pass. No parser or
new proof judgment is introduced. See [automatic extraction](automatic-extraction.md).

`Mutual.Lowering.Dependent` represents local declarations with typed references
to earlier locals, external predicates and their own recurrence. Syntax,
source expansion, chain merging, derived leastness and arbitrary-valuation
semantic leastness are separate modules. `Mutual.Lowering.Deep` recursively
extracts the existing source templates and local bodies into these chains.
Its mutually recursive support checks and preparation functions have exact
reconstruction proofs; family compilation has original-source rules,
independent semantic agreement and compatibility with the previous pass.
No new derivability constructor is added. See
[recursive extraction](recursive-extraction.md) for the checked scope.

`HigherOrder.Nominal.Inductive.Positive` is the larger simultaneous calculus
with polarity-indexed recursive patterns. Syntax, world-indexed derivations,
signed proof transport, resource semantics and candidate cut elimination
remain separate. `Positive.Strict` embeds the previous calculus, with
independent semantic agreement. `Positive.Expression` checks signed source
syntax and `Positive.Specification` compiles whole families with original
source rules and semantics. `Positive.Nested` supports finite dependent
block hierarchies with non-strict bodies, reusing the generic slot and
semantic Bekic infrastructure. The earlier strict calculus remains available
with its original boundary results. See [general positive fixed points](positive-fixed-points.md).

`HigherOrder.Nominal.PredicateWorld` supplies the semantic foundation for
predicate eigenvariables in shared nominal scopes. `History` interleaves term,
predicate and name declarations; `Substitution` proves preservation for concrete
supported environment maps. `Equivariance` proves renaming invariance of legal
environments. `Quantification` constructs supported predicate binders and proves
substitution and entailment adjunctions. `Separation` supplies inhabited models
and counterexamples to scope erasure, unrestricted lifting and binder exchange.
The dependency audit excludes object derivability, soundness and cut from this
layer. No predicate-quantified object calculus is introduced. See
[predicate worlds](predicate-worlds.md) for the remaining proof obligations.

`PredicateWorld.Binding` adds a separate syntax layer for typed predicate
binders and captured formula replacement. Its fixed leaves embed the signed
positive calculus. `WorldMap` gives syntactic shared-scope substitutions;
`WorldAction` extracts executable replacements, and `WorldCorrectness` proves
agreement with independent environment-map semantics. `ArgumentLaws`,
`ReplacementNaturality` and `ReplacementComposition` prove the literal
substitution algebra. `EigenSubstitution` proves the binder-instantiation
equations; `WorldLaws` proves associativity and identities of the extracted
substitutions. These modules are independent of semantics and cut. `Signature` proves
uniform support for all existing positive formulas under an explicit predicate
signature law; `SignatureModels` proves an inhabitant and refutes deriving that
law from individual finite support. The source layer has no new derivability
constructors and does not yet admit the new slots inside fixed-point bodies.
See [predicate binding](predicate-binding.md) for the exact checked boundary.

`PredicateWorld.Binding.Quantified` is a development sequent calculus for the
propositional and typed term/predicate core with shared generic blocks and
history-generated equality/freshness facts. `Transport` preserves proof mode;
`Soundness` checks the independent resource interpretation. `CandidateExpression`
and `CandidateRepresentation` construct arbitrary represented-candidate
interpretations; `CandidateReplacement` proves impredicative substitution.
`CandidateJudgment`, `CandidateBindingJudgment`, `CandidateGenericJudgment`
and `CandidateFactJudgment` cover their logical and fact rules, and
`CutElimination` supplies the fundamental lemma, reflection and general cut
theorems. `CandidateAdmissibility` preserves source-history scope while leaving
represented predicate candidates arbitrary subject to formal-argument
equality with fixed captures. Assumed pure facts now have
finite entailment and contradiction rules; `FactWorld` gives their derived
side-world interface. `FactWorldRules` uses established core cut, while
`FactWorldSoundness` proves conditional resource soundness independently.
`InstanceEquality` defines rewrite certificates; `CandidateEquality` and
`CandidateFactRelation` establish their candidate laws. `CandidateCongruence`
proves interpretation equality and witness respectfulness through all binders;
`CandidateRewrite` completes the new fundamental-lemma case. Resource agreement
and rewrite soundness are separate in `Soundness`.
`Quantified.Induction.Encoding` represents least predicates using the existing
impredicative binders. `VarianceSoundness` proves cut-independent signed candidate
transport; `Positive`, `FixedPoint` and `Nesting` derive source rules and nested
parameter variance. `Semantics` proves independent semantic minimality and
`Agreement` combines it with derived fold/unfold soundness to obtain a supported
least fixed point. `Induction.Family` extends these results to finite heterogeneous blocks. Its
`Binding`, `Bundle` and `Encoding` modules construct quantified invariant
families; `Variance`, `Rules` and `FixedPoint` derive simultaneous source rules.
`Semantics` proves independent minimality and `Agreement` proves supported
leastness. `Legacy` translates signed equations and proves resource agreement;
it retains opaque leaves. `Family.Deep` now separately expands all old
formulas, preserves every old positive proof as a cut-free quantified proof,
and proves full formula-meaning agreement. Its `Compiler` connects existing
recursive compiler outputs without broadening their accepted source grammar.
`Induction.Source` separately elaborates every existing Template and Definition
constructor directly. Its signed checker accepts every old positive System,
including arbitrarily nested captured non-strict recursion. Syntax, variance,
family compilation, resource comparison and derived rules occupy separate
modules. The rules use core cut; compilation uses neither proofs nor semantics.
See [signed source elaboration](signed-source-elaboration.md).
`Induction.Check` separately decides the core's syntactic variance judgment.
`Family.Check` uses it for exact acceptance of arbitrary quantified families;
`CheckedRules` and `CheckedSemantics` connect returned formulas to cut-free
induction and supported leastness. See [quantified positivity checking](quantified-positivity-checking.md).
See [deep integration](deep-legacy-embedding.md),
[quantified families](quantified-families.md) and
[quantified induction](quantified-induction.md). See [equality congruence](quantified-equality.md), [quantified core](quantified-core.md)
and [generic blocks and facts](quantified-nominal-facts.md).

The [combined algebraic layer](combined-algebraic-completeness.md) lives in
`Binding/Quantified/Algebraic/`. `Model` specifies linear algebra fibers over
mixed histories, reindexing, quantifier adjoints, generic discharge and pure
equational laws without logical derivability. `Soundness` checks every rule.
`Fiber`, `Binders` and `Canonical` construct the quotient model independently;
`Completeness` reflects its interpretation. `CutFree` adds the existing
candidate cut theorem only for the cut-free corollary. `Induction` establishes
encoded family fixed-point equations and leastness against formula-denoted
invariants in each model, and `Facts` covers explicit pure-prefix worlds.
The earlier resource semantics remains separate and unchanged.
