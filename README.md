# Gnosis

Gnosis is a formal verification toolkit under development. Its guiding principles are
**knowledge, freedom, and power**. The aim is to reason about programs with explicit
memory management while keeping the programming language independent of the proof system.

## Current direction

Run `make check-all` with `../gnosis-linux-utilities` to check both
repositories. Use `make check-pinned` to test the specific utility
commit recorded by this toolkit. See [the build and execution guarantees](docs/review-milestones.md)
for the interface review, the scope of the emitted file proofs and the
assumptions behind native execution. The Linux builds use Clang and
GNU binutils.

[Review milestones A through E](docs/review-milestones.md#review-index)
track the 30 review issues. Run `make tools` for the
[interactive prover and release replay](docs/proof-sessions.md).
[Standalone file certificates](docs/proof-sessions.md#standalone-file-certificates)
check execution, memory, [loop](docs/proof-sessions.md#replay-a-loop-from-ir)
and [scan claims](docs/proof-sessions.md#replay-a-buffered-reader-from-ir)
using just the specification, IR input and evidence. The loop proof
covers arbitrary finite paths. The scan proof checks a buffered reader
across all legal short reads for the empty invocation and
[selected argument vectors](docs/proof-sessions.md#check-argument-dependent-scans).
[Reviewed driver replay](docs/proof-sessions.md#check-a-complete-scan-driver)
uses the ML source and exact emitted file together to cover every
in-range argument vector, repeated operands and early exits for eligible
readers. Native execution remains conditional.
The [request theory](libraries/devices/Request.spec) illustrates
user-defined device transitions. [API bindings](docs/logical-apis.md#finite-api-bindings)
check finite provider traces. The
[program link](docs/logical-apis.md#check-a-program-against-a-device)
checks a program's established call sequences against the exact emitted
file and [one or more device contracts](docs/logical-apis.md#compose-independent-devices). Native conformance remains an assumption.
The [memory function](examples/views/) uses typed ML calls to access
overlapping views. Its [proof](docs/memory.md#checking-source-memory-functions)
covers results and cleanup in the memory interpreter at two inputs.
[Emit](examples/emit/) checks a loop that writes to stdout and updates
a heap counter. Its [three cases](docs/memory.md#mixing-memory-and-streams)
include a refusal on the second write. Run `make views emit` for
[checked LLVM emission](docs/memory.md#checked-heap-lowering) and
Linux binaries. The proof ends at the decoded IR for the proved cases.
Use `make test-heap` for separate native tests.

Write [R theories and program proofs](docs/reasoning-programs.md) in
Gnosis. [Initial](examples/initial/) checks the output request and
return status of an ML entry for every argument matching the specified
patterns and each listed schedule. It uses the general execution
interface. No program-specific Lean file is needed.

Run `make buffers` to check and build the [four-file buffer
example](docs/buffer-workflow.md). Starting from an empty heap, the
program retries the first allocation and handles failure of the second.
Every legal return leaves no live buffers. The proof also checks that
both outcomes occur. Permanent refusal can keep the program running.
[Entry safety](docs/entry-safety.md) covers every evaluation depth and
every legal reply. Whole-entry replay currently supports a finite set of
heap states and local values. The utilities still use narrower contracts.

The [active work](docs/roadmap.md#language-first) is embedding the
programming language in SL. [Statement execution](docs/statement-execution.md)
now covers the stream subset, including lexical mutation and early
returns. SL derives all pure operator results. Lean proves agreement
with the executable interpreter. Both utility builds check that every
linked source function is in this subset. A separate [service query](docs/statement-execution.md#service-steps)
also checks buffer lifetimes, reads, byte access and partial writes.
It covers the cat entry after operand selection and the wc reader loop.
[Argument reads](docs/statement-execution.md#argument-access) now use
an immutable vector. Both utilities require [specific entry executions](libraries/cli/README.md#required-entry-executions)
in ordinary builds. [Symbolic paths](docs/symbolic-paths.md) add
entry proofs for families of inputs and response choices.

The first downstream utility is a [Linux stream-copy program](docs/stream-copy.md).
Use `make linux-tools` for the compiler, verifier and Linux runtime.
The separate utilities checkout builds `cat` from ML-style Gnosis source.
The default build checks the [source guarantee](docs/stream-copy.md#what-a-checked-build-guarantees)
for every admitted finite session and passes the same program to LLVM
generation. Run `make prove-cat` for the proof alone or `make replay-cat`
for the separate test schedules. The [prefix theorem](docs/stream-copy.md#finite-prefixes-and-progress)
covers interrupted interactions and conditional progress. The
[write loop proof](docs/stream-copy.md#write-loop-certificates) permits
different cursor algorithms. Lean can [reuse the checked client](docs/stream-copy.md#reusing-a-checked-client)
when replacing an inline writer or a [separate ML function](docs/stream-copy.md#imported-writer).
The [two-module example](tests/integration/stream-client/Makefile)
checks both LLVM texts against the linked source. Its [Gnosis proof](tests/integration/stream-client/Copy.proof)
proves byte accounting by induction. The [compiler proofs](docs/stream-copy.md#numbered-blocks-and-finite-frames)
preserve stream requests and exit status through symbol lookup,
machine words, numbered blocks and finite local frames. The LLVM
printer selects [typed scalar instructions](compiler/README.md)
from block operations. The [flat instruction runner](compiler/README.md#flat-layout)
preserves the structured request tree in both directions up to timeout.
The [file interpreter](compiler/README.md#decoded-file-execution) reaches
the same completed event lists and return words from emitted text.
Typed service replies exclude model faults at the i32 entry. Native LLVM
execution and deployed runtime refinement remain open.

[Gnosis.Cli](libraries/cli/README.md) lets applications declare
commands, options and named operands together. Both utilities generate
`--usage`, `--help` and argument checks from their declarations. The
[nested command example](tests/integration/Commands.impl) shows how
to dispatch on a selected path. [Gnosis link proofs](docs/linked-proofs.md)
connect the reviewed grammar to the linked option loop for all
successful leaf invocations within the argument bounds. The copy
client also proves selection and execution through its driver for
every admitted copy session in range. [Command exits](docs/cli-exits.md)
check display and rejection through nested dispatch with independent
byte failures. [Successful dispatch](docs/cli-exits.md#successful-dispatch)
reaches named operand slices. [Argument adapter](runtime/README.md#argument-adapter)
proofs cover selection and byte reads under explicit startup assumptions.

Run `make retry` for a [finite protocol](docs/protocol-loops.md)
whose invariant is written in Gnosis. It covers unboundedly many
finite retries and checks every declared reply at each request.
Run `make refusals` for an unbounded logical count represented by an
i32, calls to linked helpers and a checked buffer lifetime.
Run `make tallies` for [equations on independent counts](docs/protocol-loops.md#compare-counts-at-a-join)
and a live buffer across output retries. Run `make frames` for
[one helper proved once and used by two callers](docs/helper-contracts.md)
with different handle arguments and retained buffers.
Run `make relay drain` for [successive calls and input](docs/helper-input.md).
Relay counts failed byte requests. Drain reads until EOF or error and
releases the buffer on either exit.
Run `make copy` for [ordered byte output](docs/byte-windows.md).
A short read uses a byte helper. A partial write retries the unsent
suffix. The Gnosis proof checks every payload and the accepted bytes
on success and error. In the [file interpreter](compiler/README.md#decoded-file-execution)
with the modeled services, every completed copy trace follows the
checked protocol. It releases all buffers. The [converse proof](docs/byte-windows.md#starting-from-the-file)
also establishes that completed runs exist. Native execution and
external delivery still require separate evidence.

The second utility, `wc`, uses the [buffered scan rule](docs/byte-scans.md)
to prove newline, word and byte counts across arbitrary read boundaries.
The source entry proof covers implicit stdin and one dash for every admitted
flag combination, including read and output failures. Allocation
refusal covers every admitted operand list. The [ordered fold](docs/stream-fold.md)
checks every nonempty suffix in range, including file errors, repeated
stdin, output failures, descriptor cleanup and modular totals.
Run `make pairs` for an [independent binary counter](examples/pairs/)
using the same induction rules. Native refinement remains open.

The [roadmap](docs/roadmap.md) plans two user-facing logical levels.
The linear specification logic describes resources and operations.
A small intuitionistic reasoning logic will let authors prove theorems
about arbitrary contexts, derivations and runs in Gnosis. Lean 4 remains
the metalogic that verifies both levels and their correspondence.

The [first reference theorem](docs/two-level-logic.md#first-reference-theorem)
is checked in Lean. The reasoning core has soundness, consistency and
cut elimination. The [internal tensor proof](docs/propositional-bridge.md)
is checked in higher-order R. All 21 propositional SL rules have two-way
correspondence with the R presentation, including explicit exchange and
the exact proof height. [Quantified SL correspondence](docs/indexed-replay.md#full-correspondence)
also holds for all 37 rules, in both modes, at any supplied signature.
The quantified theorem concerns proof existence without a height bound.

The [typed checker](docs/quantified-certificates.md) covers all 37 rules
of the quantified linear core. [Token replay](docs/indexed-replay.md)
is checked at a supplied signature. The current `logic-check` command accepts
propositional and first-order SL files and
[quantified SL files](docs/indexed-replay.md#quantified-files) with
`--quantified`. It also accepts [higher-order
reasoning proofs](docs/higher-reasoning.md) with `--reasoning`. This
separate R judgment includes generic names and mutually inductive and
coinductive definitions. Use [proof sessions](docs/proof-sessions.md) to construct
proofs and export evidence for independent checking.

## Build and check

Run these commands from the repository root with [Elan](https://github.com/leanprover/elan)
and GNU Make on your path. Elan reads `lean-toolchain` and installs the pinned Lean
release if needed. The current library has no external Lean dependencies.
Building the Linux runtime needs a C11 compiler. Building the separate
Linux utility also requires Clang on x86-64 Linux.

```sh
make             # build every implemented component
make check       # check ASCII, build, test proofs and native code, audit axioms
```

For Logic alone, run `lake build` or `make logic`. Use `make test` for the
regressions, `make audit` for the dependency report and `make clean` to remove
generated Lake output and runtime artifacts.

### Build and check the first application

With a sibling checkout of `gnosis-linux-utilities`, run

```sh
make -C ../gnosis-linux-utilities check
printf 'hello\n' | ../gnosis-linux-utilities/build/cat
```

The toolkit builds independently. The client Makefile checks its four
sources and imports before emitting LLVM IR.

## Components

| Directory | Responsibility | Status |
| --- | --- | --- |
| [logic](logic/) | Calculi, models and metatheory in Lean 4 | Specification reference, typed certificates and reasoning core checked. Internal specification proofs in progress |
| [prover](prover/) | Standalone replay and interactive proof construction | gnosis-prove exports R and quantified SL trees for logic-check |
| [language](language/) | SML-inspired language with operational semantics defined in the logic | Typed ML subset, SL API traces and stream statement agreement |
| [verifier](verifier/) | Deductive verifier connecting programs to the logic | Buffered copy proof for admitted sessions. General verification open |
| [compiler](compiler/) | Verified compilation to LLVM IR | Emitted subset interpreter checked. LLVM preservation open |
| [runtime](runtime/) | Runtime implementations of logical APIs, including explicit memory management | Linux runtime archive, unverified |
| [libraries](libraries/) | Reusable theories, data structures and logical APIs | Positive SL clause library, memory, RNG and stdout acceptance checked |

Libraries keep related `.spec`, `.bind`, `.impl` and `.proof` files together.
Component tests stay with their component. Application code and black-box
tests live in the separate utilities checkout. See the
[repository layout](docs/architecture.md#repository-layout).

## Planned Gnosis source files

Humans audit Logic specifications (`.spec`) and the bindings between
formulas and Language function signatures (`.bind`). AI agents can revise
executable code (`.impl`) and Prover proofs (`.proof`) without human
review. The planned verifier must check each revision against the audited
contracts. See [source files and review](docs/architecture.md#gnosis-source-files-and-review).

## Logical APIs

Logical APIs will be the common interface between verification and execution
for streams and standard I/O, files, sockets, memory, threads, synchronization,
networks and accelerators. Language's operational semantics and API models will
be defined inside Logic; Lean will justify the generic interpretation and
its metatheory. Verifier will reason about those models, Compiler will lower typed
calls through a specified ABI, and Runtime will provide implementations with
explicit refinement proofs, enforcement guarantees or conformance assumptions.

The [checked API fragment](docs/api-adequacy.md) relates typed API
histories to cut-free SL proofs. The replay checker is exact for a
given typed event list from a well-formed state.

The [logical API design](docs/logical-apis.md) covers asynchronous requests,
linear configurations, observable traces and heterogeneous execution. These
are architectural decisions and research proposals, not checked mechanisms.
See the
[future roadmap](docs/roadmap.md#future-logical-api-and-concurrency-program).

## Checked results

Logic proves soundness, [semantic completeness](docs/completeness.md),
cut elimination and consistency for propositional intuitionistic linear logic
with multiplicatives, additives and the exponential `!`. Lean proves that a
sequent holds in every algebraic model exactly when it has a cut-free proof.

The [combined typed nominal fixed-point kernel](docs/combined-inductive-kernel.md)
now includes actual inductive formulas and arbitrary invariant induction.
Independent resource soundness, cut elimination, consistency and conservativity
over the previous nominal calculus are checked. Its cut proof uses world-indexed,
equality-respecting continuation candidates and has no dependency on an earlier
cut theorem. The sequent `one & p |- !p` remains underivable. Completeness for
the current pointwise resource models is proved impossible; generalized
algebraic completeness for that primitive kernel remains separate from the
[combined encoding result](docs/combined-algebraic-completeness.md) below.

The [impredicative quantified core](docs/quantified-core.md) separately checks
soundness and cut elimination for predicate binders, shared nominal blocks,
assumed equality/freshness and [general equality rewriting](docs/quantified-equality.md).
Its [encoded signed induction](docs/quantified-induction.md) now captures those
predicate binders, with fold, unfold, invariant induction, nested parameter
variance and supported semantic leastness checked in the same core. The [simultaneous extension](docs/quantified-families.md) also checks arbitrary
finite heterogeneous families and preservation of legacy equation meanings.
The [deep integration](docs/deep-legacy-embedding.md) now preserves every legacy
positive derivation as a cut-free quantified proof, preserves formula meanings,
and connects the existing recursive source compiler. The
[signed source elaborator](docs/signed-source-elaboration.md) now accepts every
existing positive template System, including nested captured double-negative
recursion, with checked source rules and resource agreement. An
[exact quantified positivity checker](docs/quantified-positivity-checking.md)
also checks direct core definitions with predicate binders and non-strict local
self-recursion. [Combined algebraic completeness](docs/combined-algebraic-completeness.md)
now equates validity in mixed-history linear doctrines with full and cut-free
derivability, including predicate binders, shared generic blocks, equality and
encoded induction. See the [completion boundary](docs/roadmap.md#current-completion-boundary)
and [detailed proof record](docs/logic-milestones.md).

The first-order calculus also has checked resource soundness and cut elimination
for typed universal and existential term quantification. It has
[semantic completeness for indexed linear algebras](docs/first-order-completeness.md). See the
[first-order proof](logic/Logic/FirstOrder/Cut.lean).

A separate [finite-list judgment](docs/list-induction.md) supports linear
induction on ListOf, with checked cut elimination and resource soundness.
The [finitary list calculus](docs/finitary-list-induction.md) establishes
these results with a single generic cons step for an unknown list.
[Positive declarations](docs/positive-declarations.md) extend this method to
freely generated datatypes and predicates defined together on their children.

The [nominal prefix calculus](docs/nominal-prefix.md) has typed ordered
histories, cofinite generic quantification, freshness and equality rewriting,
with checked soundness and cut elimination. Induction also covers
[mutually recursive datatype families](docs/positive-declarations.md#mutually-recursive-datatypes),
including trees whose nodes contain forests.

For example, `A |- A & A`
offers a choice of two uses of A. Spending both at once would require `A |- A ** A`.
The token model refutes this for every atom. It also rules out discarding an atom
and deriving `zero` from the empty context. An explicitly reusable assumption
supports both `!A |- A ** A` and `!A |- one`. Promotion requires that every
assumption already be reusable.

The [resource semantics](logic/Logic/Semantics/Resource.lean) distinguishes
discarding from copying. One disposable token can pay for p or be thrown
away. It cannot pay for two copies. Lean verifies that this
[countermodel](logic/Logic/Semantics/Budget.lean) refutes both
`one & p |- !p` and `one & p |- p ** p`. The earlier exact models, including
the [exclusive slot model](logic/Logic/Semantics/Slots.lean), remain
special cases. Every resource model gives an algebraic model. Resource models
alone validate additive distributivity, which the calculus cannot derive.
The [six-element algebra](logic/Logic/Semantics/Diamond.lean) shows why
the completeness theorem needs a wider class.

The [certificate library](docs/certificates.md) supplies executable
propositional and typed first-order tree and reference checkers with proven
soundness and completeness, plus verified tree-to-reference export and checked
operations for applying saved theorems. Certificates can be saved as ASCII JSON
and checked against a separate expected-sequent file:

```text
lake exe logic-check logic/Examples/Certificates/identity-claim.json logic/Examples/Certificates/identity.json
lake exe logic-check --first-order logic/Examples/Certificates/first-order-claim.json logic/Examples/Certificates/first-order.json
```

The root `make` builds the library and checker; `make check` also runs the
proof regressions, command-line tests, ASCII check and axiom audit.

[Generic quantification inside linear formulas](docs/nominal-connectives.md)
now supports several designated nominal sorts and simultaneous opening of
arbitrary finite groups of generic assumptions. Soundness, cut elimination,
first-order conservativity and concrete countermodels are checked. The
[scoped nominal calculus](docs/scoped-nominal-logic.md) now combines these
binders with ordered histories and legal proof substitution. The stronger
[equational nominal calculus](docs/equational-nominal-logic.md) now proves
general formula-level equality transport and freshness-constraint elimination,
with soundness, cut elimination, conservativity and concrete countermodels.
The [supported higher-order model](docs/nominal-higher-order-model.md) now
resolves the full function-space obstruction: arrow values have finite support,
with checked lambda substitution, beta/eta laws, quantified resource soundness,
ordered history substitution and coherent name-bag observations. The
[combined higher-order nominal calculus](docs/higher-order-nominal-logic.md)
now has checked inference rules, general equality transport, independent
soundness, cut elimination, consistency and propositional conservativity.
[Supported least fixed points](docs/supported-fixed-points.md) provide a
checked semantic foundation for positive definitions. The
[typed predicate foundation](docs/predicate-induction-foundation.md) now
checks substitution, functorial proof transport, invariant obligations and
finite induction-cut reductions. A counterexample rules out finite
semantic exhaustion for universal recursion. Typed inductive formula binders
are now integrated in the new kernel. [Typed predicate templates](docs/predicate-templates.md)
now provide general formula-valued substitution, including negative positions
and parameterized inductive bodies, with cut-free sequent transport and
independent semantic variance. [Simultaneous definitions](docs/simultaneous-definitions.md)
now have supported least-fixed-point semantics, Bekic decomposition and
kernel-checkable mutual invariant obligations. [Predicate candidates](docs/predicate-candidates.md)
now give cut-independent template proof transport, simultaneous invariant
continuations and checked representations of concrete cyclic families.
The [simultaneous inductive kernel](docs/mutual-inductive-kernel.md) now adds
actual heterogeneous family calls and simultaneous induction, with independent
resource soundness, candidate representation, cut elimination and consistency.
Its family representation proof uses the actual rules and no earlier cut
theorem. The previous single-definition kernel embeds with proof mode preserved.
[Dependent nested blocks](docs/dependent-nesting.md) now compile into this
calculus with checked fold/unfold, induction, cut-free regrouping and independent
resource semantics for any finite hierarchy of strictly positive families.
The [template bridge](docs/simultaneous-template-bridge.md) now accepts these
new formulas in every existing template constructor, with checked variance,
substitution, cut-free proof transport and independent semantic agreement.
The [specification compiler](docs/specification-lowering.md) now translates
supported strictly positive families, supplied predicate parameters and a
captured local fixed point into actual kernel calls. Source induction rules
and independent least-fixed-point semantic agreement are checked. Unsupported
inputs are rejected explicitly; positive variance alone is insufficient for
the direct translation.
The [contextual extraction extension](docs/contextual-extraction.md) now
supports groups of captured local definitions inside equation contexts,
including beneath tensor and nominal binders. Source induction, resource
meaning and independence from local declaration order are checked.
The [automatic pass](docs/automatic-extraction.md) discovers those local
definitions in supported template-family equations, with exact source
reconstruction and checked source rules and semantics. The
[recursive extraction extension](docs/recursive-extraction.md) now processes
captured local bodies to arbitrary finite depth, with typed dependency chains,
exact reconstruction, source induction and independent resource agreement.
It includes every input accepted by the earlier automatic pass.
The [positive fixed-point extension](docs/positive-fixed-points.md) now adds
non-strict positive recursive bodies, including `(X -o A) -o B`, with
independent soundness, cut elimination, consistency, source elaboration and
finite dependent block nesting. Existing strict derivations embed with
unchanged resource meaning. The quantified core, deep bridge and
[signed source elaborator](docs/signed-source-elaboration.md) now integrate
predicate quantifiers and every existing positive template System. Combined algebraic completeness for the subsequent quantified encoding is
now [checked](docs/combined-algebraic-completeness.md); reverse conservativity
to the primitive positive calculus remains separate. The full logic is not complete.

The [predicate-world foundation](docs/predicate-worlds.md) now checks shared
term/predicate/name scopes, supported substitution and predicate-binding
semantics. Concrete ownership countermodels show why declaration order matters
and why predicate universal quantification cannot freely commute with `nabla`.
Object predicate rules and their cut proof are supplied by the quantified
calculus below.

The [predicate-binding syntax](docs/predicate-binding.md) now provides typed
binders, open formula-valued replacement and executable action by syntactic
world substitutions. Literal composition, eigenvariable lifting and term/predicate
instantiation equations are checked independently of resource semantics and cut.
Their resource meanings and scope preservation are also checked.
An additional signature-support condition is explicit and inhabited; concrete
counterexamples refute omitting it from fresh lifting. The new
[quantified development core](docs/quantified-core.md) has explicit inference
rules, derivation substitution, independent soundness and general cut
elimination. The candidate proof checks impredicative replacement, adequacy
and reflection; its principal theorems use only `propext` and `Quot.sound`.
It now also checks [shared generic blocks and history-generated facts](docs/quantified-nominal-facts.md),
including soundness and cut elimination with those rules. Its
[assumed-fact extension](docs/quantified-assumed-facts.md) checks finite fact
entailment, contradiction, persistent tests and a side-world interface with
conditional soundness, cut and transport. [Equality congruence](docs/quantified-equality.md) through arbitrary predicate
parameters and every binder now has independent soundness and candidate cut
elimination. [Encoded signed induction](docs/quantified-induction.md) now checks
constructor introduction, unfolding, induction and supported semantic leastness
with captured predicate parameters and nested definitions. These are derived
rules of the same quantified core. The [family extension](docs/quantified-families.md) adds simultaneous rules and
semantic leastness, preserving legacy equation meanings. The [deep embedding](docs/deep-legacy-embedding.md) now transports every old
positive derivation and the existing compiler outputs into the core. The
[signed source elaboration](docs/signed-source-elaboration.md) extends compilation
to all existing positive source trees, preserving their original resource
semantics and deriving cut-free source rules. [Combined algebraic completeness](docs/combined-algebraic-completeness.md)
is now checked for an independent mixed-history doctrine class. The full
typed quantified core also has executable cut elimination.

[Propositional cut elimination](docs/certificate-cut-elimination.md)
and [first-order cut elimination](docs/first-order-cut-elimination.md)
produce independently checkable cut-free trees for the original claim.
Both support saved theorems and reference tables. The first-order API
also supports typed substitution across variable scopes. General cut
elimination on the separate nominal and inductive certificate formats
remains open.

General first-order round-trip proofs cover the typed-to-raw encoding used by
these documents; JSON text round trips still have regression coverage only.
The [inductive certificate checker](docs/inductive-certificates.md) additionally
checks positive and mutually recursive datatype proofs, with soundness,
completeness and cut-free certificate existence. Its API currently takes
typed Lean values.

[Nominal prefix certificates](docs/nominal-certificates.md) now check freshness,
generic quantification and equality rewriting, with soundness, completeness
and cut-free certificate existence. Checked proof plans compose applications
and legal history substitutions while preserving the linear context.
[Reference tables](docs/nominal-reference-certificates.md) export all this
evidence and support checked sharing and composition, with soundness,
completeness and cut-free certificate existence. These APIs take typed Lean
data; nominal text formats remain open.

The [higher-order term foundation](docs/higher-order-terms.md) adds typed
lambda terms, type constructors and explicitly instantiated polymorphic
constants. Lean checks substitution, beta/eta conversion soundness, beta
confluence and strong normalization. Total beta normalization and a complete
beta-equivalence checker are executable and proved correct. The
[higher-order linear fragment](docs/higher-order-linear.md) now embeds terms
modulo beta/eta conversion as atoms under all propositional connectives,
with resource soundness, cut elimination and checked theorem application.
The [quantified extension](docs/higher-order-quantifiers.md) adds universal
and existential binders over all simple types, including arrows, under every
connective and bang. Resource soundness, cut elimination, consistency and
propositional conservativity are checked.
[Indexed algebraic completeness](docs/higher-order-completeness.md) is now
checked too; the pointwise resource models form a proved incomplete subclass.
[Uniform observation templates](docs/observation-substitution.md) support
resource-formula replacement under binders with checked proof transport and
semantics. Dependent nesting is now checked for strictly positive finite
block hierarchies, and predicate templates accept the resulting formulas.
The later combined core checks impredicative predicate quantification and
signed recursive-family elaboration. Lean also proves strong normalization
and confluence for beta/eta term reduction and completeness of the
executable conversion checker.
[Full typed quantified certificates](docs/quantified-certificates.md) now
have executable checks, soundness and coverage proofs for every core rule.
Executable transport, occurrence-sensitive commuting conversions and a bounded
cut reducer are checked too, including exponential weakening/contraction,
shared-name principal cuts and finite pure-evidence substitution. Success
returns an accepted cut-free certificate for the original sequent. Producer
rewriting and cut-free identity expansion are checked too.
[World transport](docs/reducibility-candidates.md#checked-certificate-transport)
preserves and reflects bounded success, termination and candidate membership
on accepted images.

**Proof checking does not require cut elimination or a particular rule
order.** `Tree.check` accepts valid full certificates containing cuts.
For a cut-free certificate of the same sequent, use [`Tree.eliminateCuts`](docs/quantified-certificates.md#total-executable-cut-elimination)
with evidence of acceptance, or `Tree.tryEliminateCuts` to check the
input first. The search fallback can be very slow. [Innermost cut elimination](docs/quantified-certificates.md#termination-of-innermost-cut-elimination)
terminates and gives the same result in every allowed order.

[Optional eager inversion](docs/quantified-certificates.md#optional-eager-inversion)
checks whether a proof exhausts invertible rules before each choice.
Termination of sweeps alone, unbounded production of eager proofs and
a decoder for external certificate data remain open.
The specification parser is deferred.

Use only characters directly available on a standard English keyboard
throughout the project. For example, `A -o B, A |- B` applies
a linear implication, and `A, B |- A ** B` introduces tensor. Run `make ascii`
to check the source and documentation.

Start with the [inference rules](logic/Logic/Derivation.lean) and
[example proofs](logic/Tests/Regression.lean). The [logical design](docs/logic-design.md)
explains the proofs and open questions. See the [architecture](docs/architecture.md)
for component boundaries and the [roadmap](docs/roadmap.md) for further work.
