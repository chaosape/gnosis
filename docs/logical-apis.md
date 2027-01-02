# Logical APIs, asynchronous I/O and concurrent execution

## Status and scope

The [checked API fragment](api-adequacy.md) covers positive recursive
clauses over tree data, independent family linking, and a partial
commutative monoid model of exact resource claims. The first SL theory
covers the allocator, heap cells, a scripted RNG and stdout acceptance.
Lean checks typed step and trace adequacy, replay and passive framing
for this theory. [SL program control](api-adequacy.md#what-the-program-proofs-establish)
covers control paths, scoped locals, signed tests and stream replies
in the [Linux stream client](stream-copy.md). The model uses
monotone numeric identities. General nominal
support, full program correspondence, concurrent agents, asynchronous
I/O and native implementation refinement remain research tasks.

Examples below use ASCII design notation. For the actual clauses see
[Libraries.Api.Services](../libraries/Libraries/Api/Services.lean).

Logic already has checked logical soundness and cut elimination for the
combined quantified core, encoded positive induction, and completeness for
the stated generalized algebraic model class. Those results are prerequisites,
not proofs of the mechanisms below. See the [current roadmap](roadmap.md),
[logical design](logic-design.md) and
[combined completeness boundary](combined-algebraic-completeness.md).

Define transitions in the specification logic. Use the
[reasoning logic](two-level-logic.md) for general theorems about
configurations and executions. Lean checks the underlying metatheory.
The [abstract frame experiment](context-shape.md#checked-results-about-transitions)
checks generic conditions and counterexamples. Relating internal transition
definitions and the chosen resource interpretation to that theorem is
[proposed work](roadmap.md#6-define-execution-and-prove-a-termination-example).

## Finite API bindings

A [finite API theory](../verifier/Verifier/ApiTheory.lean) declares
typed operations, ground events, states and allowed transitions. The
[request contract](../libraries/devices/Request.spec) has an exclusive
state per device. It admits submission failure, arbitrary polling,
successful completion and failed completion. The R proof checks a
state invariant and two possible paths. The paths are examples. They
give no deadline for completion.

### Check a finite provider

The [binding](../libraries/devices/Request.bind) associates the
contract with a second [model](../libraries/devices/Poller.spec).
Run from the repository root after `make tools`.

    wf=.lake/build/bin/gnosis-workflow
    a=libraries/devices/Request
    b=libraries/devices/Poller
    "$wf" --api "$a.spec" "$a.bind" "$a.proof" --provider "$b.spec" "$b.proof"

Each `bind` line maps an API operation to a provider operation. Each
`state` line maps a provider state to an API state. The two directions
let the provider have a more detailed state space. For example, the
provider's `queued` and `working` states both mean `pending`.

[Refines.initial](../verifier/Verifier/ApiBinding.lean) covers every
finite provider path from the provider's starting state. The mapped
path starts at the contract's initial state, preserves the arguments,
reply and order of every event, and ends in the mapped state. The check
requires complete matching signatures and a corresponding contract step
for every provider step, including ones outside the example paths.
`Refines.safe` transfers any established state invariant along this
map. `Refines.framed` preserves an arbitrary disjoint device store.

The provider can omit allowed behaviors. In particular, trace inclusion
alone allows a stalled provider. It does not transfer existential path
claims from the contract to the provider. The provider proof establishes
its own success and failure examples. Both models are finite transition
tables. No code is emitted or run by this check.

### Check an external stream binding

    a=libraries/devices/Indicator
    .lake/build/bin/gnosis-workflow --api "$a.spec" "$a.bind" "$a.proof"

The [indicator binding](../libraries/devices/Indicator.bind) explicitly
selects `external Gnosis.Stream`. The checker looks up the real stream
operation, checks argument order, widths and return type, and reports
its runtime symbol. The example describes writing byte 65 to handle 1
and includes a refusal followed by a retry. It makes no prediction about
which reply the operating system will supply.

`External.trace` requires a relation between the concrete and abstract
states. The initial states must be related and every concrete call from
a related state must have a matching modeled step with the same
arguments and result, preserving the relation. This is an **external
assumption**. In this example it limits the caller to the modeled
request and requires the declared reply behavior. Matching a signature
does not prove this premise. The check neither installs an implementation
nor proves the native operation correct.

### Check a program against a device

The [initial program](../examples/initial/initial.impl) asks to write
the first byte of its last argument. Its execution proof covers both
acceptance and refusal for prefixes starting with A. Check that these
calls follow the indicator contract and that the emitted file matches.
Run from the root after `make tools`.

    wf=.lake/build/bin/gnosis-workflow
    a=libraries/devices/Indicator
    p=examples/initial/initial
    mkdir -p build
    "$wf" --build "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/initial.ll
    "$wf" --api "$a.spec" "$a.bind" "$a.proof" --program \
      "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/initial.ll

For an execution or memory section alone, [standalone device replay](proof-sessions.md#check-service-paths-against-device-theories)
checks the service paths against one or two independently supplied IR
files without reading the application sources or proof script.

For each fact selected by `establish`, the entire service schedule
must follow a path from the device's initial state. Initial argument
probes have a separate check against the immutable argument vector.
Every subsequent call must match the operation, arguments, reply and
position in the path. For example, changing the indicator's refusal
code to -2 still permits the indicator's own retry proof. It breaks the
program link because the program's refusal case uses -1.

[External.accepts_iff](../verifier/Verifier/ApiSchedules.lean) proves
that the matcher accepts exactly the schedules with such a path. It
works backwards from the last call and keeps every possible prior state.
This handles nondeterminism even when the first matching edge reaches
a dead end. A separate work limit can reject a large search before it
starts. With c calls, n edges and k bound operations, the checker
requires `c * (n + 1) * (n + k + 1) <= 1048576` per schedule.

`ProgramLink.claims` reuses the submitted R proof with the source
execution, file behavior and device path proved for the same facts.
For each established case the result covers every matching argument
vector under the stated replies. `ProgramLink.invoked` gives at least
one nonempty device trace with the same probes and calls in the source
and interpreted file. A proof of an argument-only case cannot establish
device use, even if unused definitions mention the device.

### Check every finite path through a loop

The [retry program](../examples/retry/retry.impl) writes OK and a
newline. Its [device model](../examples/retry/output.spec) advances
only when a byte is accepted. A refusal permits a retry of the same
byte. Use the same command with the program's loop proof.

    make retry
    a=examples/retry/output
    p=examples/retry/retry
    .lake/build/bin/gnosis-workflow --api "$a.spec" "$a.bind" "$a.proof" \
      --program "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/retry.ll

For each established loop, the verifier computes a relation between
protocol states and device states. The names can differ. It starts
with all candidate pairs and removes pairs that fail either condition.

1. At a protocol exit, the device must allow the calls after the loop.
2. For every outgoing protocol edge, the device must have a path with
   exactly those calls and replies to another related pair.

The checker rechecks both conditions on the final relation. The calls
before the loop must lead from the initial device state to a state
related to the loop entry. [Simulation.sound](../verifier/Verifier/ApiLoop.lean)
then covers every finite path to exit, including any finite number of
refusals. The simulation requires a suitable device path for each edge.
It permits other device behavior. Finding a simulation is sufficient
for this inclusion. Failure to find one does not refute inclusion.

`checkProgramLink` checks both the execution and loop sections against
the same device binding, program and IR file. It preserves the R
conclusions. At each established loop fact, the source and interpreted
file have the specified calls and return status for every in-range
argument vector and every finite protocol path to exit. The calls
also form an allowed device trace. This says nothing about eventual
success when the environment can refuse forever.

The [regression](../tests/integration/release.sh) repeats the check
with a countdown implementation. Changing the device to reset after
refusal of the newline still permits its own example and the program's
successful example. It fails the loop check because the device could
then reject the next newline request.

The command accepts the standalone `executions` workflow with optional
loop proofs and external stream bindings. It limits simulation
work using the numbers of candidate pairs, edges, calls and operations.
The bound limits checking cost. It places no bound on the number of
loop iterations in the theorem.

### Compose independent devices

    make tallies
    wf=.lake/build/bin/gnosis-workflow
    a=libraries/devices/BufferSlot
    b=libraries/devices/Newline
    p=examples/tallies/tallies
    "$wf" --api "$a.spec" "$a.bind" "$a.proof" \
      --api "$b.spec" "$b.bind" "$b.proof" \
      --program "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/tallies.ll

[BufferSlot](../libraries/devices/BufferSlot.spec) allows failed attempts
to acquire an eight-byte buffer, one acquisition of token 1 and release.
[Newline](../libraries/devices/Newline.spec) permits repeated refusals
before a successful newline on stdout. The [program](../examples/tallies/)
acquires, sends and releases in that order. Each established finite path
has exactly the modeled calls and replies in the source, file interpreter
and a joint run of the two devices. The loop includes arbitrarily many
finite retries at either stage.

Use one `--api` group per contract. Namespaces must be distinct. Each
stream operation must have exactly one owner when used, and no two
bindings may cover the same operation. Each device must participate in
at least one established execution. For loop checks the verifier projects
each edge and the surrounding calls onto each device, retaining even
edges with empty projections. [Product.interleave](../verifier/Verifier/ApiProduct.lean)
reconstructs a single path in original order. At each call the owner
takes its transition and every other state stays unchanged.
`Checked.claims` preserves the R conclusions. `Checked.invoked` supplies
the use witness for each device.

This product cannot split one operation by descriptor or express
interference between the devices. Arbitrary SL device definitions,
unlisted replies, concurrency, progress and native conformance need
separate work.

## Established architectural decisions

These are decisions about the intended architecture, not checked theorems.

- A logical API is the common contract between verification and execution.
  APIs cover standard I/O, files, sockets, allocation and deallocation,
  threads and synchronization, network interfaces, graphics cards and other
  accelerators, and additional devices or computational systems.
- API-specific abstract operational semantics are theories defined inside
  Logic using typed terms, higher-order and predicate quantification,
  general-purpose nominal identities, equality, freshness and admissible
  inductive definitions. A new API must not extend the trusted logical kernel.
- Verifier reasons against these models. Compiler lowers typed API invocations
  to a specified ABI. Runtime supplies the corresponding implementations.
  Prover checks proofs against Logic; it does not trust an API's claims.
- Language's operational semantics will also be defined inside Logic, using
  the common execution framework. This replaces the earlier plan for a
  separate authoritative operational semantics defined directly in Lean.
  Lean remains the metalogic that justifies the framework and its interpretation.
  Language retains its independent Hindley-Milner style type system. Linear
  capabilities are specification resources, not a requirement to add linear types or ownership restrictions
  to the programming language. Aliasing remains permitted.
- Operations may be asynchronous. Submission, completion and the transfer of
  resources are separate modeled actions. Synchronous interfaces can wait
  for completion using the same mechanism.
- CPU threads and external devices participate in a common execution model.
  Start with nondeterministic scheduling and sequentially consistent shared
  memory; weaker memory models require a later explicit development.
- Implementations may be native, simulated, deterministic for testing,
  recorded/replayed, remote, or composed from lower-level logical APIs.
  Interchangeability requires an appropriate refinement result.
- A specification is not evidence of implementation conformance. Verified,
  enforced and assumed conformance must remain distinguishable.
- Humans audit the Logic theory in `.spec` files and its mapping to typed
  Language functions in `.bind` files. AI agents can revise `.impl` and
  `.proof` files autonomously under the
  [source review policy](architecture.md#gnosis-source-files-and-review).

The [first stream client](stream-copy.md) distinguishes failure to
acquire a buffer from a later error while the buffer is live.

## Proposed API definition package

A package should give the following data and proof obligations. The concrete
package format and source syntax remain open.

| Part | Intended content |
| --- | --- |
| Typed interface | Operation identifiers, argument and result types, explicit error results, and type instantiations |
| Abstract state | State spaces, initialization predicates and hidden representation choices |
| Names | Nominal sorts and identities for objects, requests, threads and devices, with scope and lifetime conditions |
| Resources | Linear capabilities, permissions, resource ownership and any justified reusable observations |
| Contracts | Preconditions, postconditions and ownership transferred on each outcome |
| Behavior | Permitted transitions, events, environmental choices, failure and cancellation behavior |
| Invariants | Well-formed configurations, representation relations and admissible recursive predicates |
| Guarantees | Separately stated safety, progress, deadlock, fairness, termination and liveness properties |
| Implementation interface | ABI mapping, model version, abstract/concrete state relation and conformance category |

A reusable contract or transition definition must not make its represented
state reusable. Copyable handles and nominal identifiers are not themselves
authority to read, mutate, complete, join or free an object. Each operation
must obtain the capabilities that justify its effects.

The objective is one Lean-justified interpretation of well-formed API theories,
instantiated by device definitions inside Logic. A new device should not
need a separately invented external Lean abstract semantics. It will still
need model-specific invariant proofs and, for a verified implementation, a
proof connecting its concrete code or machine model to the internal theory.
Generic metatheorems do not discharge those implementation obligations.

Language evaluation, continuations, mutable state and interactions with API
agents will be specified by internal theories using that same machinery.
The authoritative abstract executions of a Language program come from these
definitions, not a second language semantics maintained in parallel in Lean.
The Lean development must give the generic framework a precise interpretation,
prove adequacy of the object encodings, and justify the bridge from Logic
proofs to claims about all interpreted executions. Defining a transition
predicate does not discharge that bridge. Program-specific verification rules
and compiler refinement must be proved against the interpreted internal
language theory. Concrete target-machine and runtime implementation models
are still needed for the corresponding refinement proofs.

Keep language-specific theories with Language and implementation-specific
material with their components. The generic Logic calculus must not depend
on Language syntax, a device vocabulary, LLVM or Runtime code. No semantics is
implemented by this architectural choice.

## Proposed operational foundation

Investigate an API-indexed family with the generic signature:

```text
Step : State -> Event -> State -> o
```

Here `o` denotes an object proposition, not Lean's `Prop`. The API index may
be an explicit argument or a module parameter. `State` and `Event` are typed
object data; taking arbitrary Logic formulas as term arguments is not an
implicit feature. An encoding of configurations and their resource assertions
must be defined and proved adequate.

An executing configuration should be representable by a finite multiset of
linear facts. Its resource assertion could have the shape:

```text
Exec(t1, p1) ** Exec(t2, p2) ** Cell(a, v) ** Stream(s, h) ** GPU(g, q)
```

Tensor here is written `**`, following the project convention. Repeated facts
are repeated occurrences, not a set. List representations are acceptable only
with permutation-invariance proofs; neither execution nor matching may depend
on incidental list order. The shared ordered nominal declaration history is
distinct from this exchangeable resource multiset.

There are three different judgments to keep separate:

```text
G |- A                  ordinary logical derivability
P --event--> Q          one modeled operational transition
implementation refines model
                        a relation between concrete and abstract executions
```

One candidate is a typed syntax of transition clauses with an inductively
defined `Step` predicate and finite execution relation, encoded through the
existing admissible definition machinery. Another is a restricted focused
linear multiset rewriting interpretation. Investigate their correspondence
before choosing an executable presentation. In either case, definitions
specify permitted state changes; they do not assert arbitrary sequents
`P |- Q` or add `P -o Q` as an unproved globally valid law. Logical implication
alone has no event, scheduling or elapsed-execution meaning.

Defining `Step` can make a bad system describable without making the logic
inconsistent. Consequently, definition admissibility and operational invariant
preservation are separate obligations. Prove both the logical adequacy of the
encoding and that the particular API preserves its claimed invariants. Reusable
specification assumptions, where present, must be explicit and discharged by
definitions or implementation proofs, not registered as project axioms.

A proof that some `Step` or finite execution exists demonstrates one possible
behavior. Verification of safety must cover every transition permitted by the
model, including scheduling and environmental choices. Proof search must not
silently choose only favorable inputs or completions.

### Locality and composition

The desired frame-shaped theorem is conditional:

```text
P --event--> Q
----------------------------------------  compatibility and locality conditions
P ** R --event--> Q ** R
```

The theorem must identify the consumed and produced footprint, ensure both
source and target compose with `R`, preserve resource multiplicities, and
require any generated names to be fresh for the entire pre-step configuration,
frame, existing event parameters and relevant environment. The resulting
configuration and emitted event may refer to the new names in their common
extended history. A framed operation cannot test absence in the
entire configuration or mutate an unmentioned shared authority and still be
called local. Aliased handles must resolve to the same underlying state.

The [checked abstract examples](context-shape.md#two-counterexamples)
show the limit of this implication. The larger state can enable an extra
write or an infinite loop. For a passive frame, the checked sufficient
conditions require safety preservation, reflection of terminal states
and projection of **every** framed step to a local step with the same
event and a preserved frame. This transfers partial and total correctness.
It does not discharge API-4 for any concrete operation.

For concurrent verification, this existence-of-extension theorem alone is
insufficient. Also investigate projection of permitted combined executions,
preservation of safety under compatible frames, and stability of assertions
under specified interference. State rely/guarantee conditions where an
environment or another agent can change shared state. Synchronizing transitions
must account for all participating agents and transferred resources.

Reordering resource occurrences does not authorize reordering observable
events. Commutation of independent steps requires its own theorem and a stated
observation equivalence. Global traces can record execution order without
requiring every independent step to acquire one physical global log lock.

## Asynchronous request lifecycle

Use fresh request identities to relate invocation, progress and terminal
outcomes. A proposed protocol is:

| Phase | State and ownership obligation |
| --- | --- |
| Submit | Check arguments and precondition, create fresh request `r`, move the operation's resources to pending ownership |
| Continue or wait | Return a pending capability or record a suspended continuation; unrelated agents may execute |
| Execute | Device/environment steps update private state and may emit intermediate events |
| Complete | Record success, error or acknowledged cancellation, with the result and a defined resource disposition |
| Collect | Consume the appropriate completion capability, transfer returned resources and resume the waiter |

Illustrative events include `Submit(r, op, args)`, `Complete(r, outcome)` and
`CancelRequested(r)`. These names do not fix the eventual event datatype.
Requests must not be confused with their device, stream or thread identities.

Failure cases include rejection before submission, failure after partial
effects, timeout while work remains in flight, and loss of a remote response.
A cancellation request does not prove that execution has stopped. Completion
and cancellation can race; their winner, possible residual effects and cleanup
responsibility must be specified. Reclaiming a buffer requires proof that no
agent can still access it. Lost, duplicated or delayed physical notifications
must not produce duplicate logical results or release resources twice.

The protocol should prove at-most-once logical collection, not assume every
request eventually completes. Pending resources may remain owned by the
operation indefinitely unless stronger progress assumptions are supplied.
Blocking I/O, interrupts, GPU jobs, network requests, timers and thread
completion should instantiate this protocol. A synchronous wrapper performs
submission and waiting; its waiting semantics must still allow other agents
to run and must not add an eventual-completion assumption.

## First instances: streams and standard I/O

Standard input, output and error will be inherited handles of a
[generic stream API](roadmap.md#shared-stream-operations). Give
underlying streams nominal identities and separate logical handles,
access modes and permissions. Redirection can change a handle's binding.
Distinct handles can alias one stream or physical destination. An alias must
not manufacture a second independently mutable stream state.

Start with an idealized byte-sequence model: a successful read removes a
prefix of available input and a successful write appends its accepted prefix
to the interface's observable output history. This is a model to construct,
not a fact currently established about standard I/O.

The richer model must distinguish:

- Unknown input supplied by the environment, readiness, blocking and EOF.
  No available byte is not automatically EOF; EOF and errors are explicit
  outcomes. Input choices are universally covered by safety proofs.
- Requested length, actual read/write count and partial success. A retry
  must account for the accepted prefix so it does not duplicate output.
- Interface acceptance, buffered bytes, flush behavior and actual external
  delivery. `WriteAccepted(s, bytes)` does not imply `Delivered(s, bytes)`;
  delivery may fail or occur later. Flush guarantees depend on the API and
  destination and need not mean durable storage.
- Errors, closure, cancellation, handle lifetime, redirection and aliasing.
  Each terminal or partial outcome states who owns the remaining buffers.
- An ordered system trace with stream/request/agent identifiers. Separate
  per-stream histories cannot express all relevant cross-stream ordering.
  Acceptance order across stdout and stderr need not equal delivery order
  across independently buffered destinations.

A deterministic simulated stream is useful for testing particular schedules
and input sequences. It proves neither completeness of testing nor correctness
for every behavior of an operating-system-backed implementation.

In the [stream application](stream-copy.md), stdout is inherited.
A successful call accepts only its reported prefix. The next call
receives the remaining suffix. The logical model tracks the same stream
across retries and permits failure after partial output.

The [synchronous buffer query](memory.md#output-from-a-buffer) now
checks one such call using the shared byte memory model. The slice is
readable before and after the call. Only the accepted prefix enters
the history. The proof covers the remaining readable suffix, including
a failed attempt. Connecting this query to the native executable loop
remains open. The separate [Linux stream client](stream-copy.md) uses
this buffer query for every admitted finite source session within the
argument bound. Its descriptor trace distinguishes borrowed stdin from
opened files. Every write requests the pending suffix of the latest
read. Selected schedules also exercise the source interpreter in tests.

For input from a file or socket, the proposed dual operation requires a
writable range. A successful receipt of k bytes initializes just those
k positions. Existing bytes and initialization markers outside that
prefix stay in the frame. For asynchronous I/O, transfer the relevant
permission to a pending request. Restore it only when completion or a
confirmed cancellation rules out further device access. These are
design obligations for future APIs.

### Example of an audited stream operation

Consider the planned Language signature
`write : handle -> ptr -> size -> result size`.
Partial application captures values. The final call requires a live
stream capability and a readable range. The binding must relate the
count or error to the native result before converting it to a size.
The names below illustrate the four roles. A common filename stem is optional
in this example and the source grammar remains open.

| File | Responsibility |
| --- | --- |
| `stream.spec` | Define the allowed events of this call. On success with count `n`, the stream accepts exactly the first `n` bytes. Specify failure outcomes and prohibit extra writes by this call. |
| `stream.bind` | Map the handle to its nominal stream, the pointer and length to the owned byte range, and each return case to its logical outcome. |
| `stream.impl` | Implement the operation, for example using a simulated output buffer. |
| `stream.proof` | Prove that every permitted execution of this implementation satisfies the bound contract, including partial writes and failures. |

An agent may change the buffer representation and replace the proof. A
version that also copies the bytes to a diagnostic stream must fail
verification even if it returns the correct count. Allowing that extra
event would change the audited contract.

## Threads and synchronization

The illustrative Language interface remains ordinary polymorphic programming:

```text
spawn : (unit -> 'a) -> 'a thread
join  : 'a thread -> 'a
yield : unit -> unit
```

The following are operational sketches, with capabilities and ownership
annotations omitted for readability. They are not logical inference rules.
`K` is the parent's continuation and `u` is fresh for the shared world.

```text
Exec(t, K[spawn(p)])
  --spawn(u)--> Exec(t, K[u]) ** Exec(u, p)

Exec(u, return(v))
  --finish(u)--> Done(u, v)

Exec(t, K[join(u)]) ** Done(u, v)
  --join(u)--> Exec(t, K[v])
```

The full definition must split the parent's owned resources, transfer the
child's precondition to it, and retain a linear join capability for the
appropriate caller. Completion packages the result's owned resources; joining
consumes the capability and completion once and transfers that postcondition.
An unfinished join waits through the asynchronous protocol. Failure, abandoned
joins, detachment if supported, and result cleanup need explicit cases.
Copying a Language thread handle does not copy the logical right to join it.

All permitted scheduler interleavings under the initial sequentially consistent
model must satisfy the proved safety properties. `yield` permits scheduling;
it does not force a particular other agent to run or establish fairness.

Investigate mutexes with higher-order resource invariants, semaphores,
channels, barriers, atomic operations, fractional read permissions, dynamic
ownership transfer and shared memory. Fractional splitting needs a resource
algebra and recombination laws; ordinary tensor does not supply them by itself.
Read sharing cannot permit a writer or deallocator concurrently without a
proved protocol. Higher-order quantification alone does not justify arbitrary
self-referential lock invariants or opening an invariant across suspension.
Invariant admissibility, atomicity and interference rules require soundness
proofs. Weaker CPU/device memory models are a later phase with explicit memory
events and synchronization guarantees.

| Property | Distinct obligation |
| --- | --- |
| Safety | Every permitted reachable state/trace avoids the specified faults |
| Progress | Under stated readiness assumptions an agent can step, complete or be classified as legitimately waiting |
| Deadlock freedom | Exclude reachable global waiting cycles or other defined stuck configurations |
| Fairness | Specify which continuously or repeatedly enabled actions must eventually be scheduled |
| Termination | Every permitted execution in the stated class eventually returns |
| Liveness | A specified event or response eventually occurs under explicit environment/scheduler assumptions |

Linear accounting alone proves none of the last five properties. It also
does not, by itself, connect logical ownership to concrete memory safety.

## Heterogeneous agents and memory

Model CPU threads, GPU queues, network interfaces and other devices as agents
that share the transition/event framework. A GPU submission can transfer
buffer permissions to a pending job. Until synchronized completion, the host
may retain aliases but cannot justify conflicting access or deallocation.
Successful completion returns permissions and updated contents. Errors and
cancellation state separately whether access has ceased and which resources
can be recovered.

Preserve the distinction between an allocation identity, its possibly reused
address, typed views and overlapping byte ranges. Device mappings and handles
are additional views, not new allocations or duplicate ownership. Coherence,
DMA visibility, barriers and cache maintenance need explicit model conditions;
sequential consistency is an initial abstract assumption, not a claim about
physical GPUs or network hardware.

Composition should let a verified driver use lower-level APIs without adding
rules to Logic. A driver may hide internal events only through a justified
observation mapping that preserves the client's stated properties. Separate
drivers sharing a physical device must coordinate through a common ownership
and interference contract.

## Implementations and ABI

Runtime implementations may be operating-system-backed, simulated,
deterministic for tests, record/replay, remote, or defined by other API calls.
They need not expose identical internal states. Each supplies a relation to
the same abstract interface, with its environment assumptions and supported
features stated explicitly. Replay records must cover the nondeterministic
inputs and scheduling decisions needed by their claimed replay guarantee;
recording output alone is not sufficient. Remote implementations additionally
account for retries, message duplication, disconnection and uncertain outcomes.

Compiler's future ABI must specify operation identity/version, argument and
result representation, layouts, calling conventions, ownership transfer,
errors, pending request tokens, completion notification and synchronization.
Its preservation theorem must connect source calls and lowered runtime calls,
including failing and asynchronous paths. Runtime must not receive unchecked
authority merely because a symbol name matches a logical operation.

Investigate a reference interpreter for an explicitly executable subset of
API definitions. State its restrictions on matching, recursion and external
choices; prove each reported step sound and any claimed completeness relative
to those restrictions. A deterministic scheduling policy can be one permitted
implementation without exploring every modeled execution. Models with unknown
inputs, unbounded nondeterminism or non-executable predicates remain useful
specifications. Neither decidable proof search nor executable interpretation
of all Logic definitions is assumed.

## Refinement and runtime trust assumptions

The schematic safety target is:

```text
Traces(runtime implementation, program)
  subset
Traces(logical model, program)
```

A real statement must identify the compiled program on the concrete side,
the abstract program on the model side, related initial states, valid calling
contexts and allowed environments. Define an abstract/concrete state relation
covering representation invariants, live ownership and pending work. Map
concrete observations to abstract events, including name correspondence and
permitted internal steps. Prove that every concrete execution allowed by the
assumptions is accounted for, not merely a selected successful run.

Faults, partial effects, exceptional results and externally visible failure
must be included. Undefined behavior must be ruled out or modeled explicitly,
not silently dropped from the trace set. Initial-state inhabitation and
coverage prevent a vacuous refinement proof. Environmental input assumptions
must not exclude real behavior merely to make the theorem hold.

Finite-prefix trace inclusion supports observable safety preservation. It can
still allow a concrete implementation to deadlock or diverge silently while
the abstract API would respond. Liveness and termination therefore need
maximal/infinite-execution reasoning, divergence/stuttering conditions,
progress-sensitive refinement and explicit fairness/environment hypotheses.
Do not hide divergence when hiding internal events. Infinite execution models
and temporal reasoning need their own justification; this document adds no
coinductive rule to Logic.

For compositional replacement, investigate contextual refinement under the
API's ownership and rely/guarantee conditions, plus transitivity through
compiler passes and lower-level implementations. Trace inclusion for a closed
example alone does not establish replacement in every client.

| Implementation category | Evidence and residual trust |
| --- | --- |
| Verified | Machine-checked refinement for the concrete implementation model, conditional on an explicit platform boundary |
| Isolated/enforced | A wrapper, monitor, sandbox or capability mechanism constrains observable behavior; prove or explicitly trust its mediation, isolation and enforcement coverage |
| Unverified | Conformance is a named deployment assumption, never an unproved theorem or new logical axiom |

Enforcement establishes only the properties it actually constrains; it need
not establish functional correctness, delivery or liveness. Verified code can
still depend on unverified lower layers. Record hardware, firmware, operating
system, native-library and device assumptions per implementation. Clang and
the LLVM backend initially remain outside Compiler's verified boundary. Lean's
kernel and the audited foundational dependencies remain part of the proof
trust boundary; a specification document is not another proof authority.

## Required metatheorems and acceptance gates

These gates describe the full system. The [roadmap](roadmap.md)
records partial coverage of API-1 through API-4 and API-6. The
current frame result covers a passive resource in a sequential history.

| ID | Required result |
| --- | --- |
| API-1 | Definition admissibility and checked elaboration into the existing calculus; typed/scoped substitution, positivity and signature conditions; preservation of applicable soundness and cut results without project axioms |
| API-2 | Operational adequacy of `Step` and finite runs, including the internal Language semantics: correspondence with the chosen clause semantics, permutation invariance, shared-name equivariance and fresh allocation; distinguish one step from arbitrary logical derivability |
| API-3 | Configuration/representation invariant preservation, capability accounting and ownership transfer for every transition, including failure and cancellation |
| API-4 | Conditional locality, safety under frames, interference stability and composition of agents/APIs; justify any independent-step commutations |
| API-5 | Verifier program-logic and verification-condition soundness relative to the interpreted Logic definitions of Language and its APIs, covering all permitted executions |
| API-6 | Reference interpreter step soundness and any explicitly restricted completeness; trace/event adequacy and executable certificate checking where claimed |
| API-7 | Runtime/ABI refinement, initialization, failure coverage and contextual composition; end-to-end observable safety preservation through Compiler and linked implementations |
| API-8 | Separate progress, deadlock, fairness, termination and liveness theorems, with a justified account of maximal/infinite executions |

Required negative cases include duplicate request collection, double join,
freeing an in-flight buffer, treating pending input as EOF, equating acceptance
with delivery, forgetting cross-stream order, framing a conflicting alias,
assuming cancellation has already stopped a device, and proving only one good
schedule. New definitions and principal theorems must receive the usual Lean
regressions, dependency audits and `make check` verification.

## Open research questions

1. Which internal representation of states, clauses and events gives both
   convenient API definitions and a tractable adequacy theorem? How much of a
   focused operational interpretation can be derived from the existing core?
2. Which admitted definitions should be computational transition relations,
   pure observations or ownership assertions? How is their distinction checked
   without restricting arbitrary logical reasoning about the specification?
3. Which frame and interference conditions cover aliases, shared devices,
   synchronization and environment steps? What observation equivalence, if
   any, permits independent events to commute?
4. How are abstract names related to reused concrete handles, addresses and
   delayed notifications while preserving the ordered shared nominal history?
5. Which higher-order invariants, fractional permissions and atomic protocols
   are sound in the selected resource semantics? Do any proposed mechanisms
   require additional semantic structure that the current logic lacks?
6. How should fair infinite executions and progress-sensitive refinement be
   expressed and proved? Inductive finite reachability is not enough.
7. Which executable fragment supports useful interpretation and testing while
   retaining non-executable specifications? What is replay's observation model?
8. How far can the internal theory support reusable implementation-refinement
   proofs, and where must a concrete machine/ABI semantics be supplied in Lean?

Any need for new logical machinery returns to the foundational proof process;
it is not an exception allowing device-specific axioms or kernel rules.

## Research precedents and limits of transfer

These references motivate investigations, not trusted dependencies or proofs
about Gnosis. The comparisons below concern the cited presentations; their
mechanisms have not been ported.

- Dale Miller's [Forum: A Multiple-Conclusion Specification Logic](https://www.lix.polytechnique.fr/Labo/Dale.Miller/papers/tcs95.pdf)
  connects linear proof search and multiset rewriting with specifications of
  references and concurrency. Investigate restricted clauses and adequate
  operational proof search. Forum's multiple-conclusion presentation is not
  Logic's single-conclusion calculus, and proof search is not automatically
  universal verification of executions.
- Frank Pfenning and Robert J. Simmons,
  [Substructural Operational Semantics as Ordered Logic Programming](https://www.cs.cmu.edu/~fp/papers/lics09.pdf),
  give a committed-choice forward-chaining interpretation with ordered,
  linear and persistent resources. This motivates modular configurations and
  explicit scheduling choices. Their ordered context is not Logic's nominal
  declaration history; importing ordered logical rules would be a new project.
- Watkins, Cervesato, Pfenning and Walker,
  [A Concurrent Logical Framework I: Judgments and Properties](https://www.cs.cmu.edu/~fp/papers/CMU-CS-02-101.pdf),
  represent concurrent computations by monadic objects and identify suitable
  independent-step permutations. Study execution witnesses and independence.
  CLF's type theory, monad and definitional equality are not existing Logic
  features, and externally observable order must not be erased unconditionally.
- Penninckx, Timany and Jacobs,
  [Abstract I/O Specification](https://arxiv.org/abs/1901.10541),
  integrate abstract I/O with separation assertions, including buffered and
  memory-implemented I/O and concurrent examples mechanized in Iris/Coq.
  This motivates contracts that combine memory and interaction resources.
  Their nested triples and prophecy-variable treatment of input require
  independent justification here; they do not supply Logic inference rules.
- Xia et al.,
  [Interaction Trees: Representing Recursive and Impure Programs in Coq](https://arxiv.org/abs/1906.00046),
  use coinductive event/continuation structures and compositional handlers for
  recursive, potentially nonterminating interaction, with weak-bisimulation
  reasoning. Study a future reference interpreter and treatment of hidden
  steps. Coinduction, handler correctness, scheduler semantics and the needed
  progress-sensitive equivalence cannot be inferred from Logic's cut theorem.
- Brookes and O'Hearn,
  [Concurrent Separation Logic](https://www.read.seas.harvard.edu/~kohler/class/cs260r-17/brookes16concurrent.pdf),
  survey resource ownership, local reasoning and concurrency. Study resource
  transfer and interference-safe invariants. Separating conjunction resembles
  the intended resource interpretation of tensor, but the concurrent Hoare
  rules and invariant disciplines require a separate Verifier soundness proof.
- Plotkin and Pretnar,
  [Handling Algebraic Effects](https://arxiv.org/abs/1312.1399),
  separate effect operations and their handler interpretations. Study modular
  API composition and alternative implementations. Effect equations must be
  validated by a handler; implementing a handler does not by itself prove
  ownership preservation, concurrent refinement or liveness.

The [future API roadmap](roadmap.md#future-logical-api-and-concurrency-program)
orders this work behind the current Logic foundation. The parser remains
deferred.
