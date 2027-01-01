# Entry proofs with symbolic paths

An entry path claim specifies the calls a program must issue and the
status it must return. It can use a checked block whose execution takes
an arbitrary number of steps. The driver must reach the block with the
right local variables and resources. A proof of a dead loop cannot
discharge a path that requests that block.

## What the wc claim guarantees

The `stdin` claim in the utilities repository joins two families.

- On allocation refusal, every successful leaf parse in range must ask
  for a 65536-byte buffer, receive -1, report error 0 and return 1.
  This includes any number of operands.
- On allocation success, the counting family covers no operands or
  exactly one dash. It covers all admitted flag spellings, repetitions,
  orderings and clusters. It reads from descriptor 0 into handle 1.
  Every partition into nonempty reads of at most 65536 bytes is allowed.
  The input has fewer than 2^63 bytes. EOF and negative read results
  both end the input. The counts describe exactly the prefix read.
- The output calls request the selected counts, spaces, optional dash
  label and newline in order. Each can independently return 0 or -1.
  A read error requires a diagnostic before printing. An output failure
  requires a diagnostic after the last output attempt. Even after a
  failure, the program must release the buffer. It returns 1 on either
  error and 0 otherwise.

This is a source and compiler model result. The model checks the
requests and their order. On a successful output reply it accepts all
requested bytes. On failure it allows any strict prefix, including no
bytes. Diagnostics are events with an argument index. Their text and
external delivery are unspecified.

## Writing a claim

The [binary scan test](../tests/integration/byte-scan.sh) has a driver
with a different control structure. It counts overlapping pairs and
high bytes. It releases the buffer before printing. Its specification
includes the following section after the scan definition.

```text
paths
  flags [pairs]
  block stats 0 1 2 error interrupted
  def absent = operands 0 [bufferNew 2 = ~1] returns 7
  def present = operands 0 forall [failed]
    [bufferNew 2 = 1, stats, bufferFree 1] ++
    when pairs [streamPutInt 1 pairs = if failed then ~1 else 0] ++
    when not pairs [streamPutInt 1 high = if failed then ~1 else 0]
    returns if failed then ~1 else 0
  ensures result : (present and absent)
end
```

The corresponding section follows the induction proof in the proof file.

```text
paths
  establish [absent, present]
  show result by pair present absent
end
```

The application supplies the policy in the spec. The proof selects
which facts to establish and derives the required conclusions in R.
The checker only supplies an atom after it has verified every case.
Changing the ordering or replies in a claim changes the obligations.
Use the reviewed interface snapshot to pin those obligations.

| Form | Meaning |
| --- | --- |
| `flags [pairs]` | All ordinary long names, in command order. Presence is determined by the last recorded occurrence. |
| `block stats 0 1 2 error interrupted` | Apply the bound reader with descriptor 0, handle 1 and capacity 2. The Boolean names the terminal read error. |
| `operands any` | All admitted operand suffixes. Split on zero, one and at least two. |
| `operands 0` | Exactly zero operands. Another nonnegative count selects that length. |
| `operands optional "-" as named` | Either no operands or exactly the quoted operand. The Boolean is true in the second case. |
| `cursor` | The actual first operand index. Every post-parse argument query must match the immutable argument vector. |
| `forall [failed]` | Check both Boolean choices. Multiple names range independently. |
| `let x = (a and not b)` | Define a Boolean test using existing names. Use parentheses around binary tests. |
| `when x [calls]` | Include these calls only if the test holds. Join lists with `++`. |
| `returns if x then ~1 else 0` | Require the selected signed i32 status. |

A flag and a counter can share a spelling. A guard reads a Boolean.
In a service argument of type i64, a counter denotes the result of the
proved reader on this input. The parser checks service arguments against
their signatures. Negative constants use `~`.

## Proof boundary

1. [OptionInhabited](../verifier/Verifier/OptionInhabited.lean)
   constructs a command line for each declared domain and each flag
   subset. The reference grammar must accept it. The general claim
   quantifies over all matching invocations, including different option
   prefixes. [OptionPaths](../verifier/Verifier/OptionPaths.lean) uses
   the R parsing proof and the real ML exit frame.
2. [SymbolicStatement](../verifier/Verifier/SymbolicStatement.lean)
   constructs a proof of execution for every valuation of the symbols.
   A summary describes actual statement code, local stack prefixes and
   required surrounding bindings. Applying one requires its validity
   theorem. [ScanSummary](../verifier/Verifier/ScanSummary.lean) proves
   that premise using the existing induction on chunks and bytes.
3. [SymbolicEffects](../verifier/Verifier/SymbolicEffects.lean) projects
   buffer calls from the same trace. For allocation limits at least the
   declared capacity and canonical read errors (-1), it constructs an
   SL transfer path starting from an empty heap. Every compatible path
   ends with no live buffer and the same received bytes. Different
   negative errors have a source result only. A refusal path without a
   block receives no bytes.
4. [OutputTrace](../verifier/Verifier/OutputTrace.lean) defines signed
   decimal and byte requests. It proves that finite positive short
   writes followed by completion or failure yield exactly the permitted
   accepted prefixes. Silent retries are elided. Diagnostic indices and
   descriptor order are preserved. [SL output clauses](../libraries/Libraries/Output.lean)
   define the same relation on payloads. [OutputTrace.decode](../verifier/Verifier/OutputAgreement.lean)
   proves both directions for arbitrary result trees. A malformed
   response cannot supply the missing bytes or events.
5. [ServiceTrace.complete](../verifier/Verifier/ServiceTrace.lean)
   checks the entire sequence, including the parser's argument reads.
   Each call has a service. Argument access, buffer transfers and
   acknowledgments are separate SL queries on ordered projections of
   those calls. At least one joint outcome exists. All compatible
   combinations of buffer state and output history are covered.
   Decimal conversion occurs when projecting requests. The service
   assumes independent state for each projection.
6. [Scan.Paths.Holds](../verifier/Verifier/ScanPaths.lean) states the
   obligation for each fact. `Paths.realized` proves existence for every
   bounded byte string, declared domain, flag subset and reply choice.
   [Emitted.pathClaims](../verifier/Verifier/ScanWorkflow.lean) relates
   the R claims to the same program used by the emitter. Each realized
   run has an SL return and eventual agreement with the interpreter,
   the structured word machine and the block machine. The prefix result
   fixes each next request before its reply.

Run `make test-utility-blocks` with the sibling utilities repository.
One regression changes the read-error status to success. It checks
that the finite examples still pass and that the symbolic claim fails
on a read error.

## Limits

The `paths` section handles a subset of statement forms, one live
allocation and at most one reader application per trace. It uses a
depth budget of 512 outside the block. The Boolean case split is
exponential. Unsupported terms and exhausted proof budgets fail closed.
The frontend, ABI, runtime, OS, LLVM and native binary still need
separate justification. The checker cannot infer whether a spec omitted
a flag-dependent behavior or a service response. An application that
chooses a smaller set of replies gets a correspondingly smaller theorem.

The [ordered fold](stream-fold.md) composes multiple certified
blocks and proves the file driver for nonempty operand suffixes.
It covers repeated stdin, arbitrary filenames, totals and independent
output failures. The separate [command exit claim](cli-exits.md)
covers help, usage and invalid invocations. Infinite streams, liveness
and fairness are separate questions. The proof gives no bound on native running time.
