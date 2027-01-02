# Ordered folds over input streams

After a successful leaf parse and buffer allocation, the checked entry
must attempt the nonempty operand list in order. Each dash uses
descriptor 0. Every other name gets one open attempt, including the
empty name and names
starting with a dash. An open failure produces a diagnostic and skips
the row. A read error retains the counts of all bytes read. An acquired
descriptor gets one close attempt even on a read error. Each input
error sets a persistent failure status. Input processing continues.

The entry must request the selected counts, separators, the operand
bytes and a newline. With multiple operands it also requests a totals
row, including when all opens failed. After an output failure the
entry must still attempt the rest of the row, request a diagnostic,
release the buffer and return 1. No further input or totals row is
allowed. On normal exhaustion the status is 1
exactly when some operation failed. The buffer must be released in
either case.

## What to review

The [binary counter](../examples/pairs/) counts overlapping pairs
of zero bytes. It requires at least one operand. Run `make pairs` from
the toolkit root. To see why input boundaries matter, try the
following commands.

```sh
printf '\000\000\000' | build/pairs -
printf '\000' > build/one
build/pairs build/one build/one
```

The first result is 2 even though the buffer holds only two bytes.
The second total is 0. Each input begins with fresh scan state.

The [execution claims](../examples/pairs/pairs.spec) also check the
no-argument and bare `--` exits. They require the diagnostic on
descriptor 2, status 1 and no allocation or file operation. Both help
spellings, usage and a failed first usage byte have their own scripts.
Those claims pin the literal examples. The separate [exit proof](cli-exits.md)
covers all non-admitted inputs in range and independent byte replies
using the presentation supplied by the command.
The successful invocation proof uses the lower bound from the reviewed
grammar. This keeps an impossible success with no operands out of
the reader proof.

The [.spec](../examples/pairs/pairs.spec) states the counting predicates,
the behavior on refusal and the repeated operation.

```text
fold
  def counts = foreach operands nonempty using occurrences
    with buffer success and output any
    sum i64 fields [pairs]
    to 1 separator 44 newline 10
    label operand totals ",all"
    on input error report and continue
    on output error report and stop
  ensures overlapping : counts
end
```

The [binding](../examples/pairs/pairs.bind) selects an entry and reader.
The [proof](../examples/pairs/pairs.proof) identifies the loop, supplies
an invariant in local stack order and names the variables in the
label induction. It derives the required claim from the checked R fact.
The [implementation](../examples/pairs/pairs.impl) supplies the actual
control flow. The sibling wc proof uses the same rules with three
conditional columns, a 65536-byte buffer and a different invariant.
Its [path claims](symbolic-paths.md) cover allocation refusal with any
operand count and successful allocation on implicit stdin or one dash.

Each field may have a `when` condition on the reviewed flags. The
specification sets the field order, output descriptor, separator,
terminator and total label. Sums use modular i64 addition. An exact
signed result follows when that field's mathematical sum is below
2^63. A sufficient condition is fewer than 2^63 bytes combined.
A read failure contributes its successful prefix. A failed open
contributes no bytes. The order of input attempts and an output
failure determine the prefix of operands included.

## Checked connection

Start with [Emitted.foldClaims](../verifier/Verifier/ScanWorkflow.lean)
and [Fold.Holds](../verifier/Verifier/FoldProof.lean). They relate R
replay to the same typed entry used to emit the IR. The proof checks
a successful parse in range for every flag subset at both one and
two operands. It then quantifies over **every** admitted nonempty
suffix and compatible finite schedule. The two lengths are witnesses
of reachability, not a bound on induction.

1. [Change and Chain.loop](../verifier/Verifier/SymbolicLoop.lean)
   establish statement execution for a transition with an arbitrary
   unused suffix, then compose transitions by induction. The generic
   rule accepts any state type. The symbolic checker may apply several
   certified blocks, each with separate calls, preconditions and
   postconditions. The 512 depth budget applies to checking one edge.
2. [Operand induction](../verifier/Verifier/FoldLoop.lean) relates the
   cursor and remaining count to the suffix. [Each edge](../verifier/Verifier/FoldStep.lean)
   must restore the proposed invariant, including carried totals,
   status, flags, handle and guard. [Entry](../verifier/Verifier/FoldEntry.lean)
   checks initialization, the loop exit, release and return.
3. [Label induction](../verifier/Verifier/ArgumentEcho.lean) accounts
   for every nonzero byte and the final end probe. Its error flag
   remembers a failed byte without counting an unbounded number of
   errors. [Status checking](../verifier/Verifier/SymbolicStatus.lean)
   retains independent replies while checking two cases per row.
   A negative test must include each expected reply exactly once in
   the supported order. The bounded accumulator must fit signed i32.
4. [Fold.cover and expected_eq](../verifier/Verifier/FoldObservation.lean)
   construct canonical read schedules for arbitrary legal outcomes and
   relate the checked calls to counts and supplied replies. Each
   [total](../verifier/Verifier/FoldTotals.lean) is the sum of separate
   mathematical counts for the attempted inputs. The proof covers
   arbitrary partitions into positive reads up to the buffer capacity.
5. [Protocol](../verifier/Verifier/FoldAccess.lean) routes every call,
   including the parser prefix. The [descriptor and heap checks](../verifier/Verifier/FoldEffects.lean)
   project the same calls into SL. Descriptor numbers can be reused
   after close. The argument service checks the original vector.
   [ServiceTrace.compose](../verifier/Verifier/ServiceTrace.lean)
   proves joint existence and characterizes all compatible paths.
   They agree on input bytes and have no remaining live buffer.
   The output model accepts the whole request on success and any
   strict prefix on failure. It preserves request order.

## Driver replay

[Driver replay](proof-sessions.md#check-a-complete-scan-driver) uses
the actual R conclusions for stdin, the fold and CLI exits in a single
argument coverage proof. [Claims.operands](../verifier/Verifier/DriverCoverage.lean)
also gives a frame rule through allocation and cleanup for every
matching visit list. The limit must allow the buffer, failures must
use canonical replies on attempted inputs, and the caller's frame
must be compatible at entry and fresh for the allocation keys.
The descriptor and buffer proofs use the same service calls.

## Limits

- The grammar generates obligations for a finite stream fold with
  specified branch and label shapes. The invariant language gives
  roles to locals. A separate [protocol rule](protocol-loops.md)
  supports user-defined finite states. Arbitrary data-dependent
  loop and call relations in R remain open. No utility-specific proof is imported into Lean.
- The fold assumes a successful leaf parse, positive allocation at
  handle 1, original argument count plus one below 2^31 and each
  NUL-free argument length plus two below 2^63. Each input has fewer
  than 2^63 bytes. EOF is 0. Source reads permit any negative error.
  Combined SL transfer replay requires -1 and enough allocator capacity.
  A file open returns -1 or a descriptor at least 3. Output and close
  return 0 or -1. A close attempt consumes the modeled descriptor even
  on failure. Diagnostics are requests without specified message text.
- Repeated stdin operands use the same descriptor. The environment
  supplies each read history. No filesystem consistency, physical
  stream aliasing, external delivery, scheduler progress or infinite
  execution theorem follows.
- The source return judgment and eventual execution in the interpreter
  and both compiler models are checked. Actual LLVM execution, linking,
  runtime behavior and operating system conformance remain open. The
  native tests exercise specific binaries only.

Run `make check` for the binary example and dependency audits.
With the sibling checkout present, run `make test-utility-blocks` and
`make -C ../gnosis-linux-utilities check`. The skipped-operand regression
passes the entire stdin proof and fails the fold obligation. A
separate test changes the totals label in both specification and code.
The proof checks against the new contract, but the prior review
snapshot rejects the change.
