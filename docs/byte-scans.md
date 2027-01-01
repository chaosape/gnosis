# Buffered byte scans

## What the checker establishes

[Verified.guarantee](../verifier/Verifier/ScanWorkflow.lean) connects
four parsed files to one reader loop in a type-checked ML program.
For every valid entry frame, finite read schedule and unused suffix of
calls, the reader consumes exactly the scheduled calls, leaves the
suffix untouched and sets its three signed counters to the specified
counts. It stops with the read error flag equal to the final event's
failure bit. The received length must be less than 2^63. Each count
is at most that length.

The [input relation](../verifier/Verifier/ScanReads.lean) allows a
positive buffer capacity below 2^63. Each positive read may return
any number of bytes up to capacity. It is followed by one byte load
per position at successive offsets starting with zero. EOF or a
negative result ends a schedule. `Reads.cover` supplies a schedule for
every byte string and both outcomes, even at capacity one. The proof
does not assume that all actual reads return.

[Verified.transfers](../verifier/Verifier/ScanTransfers.lean) starts
with a live buffer of at least the requested capacity and a frame
naming its representable handle. It constructs a single SL execution of
the selected reader and the buffer API. On a failing schedule the final
read must report -1. [Reads.possible](../verifier/Verifier/ScanObservation.lean)
proves this restriction is exact. `Reads.coverCanonical` supplies a
schedule for either outcome and every finite input. `Reads.reflect`
recovers the exact received bytes in every compatible execution because
the loop observes every offset. The final readable prefix is empty
and the accepted output is unchanged. Initial allocation, printing the
counts and releasing the buffer belong to the surrounding driver.

[Emitted.guarantee](../verifier/Verifier/ScanWorkflow.lean) adds the
structured word and slot model and the [finite-frame block model](stream-copy.md#numbered-blocks-and-finite-frames).
The block evaluator starts with a fresh frame populated from the given
locals. It preserves the counts, error flag and unused call suffix.
This is an isolated reader run. The build separately compares printed
definitions against the compiler. The proof uses [Runs](../verifier/Verifier/StreamControl.lean)
for SL control and the established evaluator and lowering theorems.
The generic induction over reads is written in Lean. The submitted
case evidence is checked against both source and specification. The
four-file language exposes a restricted proof rule here.

## Interface

The four-file commands are `gnosis-workflow --prove IMPL SPEC BIND PROOF`
and `gnosis-workflow --build IMPL SPEC BIND PROOF OUTPUT.ll`. Import
`Gnosis.Scan` in the spec and proof. The [binary example](../tests/integration/byte-scan.sh)
gives a complete invocation. The sibling utilities repository uses
this interface for `wc`. No new SL or R inference rule is needed.

- A spec supplies a byte class, its initial previous-class bit and
  three predicates over the current byte and the preceding prefix.
  The independent [count](../verifier/Verifier/ByteScan.lean) definition
  counts matching positions. It tests the previous class before
  updating it. The flag survives short reads and resets per input.
- The binding selects `loop reading` in `gnosis_main : i32 -> i32`.
  The checker requires a unique site, its six initializers in order,
  distinct register names and the exact surrounding read and byte loops.
  It reconstructs the complete loop and compares the typed statements.
- The proof gives the empty state, then a partition of byte values with
  a set of counters to increment and the new bit. Splitting on the old
  bit is optional. Overlaps, omissions and wrong updates fail. The
  checker compares all 512 byte and bit pairs. The shift lemma extends
  this finite check to arbitrary incoming counter values. Induction on
  bytes and reads proves the result for unboundedly many iterations
  within the length bound.
- The implementation can sequence increments, set the bit and branch
  on the bit or equality with a byte. Register names come from the
  contract. The surrounding loops and service names are fixed.
- Between reading and scanning a chunk the implementation may use
  [decision blocks](../verifier/Verifier/Decision.lean). Sequences,
  conditional branches, assignments and empty statements can update
  the two control flags. The proof checks the effects for positive
  reads, EOF and errors and preserves the remaining calls. The
  [utility test](../tests/integration/utility-replay.sh) replaces
  two assignments by nested branches under the same reviewed wc
  interface and proof. It also rejects a wrong update for each sign.

## Supplying a reader invariant

Inside a scan proof the optional `invariant` line precedes `show counts`.
Its R formula can mention the bound loop guard and `readError`. For
example, these two lines allow either value of the error bit at the
start of a read.

    proof tally
      invariant reading

Without the line, the checker uses the stronger invariant
`(reading and (readError -> bottom))`, with the actual guard name
from the binding. Use the stronger form when an EOF branch leaves
the bit unchanged. Use the weaker form when both exits always set the
bit correctly, even if a positive read temporarily sets it to true.

The [decision checker](../verifier/Verifier/Decision.lean) evaluates
the formula in the concrete two-flag R model. It checks the initial
state and all admitted incoming states with the guard true. A positive
read must preserve the invariant and continue. EOF and error must
stop and set the bit to false and true respectively. Failure at entry
rejects vacuous invariants. The byte induction still determines the
exact counters and previous byte class. This is a finite invariant
check with a sound interpretation in R. It gives no procedure for
deciding general R theorems.

## Composing the driver

The loop theorem assumes the required entry state and a valid buffer.
The [Gnosis parsing proof](linked-proofs.md) establishes the cursor
and option slots for all successful leaf invocations in range.
[Symbolic paths](symbolic-paths.md) now connect both to the executed
entry, including service calls before and after the loop.

The wc path claim covers allocation refusal on every admitted operand
suffix. On success it covers implicit stdin and a single dash. It
checks output selection, short reads, error diagnostics, release and
status. The [SL service proofs](statement-execution.md#direct-output)
cover accepted output prefixes on the same requests.
The [binary test](../tests/integration/byte-scan.sh) uses the same
rules and frees its buffer before output.

The separate [ordered fold](stream-fold.md) checks file and stdin
operands, descriptor lifetimes, output failures and totals across
arbitrarily many inputs in range. [Pairs](../examples/pairs/) checks
an independent fold with one column and a two-byte buffer. The pair
count spans short reads and resets between inputs. Arbitrary service
protocols, native refinement and general scan library imports remain open.

The wc specification also has [execution claims](reasoning-programs.md).
A word crossing a read boundary distinguishes 1 line, 2 words and
5 bytes. The proofs require the corresponding output calls for all
seven nonempty flag subsets and the default. They cover selected
short, long, grouped and repeated options, a failed newline and
allocation refusal. Under refusal after `--`, one arbitrary filename
is allowed. Other non-argv replies are also supplied. The path and fold claims cover inputs beyond these
finite examples.

Use `gnosis-workflow --interface wc.spec wc.bind` to export a candidate
review. A subsequent `--prove` or `--build` accepts `--against FILE`
after the CLI and lemma inputs. The snapshot pins the exact specification,
binding, loop scope, execution, path and fold claims. The [reviewed CLI policy](../libraries/cli/README.md#reviewed-commands)
in the specification constrains the reference grammar of both inline
and separate selectors. Presentation choices belong in the implementation.
