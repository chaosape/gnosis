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
  contract. The surrounding loop skeleton and service names are fixed.

## Assumptions and exclusions

The binding selects a loop in the typed AST. The theorem assumes
the required entry state. It does not prove the driver reaches that loop,
establishes the state, prints those counters, sums files safely or cleans
up resources. The modeled calls assume a valid buffer and replies that
agree with the input relation. Runtime bounds checks and fault injection
are tests. LLVM execution, native runtime conformance and OS behavior
remain outside the theorem. External scan library imports remain open.

Use `gnosis-workflow --interface wc.spec wc.bind` to export a candidate
review. A subsequent `--prove` or `--build` accepts `--against FILE`
after the four CLI inputs. The snapshot pins the exact specification,
binding and reader-only scope. [Reviewed commands](../libraries/cli/README.md#reviewed-commands)
are checked for both inline and separate selectors.
