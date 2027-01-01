# A whole entry with allocation, retry and cleanup

[The client](../examples/buffers) starts with an empty heap. It requests
8 bytes until an allocation succeeds, then makes one request for 4 more
bytes. The reviewed contract permits exactly two return pairs.

| Status | Heap on return | Example run |
| --- | --- | --- |
| 0 | Two retired identities | Both requests succeed. Release the second buffer, then the first. |
| 1 | One retired identity | The second request fails. Release the first buffer. |

**Every legal return leaves no live buffer.** Both pairs are reachable.
The spec also requires one run that retries before returning 1. These
witnesses rule out a program that simply loops forever. A service can
still refuse the first allocation forever. The return pairs alone do
not prescribe every intermediate call or force an outcome for each input.

## Build and review

From the toolkit root, run `make buffers` and then `./build/buffers`.
The program has no output. The ordinary success status is 0.
To keep a separate review record, run the following after building.

```sh
wf=.lake/build/bin/gnosis-workflow
p=examples/buffers/buffers
"$wf" --interface "$p.spec" "$p.bind" > build/buffers.review.json
"$wf" --prove "$p.impl" "$p.spec" "$p.bind" "$p.proof" --against build/buffers.review.json
```

Keep the reviewed snapshot under independent control. Reuse it with
`--against` after edits. Regenerating it on every build would approve
the edits as well. To emit LLVM, replace `--prove` with `--build` and
insert the output path after the proof path. The default make target
for this example checks the current four files without a saved snapshot.

## What goes in each file

- [The specification](../examples/buffers/buffers.spec) imports
  `Gnosis.Buffer`. Each heap position is an issued identity starting at
  1. `uninit n` owns an uninitialized buffer of n bytes. `retired` records
  a released identity. The position identifies an allocation. It does
  not impose an order on the linear context. `requires` must name the
  empty heap. `invariant` lists allowed states. `ensures` lists status
  and heap pairs. Each pair needs a `witness` with an i32 argument and
  an entire sequence of calls and replies. Every witness is mandatory.
- [The binding](../examples/buffers/buffers.bind) selects this contract
  and `gnosis_main : i32 -> i32` in the same namespace.
- [The ML implementation](../examples/buffers/buffers.impl) supplies
  the actual control flow and service requests.
- [The proof](../examples/buffers/buffers.proof) supplies local loop
  invariants and a control outline. `replay 24` is the evaluation depth
  for the required witnesses only. The universal safety theorem covers
  all depths.

The first loop starts with `first = ~1` and the empty heap. A refusal
restores this head. A successful allocation changes the heap to
`single` and writes 1 into `first`. The proof supplies this second
head with `head single [first : i64 = 1]`. The checker validates
each listed head as well as the initial one. Every continuing iteration
must reestablish one of them. The checker follows both legal replies
to the second allocation before checking cleanup.

`block empty continues false returns post` claims that starting on the
empty heap the entry cannot fall through and every return satisfies
the reviewed postcondition. It permits divergence. A proof can also
split a sequence using `seq`, two outlines and `end`. For a `branch` or
`loop`, give the incoming, true and false heap names before the two
outlines and `end`. Use `false` for an impossible edge. The source
supplies the statements and guards. The client proves the connections with
`edges by each [unchanged, impossible]`. These are ordinary lemmas
written in the proof file. The [shared R prover](reasoning-programs.md)
matches their slots against whole formulas, including the actual
store and service conditions under universal binders. It splits
conjunctions and introduces universal variables when necessary.
Replay checks the resulting proof against the generated goal. A
missing lemma or an impossible input to a reachable block fails.

## What Lean proves

[BufferSource.Verified](../verifier/Verifier/BufferWorkflow.lean)
links all four parsers, type checking, entry selection, the control
proof and the required executions to one program.

- [FiniteService](../verifier/Verifier/FiniteService.lean) proves the
  response list agrees with the allocator. A request must be enabled.
  Every legal response must preserve the invariant and satisfy the
  continuation. Allocation can always be refused. A release requires
  a live identity. `limit 8` bounds the size of an individual request.
  The checker rejects larger requests even if a script shows refusal.
  The theorems apply to every allocator model with limit at least 8.
- [FiniteStatement](../verifier/Verifier/FiniteStatement.lean) and
  [FiniteControl](../verifier/Verifier/FiniteControl.lean) connect
  computation on known local values to the [entry rules](entry-safety.md)
  for any caller frame. Lean justifies these local checks. R checks
  the implications between control points. The specification language
  here denotes a finite set of assertions in R.
- `Verified.safety` covers any i32 argument, depth and script whenever
  the consumed prefix is legal. A cutoff preserves the invariant.
  At a pending request the continuation is safe for every legal reply.
  `Verified.returns` covers unused suffixes. `Verified.required` gives
  an actual execution and a joint SL derivation for each required script
  at the declared limit. `Verified.returns_iff` identifies the set of
  reachable return pairs over all inputs and legal scripts.
- [Verified.target](../verifier/Verifier/BufferTarget.lean) identifies
  the emitted text and transfers each complete legal source execution
  to the structured word machine and the numbered block machine with
  sufficient fuel. Both follow the same calls and return the same word.

The checker is conservative. It cannot read an unknown incoming argument,
carry arbitrary local values across block boundaries or reason about an
unbounded set of distinct loop heads. Extra heads apply to every loop in
a block. It currently handles allocation and release, without external
modules or byte transfers. Source limits and witness depths are at most
4096. Status literals range from ~4096 through 4095.

[Integration tests](../tests/integration/buffers.sh) run the native
client and a test allocator that forces refusals. They also test
invalid programs, proofs, bindings and specifications. Native runtime
conformance, LLVM interpretation, Clang, linking and the OS remain
outside the proof.
