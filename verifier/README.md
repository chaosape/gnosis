# Verifier

The current verifier checks listed executions of a typed program. It re-executes
the program with scripted environment replies and consumes the proof-carrying
history produced during that execution. `VerifiedExecution` proves that this
history belongs to the exact claim and carries the type-check, exit, stdout,
heap, RNG, event and final-state obligations. An independent replay checker is
retained for negative transition tests. `gnosis-workflow`
checks the four source roles, their signature agreement and the required case
list.

[Verifier.ApiTrace](Verifier/ApiTrace.lean) relates accepted evidence
to the [SL API theory](../docs/api-adequacy.md). Each checked event
list determines a unique final API state. The proof also covers a
compatible passive frame. Program control in SL and a deductive
verifier covering all allowed draws, failures and write partitions
remain open. Safety, partial correctness, resource usage, termination
and liveness require separate proofs.
