# Logic

Use `logic-check` when you have an expected claim and a certificate.
Supply the claim independently. A successful check establishes the
judgment encoded by the claim, including its assumptions and proof mode.
It cannot establish that you selected the right statement about a program.

## Check a certificate

Run these commands from the repository root.

```sh
make logic
check=.lake/build/bin/logic-check
f=logic/Examples/Certificates
"$check" "$f/identity-claim.json" "$f/identity.json"
"$check" --first-order "$f/first-order-claim.json" "$f/first-order.json"
```

Both print `accepted`. The first [claim](Examples/Certificates/identity-claim.json)
asks whether atom 0 follows from one occurrence of itself. Its
[certificate](Examples/Certificates/identity.json) applies identity with
no premises. Substituting `tensor.json` for that evidence fails even
though the tensor proof checks against its own claim.

## Accepted languages

Use `logic-check [MODE] CLAIM CERTIFICATE`. The mode selects both readers.
The extension alone never selects a logic.

| Mode | Judgment | Input pair |
| --- | --- | --- |
| No flag | Propositional intuitionistic linear logic | [ASCII JSON](../docs/certificates.md#ascii-json-format-and-command-line) sequent and proof |
| `--first-order` | Typed first-order linear logic | [JSON](../docs/certificates.md#typed-first-order-scopes) with explicit variable scopes and typed evidence |
| `--quantified` | Higher-order linear specification logic (SL) | [Decimal token streams](../docs/indexed-replay.md#quantified-files) with a finite signature, shared history, sequent and proof tree |
| `--reasoning` | Intuitionistic reasoning logic (R) | [Encoded R claim and evidence](../docs/higher-reasoning.md#metatheory-and-replay) |

Use the [Prover manual](../prover/README.md) to generate the last two
formats from readable goals and scripts. Program contracts go through
the [Verifier](../verifier/README.md). A tactic script is never evidence
for `logic-check` until a prover exports a checked tree.

In SL, `p |- p` spends one occurrence. The judgment `p |- p ** p`
would spend it twice. In R a hypothesis can be reused. For both levels,
`free` requests cut-free evidence and `full` permits cuts. Checking a
full proof needs no search for a cut-free proof.

## Results and limits

- Exit 0 means acceptance. Exit 1 means the proof failed to check.
  Exit 2 covers bad usage, claim decoding, input and transport errors.
- Each file is limited to 8 MiB. Token inputs also have limits of
  1048576 tokens, tree depth 512 and ten decimal characters per token.
  [Transport checks](Logic/Certificate/BoundedInput.lean) leave the cost
  of elaboration and conversion open.
- [Correspondence](../docs/indexed-replay.md#full-correspondence)
  relates the quantified SL judgment to its encoding in R. A theorem
  about one calculus or class of models needs a bridge to apply elsewhere.

## Lean interface

Use `import Logic` for the [public library](Logic.lean) or a narrow
`Logic.*` import for a proof with a specific dependency boundary.
Start with [inference rules](Logic/Derivation.lean), [models](Logic/Semantics/),
[reasoning](Logic/Reasoning/) or [the checker](CheckMain.lean).
[Results by calculus](../docs/logic-results.md) separates soundness,
completeness, cut elimination and executable certificate operations.

Run `make check` for regressions and the [axiom audit](Tests/Axioms.lean).
[CLI tests](Tests/CLI.sh) include rejected proofs and malformed inputs.
