# Gnosis

Gnosis is a formal verification toolkit for programs with explicit memory
management. Its guiding principles are knowledge, freedom and power.

A program has a reviewed contract and a proof about the behaviors that
contract describes. Gnosis can check selected claims through a model of
the emitted LLVM IR. The host compiler, native runtime, operating system
and physical devices still require separate justification.

## Build and check

Run commands from the repository root. Use GNU Make and
[Elan](https://github.com/leanprover/elan) with the Lean release in
[lean-toolchain](lean-toolchain). The Linux examples use x86-64 Linux,
a C11 compiler, Clang and GNU binutils. The Makefile can use Lean's
bundled Clang.

```sh
make             # Lean libraries and tools, plus the Linux runtime
make check       # Local proofs, regressions, command tests and axiom audits
```

For the logical kernel alone, use `make logic`. For source tools without
the Linux runtime, use `make tools`. Executables are in `.lake/build/bin/`.
Each understands `--help`. Use `make audit` for proof dependencies and
`make clean` to remove generated build artifacts.

### Check a first program

[Initial](examples/initial/) writes the first byte of the final argument.
Its contract covers specified argument patterns and both success and
refusal of a byte write. Start with the four source files.

| Read in this order | What to check |
| --- | --- |
| [initial.spec](examples/initial/initial.spec) | Which inputs and service replies are included? What status and effects are required? |
| [initial.bind](examples/initial/initial.bind) | Which typed function must satisfy each claim? |
| [initial.impl](examples/initial/initial.impl) | How does the ML implementation obtain and write the byte? |
| [initial.proof](examples/initial/initial.proof) | Which established execution facts prove each required conclusion? |

```sh
p=examples/initial/initial
.lake/build/bin/gnosis-workflow --prove "$p.impl" "$p.spec" "$p.bind" "$p.proof"
```

Look for `output = (accepted and refused)` and `empty = missing`.
A claim about these schedules leaves other invocations open. Next,
[build and replay the emitted file](verifier/README.md#verify-a-program)
or [run the program on Linux](runtime/README.md#run-a-stream-program).

### Build and check the first application

With `gnosis-linux-utilities` alongside this checkout, run `make check-all`
to include the proofs, replay, native tests and link checks for cat and
wc. Override `UTILITIES` for another checkout. The toolkit's local checks
work without the utilities.

## Components

Each manual lists the accepted inputs, commands, examples and verification
boundary. Choose the tool by the kind of claim you need to establish.

| Manual | Use it to | Entry point |
| --- | --- | --- |
| [Logic](logic/README.md) | Check a certificate against an independent claim | `logic-check` |
| [Prover](prover/README.md) | Construct proofs in R or SL and export trees | `gnosis-prove` |
| [Language](language/README.md) | Write typed ML programs or run a scripted core program | `gnosis-run` |
| [Verifier](verifier/README.md) | Prove contracts, replay releases and check IR evidence | `gnosis-workflow`, `gnosis-replay`, `gnosis-file-check`, `gnosis-verify` |
| [Compiler](compiler/README.md) | Emit LLVM IR from checked program syntax | `gnosis-compile` |
| [Runtime](runtime/README.md) | Link and run Linux programs using the C interfaces | `make linux-runtime` |
| [Libraries](libraries/README.md) | Import reusable theories, commands and device models | `libraries/` |

## Gnosis source files

The file suffix identifies a role. The command and declaration select
the grammar. For example, a [single SL goal](prover/README.md) and a
[program contract](verifier/README.md) both use `.spec` and have different
parsers. Use ASCII throughout. See [file roles and review](docs/architecture.md#gnosis-source-files-and-review).

Review the specification, binding and resolved dependencies independently.
An agent can revise the implementation and proof against that approved
interface. A passing proof of a weaker interface cannot justify the change.
The [system review](docs/system-review.md) reproduces this distinction.

## Logical APIs

The specification logic (SL) expresses linear resources and operations.
The reasoning logic (R) expresses claims about them. Lean defines the
calculi, checks their metatheory and connects the supported program
semantics to execution. A [logical API](docs/logical-apis.md) specifies
what a service may do. A provider still needs a refinement proof,
an enforcement boundary or an explicit trust assumption.

## Checked results

- [Logical foundations](docs/logic-results.md) cover soundness, cut
  elimination, model classes and the scope of each certificate format.
- [Program proofs](docs/reasoning-programs.md) and [proof sessions](docs/proof-sessions.md)
  explain which judgments are checked from source and from exported evidence.
- [Build and execution guarantees](docs/review-milestones.md) distinguish
  source, emitted IR and native execution. [The roadmap](docs/roadmap.md)
  starts with the remaining coverage of service replies.

See the [architecture](docs/architecture.md#repository-layout) for source
ownership and [development standards](AGENTS.md) for verification work.
