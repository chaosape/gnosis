import Verifier.Workflow.Streams
import Verifier.SelectorTrace
import Verifier.StreamReplay
import Compiler.Publish

/-! CLI-enabled programs. Validate the provider before using its command
grammar. A single invocation can be replayed only for a copy selector. -/
namespace Gnosis.Verifier.Workflow

open Gnosis.Verifier.Review
open Gnosis.Compiler (publish separateOutput)

def withCli (impl spec bind proof : String)
    (act : {li ls lb lp : String} -> Cli.Verified li ls lb lp -> IO UInt32) : IO UInt32 := do
  match Cli.verify (<- Limits.read impl) (<- Limits.read spec)
      (<- Limits.read bind) (<- Limits.read proof) with
  | .error msg => failWith msg
  | .ok checked =>
    IO.println "proved Gnosis.Cli.Advance for every event and lookahead (controller only)"
    act checked

def cliBuild (impl spec bind proof li ls lb lp : String)
    (rest : List String) (output : Option String := none) : IO UInt32 := do
  if let some out := output then
    if !(<- separateOutput out ([impl,spec,bind,proof,li,ls,lb,lp] ++ rest)) then
      return <- failWith "expected a separate output file" 2
  withLemmas rest fun lemmas rest => do
    let flags := rest.takeWhile (fun s => s != "--")
    let requested := rest.drop flags.length
    let some (review, files) := options flags
      | return <- failWith "expected optional --against FILE and --import FILE for each library" 2
    if output.isSome && !requested.isEmpty then
      return <- failWith "use --prove for an invocation check" 2
    withCli li ls lb lp fun v => do
      let src <- Limits.read impl
      let contract <- Limits.read spec
      let mapping <- Limits.read bind
      let evidence <- Limits.read proof
      let deps <- files.mapM (fun path : String => Limits.read path)
      let snapshot <- reviewText review
      if Stream.Commands.recognizes contract then
        if !requested.isEmpty || !deps.isEmpty then return <- failWith "unexpected command dependency or arguments" 2
        match Stream.Commands.verify v src contract mapping evidence lemmas with
        | .error msg => return <- failWith msg
        | .ok c =>
          if let some text := snapshot then
            if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk contract mapping [])
                (commandSnapshot contract mapping c.contract) text then return <- failWith msg
          if let some out := output then
            match c.emit with
            | .error msg => return <- failWith msg
            | .ok ir => publish out ir
          IO.println "  admitted command paths reach the checked parser cursor, count and option slots\n  named operand indices and lengths select slices of the original argv"
          reportClaims c.contract.examples
          reportExits c.contract.exits
          return 0
      if Stream.Scan.isScan contract then
        if !requested.isEmpty then return <- failWith "invocation checking requires a separate copy selector" 2
        return <- proveStreams src contract mapping evidence deps output snapshot (some v.lib) lemmas
      let checked := do
        let i <- Stream.Copy.Interface.resolve contract mapping deps
        if let some text := snapshot then discard (i.compareReview text)
        CliCopy.verify v i src evidence lemmas
      match checked with
      | .error msg => failWith msg
      | .ok c =>
        if let some out := output then
          match c.emit with
          | .error msg => return <- failWith msg
          | .ok artifact => publish out artifact.ir
        IO.println "  checked the reference argument grammar against the specification"
        if !c.proofs.terms.isEmpty then
          IO.println "  R checked selection and run for every successful leaf invocation within argv bounds"
          IO.println "  covers modeled copy sessions within the contract limit and canonical stopping errors"
          IO.println "  selection and run cover admitted arguments. Native conformance is outside these proofs."
        if let some plan := c.exits.plan then reportExits plan
        reportExamples c.examples.rows
        reportClaims c.examples.theory
        if let "--" :: args := requested then
          match c.invocation (args.map (fun a => a.toUTF8.data.toList)) Limits.depth with
          | .error msg => return <- failWith msg
          | .ok inv =>
            IO.println (Cli.Selector.summary inv.selected)
            IO.println "  checked this invocation through modeled handoff to the copy contract"
            if inv.generalize.isSome then
              let n := inv.selected.result.operands.length
              IO.println s!"  proved selection and copy for all {n}-operand lists after --"
        else if c.proofs.terms.isEmpty then
          IO.println "  checked driver calls and count handoff. Subcommand selection and native code remain open."
        reportContracts c.core

def replayInputs (lib : Gnosis.Language.Cli.Library) (src cases replies : String) :
    Except String Nat := do
  let inputs <- Gnosis.Language.Cli.splitInputs lib src
  let core <- Gnosis.Language.Source.parseProgram inputs.implementation
  discard (Cli.Driver.check (inputs.attach core))
  let batch <- Stream.Replay.checkBatch (inputs.attach core) cases replies
  return batch.spec.cases.length

/-- Export the generated presentation without executing the user's program. -/
def pages (impl provider : String) : Except String String := do
  let lib <- Gnosis.Language.Cli.parseLibrary provider
  let command <- match Gnosis.Language.Cli.splitInputs lib impl with
    | .ok inputs => pure inputs.command
    | .error _ => pure (<- Gnosis.Language.Cli.detailed (some lib) impl).2
  presentation command
where
  presentation (command : Option Gnosis.Language.Cli.Command) : Except String String := do
    let some c := command | throw "expected a CLI command"
    if !c.children.isEmpty then throw "presentation review requires a leaf command"
    return String.intercalate "\n" (c.help [c.name]) ++ "\n"

end Gnosis.Verifier.Workflow
