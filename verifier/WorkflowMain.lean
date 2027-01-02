import Verifier.Workflow.Commands
import Verifier.Workflow.Devices
import Verifier.Workflow.Interface
import Verifier.Workflow.Memory
import Verifier.Workflow.Reasoning
import Verifier.Workflow.Writer

/-! Dispatch the source tools. Specialized provider forms precede the
generic four-file commands. Keep the optional output as the only difference
between proving and building the same kind of application. -/
open Gnosis.Verifier Gnosis.Verifier.Workflow

private def usage := String.intercalate "\n" [
  "usage: gnosis-workflow --reason SPEC PROOF [--lemmas SPEC PROOF]...",
  "       gnosis-workflow --r-claim SPEC NAME",
  "       gnosis-workflow --loop-claim",
  "       gnosis-workflow --loop-proof IMPL SPEC BIND PROOF [--lemmas SPEC PROOF]...",
  "       gnosis-workflow --api SPEC PROOF",
  "       gnosis-workflow --api SPEC BIND PROOF [--api SPEC BIND PROOF]... --program IMPL SPEC BIND PROOF FILE.ll",
  "       gnosis-workflow --api SPEC BIND PROOF [--provider SPEC PROOF]",
  "       gnosis-workflow --memory IMPL SPEC BIND PROOF [--emit FILE.ll | --check FILE.ll]",
  "       gnosis-workflow --pages IMPL --cli CLI.impl",
  "       gnosis-workflow --r-proof SPEC PROOF NAME [--lemmas SPEC PROOF]...",
  "       --prove and --build accept --lemmas SPEC PROOF after --cli and before --against",
  "       gnosis-workflow --interface SPEC BIND [--import FILE]...",
  "       gnosis-workflow --prove IMPL SPEC BIND PROOF [--against FILE] [--import FILE]...",
  "       gnosis-workflow --build IMPL SPEC BIND PROOF OUTPUT.ll [--against FILE] [--import FILE]...",
  "       --interface and --check-caller IMPL SPEC BIND PROOF accept --writer SPEC BIND",
  "       --prove and --build accept --writer IMPL SPEC BIND PROOF before --against and --import",
  "       gnosis-workflow --check-cli IMPL SPEC BIND PROOF",
  "       --prove and --build accept --cli IMPL SPEC BIND PROOF before --against and --import",
  "       append -- [ARG ...] to --prove with --cli to check one copy invocation",
  "       gnosis-workflow --check-writer IMPL SPEC BIND PROOF",
  "       gnosis-workflow (--emit-caller | --emit-writer) IMPL WRITER.spec WRITER.bind OUTPUT.ll",
  "       gnosis-workflow --check-link IMPL SPEC BIND PROOF CLIENT.ll WRITER.ll --writer IMPL SPEC BIND PROOF [--against FILE] [--import FILE]...",
  "       gnosis-workflow IMPL SPEC BIND PROOF",
  "       gnosis-workflow --check-selector IMPL --cli IMPL SPEC BIND PROOF -- [ARG ...]",
  "       gnosis-workflow --replay-streams IMPL INPUTS REPLIES [--writer IMPL SPEC BIND PROOF | --cli IMPL SPEC BIND PROOF]",
  "       gnosis-workflow --limits"]

private def runApi (args : List String) : IO UInt32 := do
  if args.contains "--program" then return <- programApis args
  match args with
  | ["--api", spec, binding, proof, "--provider", model, evidence] =>
    provider spec binding proof model evidence
  | ["--api", spec, binding, proof] => external spec binding proof
  | ["--api", spec, proof] => api spec proof
  | _ => IO.eprintln usage; return 2

private def runWorkflow (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] => IO.println usage; return 0
  | ["--limits"] => IO.println Limits.describe; return 0
  | ["--loop-claim"] => loopEvidence []
  | "--loop-proof" :: impl :: rest => loopEvidence (impl :: rest)
  | ["--memory", impl, spec, binding, proof, mode, file] => memoryIR impl spec binding proof mode file
  | ["--memory", impl, spec, binding, proof] => memory impl spec binding proof
  | "--api" :: _ => runApi args
  | ["--pages",impl,"--cli",provider] =>
    match pages (<- Limits.read impl) (<- Limits.read provider) with
    | .error msg => failWith msg
    | .ok text => IO.print text; return 0
  | "--reason" :: spec :: proof :: rest => reason spec (some proof) none rest
  | ["--r-claim", spec, name] => reason spec none (some name) []
  | "--r-proof" :: spec :: proof :: name :: rest => reason spec (some proof) (some name) rest
  | "--check-selector" :: impl :: "--cli" :: li :: ls :: lb :: lp :: "--" :: argv =>
    withCli li ls lb lp fun v => do
      match Cli.Selector.report v (<- Limits.read impl) argv with
      | .error msg => failWith msg
      | .ok summary => IO.println summary; return 0
  | ["--check-cli", li, ls, lb, lp] => withCli li ls lb lp fun _ => pure 0
  | "--prove" :: impl :: spec :: bind :: proof :: "--cli" :: li :: ls :: lb :: lp :: rest =>
    cliBuild impl spec bind proof li ls lb lp rest
  | "--build" :: impl :: spec :: bind :: proof :: out :: "--cli" :: li :: ls :: lb :: lp :: rest =>
    cliBuild impl spec bind proof li ls lb lp rest (some out)
  | ["--replay-streams", impl, cases, replies, "--cli", li, ls, lb, lp] =>
    withCli li ls lb lp fun v => do
      match replayInputs v.lib (<- Limits.read impl) (<- Limits.read cases)
          (<- Limits.read replies) with
      | .error msg => failWith msg
      | .ok n => IO.println s!"PASS {n} stream replay tests on selected operands"; return 0
  | ["--emit-caller", impl, ws, wb, output] => emitUnit true impl ws wb output
  | ["--emit-writer", impl, ws, wb, output] => emitUnit false impl ws wb output
  | "--check-link" :: impl :: spec :: bind :: proof :: left :: right :: "--writer" ::
      wi :: ws :: wb :: wp :: rest =>
    linkedStreams impl spec bind proof wi ws wb wp rest none (some (left,right))
  | "--interface" :: spec :: bind :: "--writer" :: ws :: wb :: rest =>
    withReview spec bind ws wb rest fun r => do IO.print r.render; return 0
  | ["--check-writer", wi, ws, wb, wp] => checkWriter wi ws wb wp
  | "--check-caller" :: impl :: spec :: bind :: proof :: "--writer" :: ws :: wb :: rest =>
    checkCaller impl spec bind proof ws wb rest
  | "--prove" :: impl :: spec :: bind :: proof :: "--writer" :: wi :: ws :: wb :: wp :: rest =>
    linkedStreams impl spec bind proof wi ws wb wp rest
  | "--build" :: impl :: spec :: bind :: proof :: out :: "--writer" :: wi :: ws :: wb :: wp :: rest =>
    linkedStreams impl spec bind proof wi ws wb wp rest (some out)
  | "--interface" :: spec :: bind :: rest => interfaceText spec bind rest
  | "--build" :: impl :: spec :: bind :: proof :: output :: rest =>
    streamFiles impl spec bind proof rest (some output)
  | "--prove" :: impl :: spec :: bind :: proof :: rest => streamFiles impl spec bind proof rest
  | ["--replay-streams", impl, inputs, replies, "--writer", wi, ws, wb, wp] =>
    match replayLinked (<- Limits.read impl) (<- Limits.read inputs) (<- Limits.read replies)
        (<- Limits.read wi) (<- Limits.read ws) (<- Limits.read wb) (<- Limits.read wp) with
    | .error msg => failWith msg
    | .ok n => IO.println s!"PASS {n} linked stream replay tests"; return 0
  | ["--replay-streams", implementation, inputs, replies] =>
    match Stream.Replay.verify (<- Limits.read implementation)
        (<- Limits.read inputs) (<- Limits.read replies) with
    | .error message =>
      IO.eprintln s!"gnosis-workflow: {message}"
      return 1
    | .ok result =>
      IO.println s!"PASS {result.spec.cases.length} stream replay tests"
      return 0
  | [impl, spec, bind, proof] => streamFiles impl spec bind proof []
  | _ => IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  try
    runWorkflow args
  catch e =>
    IO.eprintln s!"gnosis-workflow: {e}"
    return Limits.status e.toString
