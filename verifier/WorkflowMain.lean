import Verifier.StreamUnits
import Verifier.ScanWorkflow
import Verifier.SelectorTrace
import Verifier.StreamGuarantee
import Verifier.StreamReplay
import Compiler
import Compiler.Publish

open Gnosis.Verifier

open Gnosis.Compiler (publish)

private def separateOutput (output : String) (inputs : List String) : IO Bool := do
  if output.startsWith "--" || inputs.contains output then return false
  if <- (System.FilePath.mk output).pathExists then
    let actual <- IO.FS.realPath output
    for path in inputs do
      if <- (System.FilePath.mk path).pathExists then
        if actual == (<- IO.FS.realPath path) then return false
  return true

private def reportContracts {impl spec mapping proof : String} {deps : List String}
    (result : Stream.Copy.Verified impl spec mapping proof deps) : IO UInt32 := do
  for b in result.bindings do
    let some contract := result.contracts.find? (fun s => s.name == b.contract)
      | throw (IO.userError s!"missing verified contract '{b.contract}'")
    let target := Gnosis.Language.Tokens.qualify b.moduleName b.entry
    IO.println s!"proved {contract.name} for {target} over all admitted finite sessions within the declared bounds"
    for claim in contract.claims do
      IO.println s!"  checked {claim.name}"
  return 0

private def scanSnapshot (spec binding : String) (c : Stream.Scan.Contract) : String :=
  let inputs := Stream.Copy.Interface.Inputs.mk spec binding []
  (Lean.Json.mkObj [("format", Lean.toJson "gnosis-scan-interface-1"),
    ("contract", Lean.toJson (c.ns ++ "." ++ c.key)),
    ("scope", Lean.toJson "reading loop of gnosis_main only"),
    ("inputs", Lean.toJson inputs)]).pretty ++ "\n"

private def proveStreams (implementation specification binding proof : String)
    (dependencies : List String := []) (output : Option String := none)
    (review : Option String := none) (provider : Option Gnosis.Language.Cli.Library := none) : IO UInt32 := do
  if Stream.Scan.isScan specification then
    if !dependencies.isEmpty then
      IO.eprintln "gnosis-workflow: scans do not support external imports"
      return 2
    match Stream.Scan.verify implementation specification binding proof provider with
    | .error msg => IO.eprintln s!"gnosis-workflow: {msg}"; return 1
    | .ok v =>
      if let some text := review then
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (scanSnapshot specification binding v.contract) text then
          IO.eprintln s!"gnosis-workflow: {msg}"
          return 1
      if let some file := output then
        match v.emit with
        | .error msg => IO.eprintln s!"gnosis-workflow: {msg}"; return 1
        | .ok artifact => publish file artifact.ir
      IO.println s!"proved {v.contract.ns}.{v.contract.key} for the reading loop of gnosis_main"
      IO.println "  all read partitions below 2^63 bytes, including EOF and read failure"
      IO.println "  assumes the scan entry frame and byte service. Excludes driver and native code."
      return 0
  let checked := do
    let i <- Stream.Copy.Interface.resolve specification binding dependencies
    if let some text := review then
      discard (i.compareReview text)
    i.verify implementation proof
  match checked with
  | .error message =>
    IO.eprintln s!"gnosis-workflow: {message}"
    return 1
  | .ok result =>
    if let some file := output then
      match result.emit Gnosis.Compiler.Machine.checked with
      | .error message => IO.eprintln s!"gnosis-workflow: {message}"; return 1
      | .ok artifact => publish file artifact.ir
    reportContracts result

private def imports : List String -> Option (List String)
  | [] => some []
  | "--import" :: file :: more => (imports more).map (fun xs => file :: xs)
  | _ => none

private def options (args : List String) : Option (Prod (Option String) (List String)) :=
  match args with
  | "--against" :: review :: more => (imports more).map (fun files => (some review, files))
  | _ => (imports args).map (fun files => (none, files))

private def reviewText : Option String -> IO (Option String)
  | some file => return some (<- IO.FS.readFile file)
  | none => return none

private def failWith (message : String) (code : UInt32 := 1) : IO UInt32 := do
  IO.eprintln s!"gnosis-workflow: {message}"
  return code

open Stream.Copy.Writer.Imported in
private def withReview (spec bind ws wb : String) (args : List String)
    (act : {a : Inputs} -> Review a -> IO UInt32) : IO UInt32 := do
  let some (snapshot, files) := options args
    | return <- failWith "expected optional --against FILE followed by --import FILE for each library" 2
  let inputs : Inputs := .mk (.mk (<- IO.FS.readFile spec) (<- IO.FS.readFile bind)
    (<- files.mapM (fun file : String => IO.FS.readFile file)))
    (<- IO.FS.readFile ws) (<- IO.FS.readFile wb)
  match review inputs with
  | .error msg => failWith msg
  | .ok resolved =>
    if let some text <- reviewText snapshot then
      if let .error msg := resolved.compare text then return <- failWith msg
    act resolved

private def linkedStreams (impl spec bind proof wi ws wb wp : String)
    (args : List String) (output : Option String := none)
    (units : Option (Prod String String) := none) : IO UInt32 := do
  if let some dest := output then
    if !(<- separateOutput dest ([impl,spec,bind,proof,wi,ws,wb,wp] ++ args)) then
      return <- failWith "expected a separate output file" 2
  withReview spec bind ws wb args fun r => do
    match r.verify (<- IO.FS.readFile impl) (<- IO.FS.readFile proof)
        (<- IO.FS.readFile wi) (<- IO.FS.readFile wp) with
    | .error msg => failWith msg
    | .ok checked =>
      if let some (left, right) := units then
        match Stream.Copy.Writer.Imported.checkUnits checked.closed
            (<- IO.FS.readFile left) (<- IO.FS.readFile right) with
        | .error msg => return <- failWith msg
        | .ok _ => IO.println "checked both LLVM modules against the linked source definitions"
      if let some file := output then
        match checked.closed.emit Gnosis.Compiler.Machine.checked with
        | .error msg => return <- failWith msg
        | .ok emitted => publish file emitted.ir
      IO.println s!"proved {r.writer.name} for {r.writer.symbol} and resolved its calls"
      for (b,s) in r.caller.exports do
        IO.println s!"proved {s.name} for {b.entry} over all admitted finite sessions within the declared bounds"
        for claim in s.claims do IO.println s!"  checked {claim.name}"
      return 0

private def emitUnit (caller : Bool) (impl ws wb output : String) : IO UInt32 := do
  if !(<- separateOutput output [impl,ws,wb]) then return <- failWith "expected a separate output file" 2
  let spec <- IO.FS.readFile ws
  let bind <- IO.FS.readFile wb
  match Stream.Copy.Writer.Imported.resolve spec bind with
  | .error msg => failWith msg
  | .ok w =>
    let build := if caller then Stream.Copy.Writer.Imported.emitCaller w
                 else Stream.Copy.Writer.Imported.emitWriter w
    match build (<- IO.FS.readFile impl) with
    | .error msg => failWith msg
    | .ok ir => publish output ir; return 0

open Stream.Copy.Writer.Imported in
private def replayLinked (src inputs replies wi ws wb wp : String) : Except String Nat := do
  let w <- resolve ws wb
  let provider <- provide w wi wp
  let caller <- Gnosis.Language.ML.parseOpen [target w.symbol] src
  let p := Gnosis.Language.Linking.link caller (target w.symbol) provider.checked.stmt
  let some f := Gnosis.Language.lookupFunction p "gnosis_main" | throw "missing gnosis_main"
  if p.entry != f.name || f.params.map Prod.snd != [.i32] || f.result != .i32 then
    throw "expected gnosis_main : i32 -> i32"
  let batch <- Stream.Replay.checkBatch p inputs replies
  return batch.spec.cases.length

private def withCli (impl spec bind proof : String)
    (act : {li ls lb lp : String} -> Cli.Verified li ls lb lp -> IO UInt32) : IO UInt32 := do
  match Cli.verify (<- IO.FS.readFile impl) (<- IO.FS.readFile spec)
      (<- IO.FS.readFile bind) (<- IO.FS.readFile proof) with
  | .error msg => failWith msg
  | .ok checked =>
    IO.println "proved Gnosis.Cli.Advance for every event and lookahead (controller only)"
    act checked

private def cliBuild (impl spec bind proof li ls lb lp : String)
    (rest : List String) (output : Option String := none) : IO UInt32 := do
  let flags := rest.takeWhile (fun s => s != "--")
  let requested := rest.drop flags.length
  let some (review, files) := options flags
    | return <- failWith "expected optional --against FILE and --import FILE for each library" 2
  if let some out := output then
    if !requested.isEmpty then return <- failWith "use --prove for an invocation check" 2
    if !(<- separateOutput out ([impl,spec,bind,proof,li,ls,lb,lp] ++ review.toList ++ files)) then
      return <- failWith "expected a separate output file" 2
  withCli li ls lb lp fun v => do
    let src <- IO.FS.readFile impl
    let contract <- IO.FS.readFile spec
    let mapping <- IO.FS.readFile bind
    let evidence <- IO.FS.readFile proof
    let deps <- files.mapM (fun path : String => IO.FS.readFile path)
    let snapshot <- reviewText review
    if Stream.Scan.isScan contract then
      if !requested.isEmpty then return <- failWith "invocation checking requires a separate copy selector" 2
      return <- proveStreams src contract mapping evidence deps output snapshot (some v.lib)
    let checked := do
      let i <- Stream.Copy.Interface.resolve contract mapping deps
      if let some text := snapshot then discard (i.compareReview text)
      CliCopy.verify v i src evidence
    match checked with
    | .error msg => failWith msg
    | .ok c =>
      if let some out := output then
        match c.emit with
        | .error msg => return <- failWith msg
        | .ok artifact => publish out artifact.ir
      if let "--" :: args := requested then
        match c.invocation (args.map (fun a => a.toUTF8.data.toList)) 10000 with
        | .error msg => return <- failWith msg
        | .ok inv =>
          IO.println (Cli.Selector.summary inv.selected)
          IO.println "  checked this invocation through modeled handoff to the copy contract"
          if inv.generalize.isSome then
            let n := inv.selected.result.operands.length
            IO.println s!"  proved selection and copy for all {n}-operand lists after --"
      else
        IO.println "  copy contract starts with the selected operands. Excludes startup and native code."
      reportContracts c.core

private def replayInputs (lib : Gnosis.Language.Cli.Library) (src cases replies : String) :
    Except String Nat := do
  let inputs <- Gnosis.Language.Cli.splitInputs lib src
  let core <- Gnosis.Language.Source.parseProgram inputs.implementation
  if !Stream.Replay.entryMatches core then throw "expected one gnosis_main : i32 -> i32"
  let batch <- Stream.Replay.checkBatch (inputs.attach core) cases replies
  return batch.spec.cases.length

def main (args : List String) : IO UInt32 := do
  match args with
  | "--check-selector" :: impl :: "--cli" :: li :: ls :: lb :: lp :: "--" :: argv =>
    withCli li ls lb lp fun v => do
      match Cli.Selector.report v (<- IO.FS.readFile impl) argv with
      | .error msg => failWith msg
      | .ok summary => IO.println summary; return 0
  | ["--check-cli", li, ls, lb, lp] => withCli li ls lb lp fun _ => pure 0
  | "--prove" :: impl :: spec :: bind :: proof :: "--cli" :: li :: ls :: lb :: lp :: rest =>
    cliBuild impl spec bind proof li ls lb lp rest
  | "--build" :: impl :: spec :: bind :: proof :: out :: "--cli" :: li :: ls :: lb :: lp :: rest =>
    cliBuild impl spec bind proof li ls lb lp rest (some out)
  | ["--replay-streams", impl, cases, replies, "--cli", li, ls, lb, lp] =>
    withCli li ls lb lp fun v => do
      match replayInputs v.lib (<- IO.FS.readFile impl) (<- IO.FS.readFile cases)
          (<- IO.FS.readFile replies) with
      | .error msg => failWith msg
      | .ok n => IO.println s!"PASS {n} stream replay tests on selected operands"; return 0
  | ["--emit-caller", impl, ws, wb, output] => emitUnit true impl ws wb output
  | ["--emit-writer", impl, ws, wb, output] => emitUnit false impl ws wb output
  | "--check-link" :: impl :: spec :: bind :: proof :: left :: right :: "--writer" ::
      wi :: ws :: wb :: wp :: rest =>
    linkedStreams impl spec bind proof wi ws wb wp rest none (some (left,right))
  | "--interface" :: spec :: bind :: "--writer" :: ws :: wb :: rest =>
    withReview spec bind ws wb rest fun r => do IO.print r.render; return 0
  | ["--check-writer", wi, ws, wb, wp] =>
    let spec <- IO.FS.readFile ws
    let bind <- IO.FS.readFile wb
    match Stream.Copy.Writer.Imported.resolve spec bind with
    | .error msg => failWith msg
    | .ok w =>
      match Stream.Copy.Writer.Imported.provide w (<- IO.FS.readFile wi) (<- IO.FS.readFile wp) with
      | .error msg => failWith msg
      | .ok _ => IO.println s!"proved {w.name} for {w.symbol}"; return 0
  | "--check-caller" :: impl :: spec :: bind :: proof :: "--writer" :: ws :: wb :: rest =>
    withReview spec bind ws wb rest fun r => do
      match Stream.Copy.Writer.Imported.checkCaller r.caller r.writer
          (<- IO.FS.readFile impl) (<- IO.FS.readFile proof) with
      | .error msg => failWith msg
      | .ok _ =>
        IO.println s!"checked open caller, requires {r.writer.name} for {r.writer.symbol}"
        return 0
  | "--prove" :: impl :: spec :: bind :: proof :: "--writer" :: wi :: ws :: wb :: wp :: rest =>
    linkedStreams impl spec bind proof wi ws wb wp rest
  | "--build" :: impl :: spec :: bind :: proof :: out :: "--writer" :: wi :: ws :: wb :: wp :: rest =>
    linkedStreams impl spec bind proof wi ws wb wp rest (some out)
  | "--interface" :: spec :: bind :: rest =>
    let some files := imports rest
      | IO.eprintln "expected --import FILE for each library"; return 2
    let specification <- IO.FS.readFile spec
    let mapping <- IO.FS.readFile bind
    if Stream.Scan.isScan specification then
      if !files.isEmpty then return <- failWith "scans do not support external imports" 2
      match Stream.Scan.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok c =>
        if let .error msg := Stream.Scan.parseBinding c mapping then return <- failWith msg
        IO.print (scanSnapshot specification mapping c)
        return 0
    match Stream.Copy.Interface.resolve specification mapping
        (<- files.mapM (fun file : String => IO.FS.readFile file)) with
    | .ok checked => IO.print checked.render; return 0
    | .error message => IO.eprintln s!"gnosis-workflow: {message}"; return 1
  | "--build" :: impl :: spec :: bind :: proof :: output :: rest =>
    let some (review, files) := options rest
      | IO.eprintln "expected optional --against FILE followed by --import FILE for each library"; return 2
    if !(<- separateOutput output ([impl,spec,bind,proof] ++ review.toList ++ files)) then
      IO.eprintln "expected a separate output file"
      return 2
    proveStreams (<- IO.FS.readFile impl) (<- IO.FS.readFile spec)
      (<- IO.FS.readFile bind) (<- IO.FS.readFile proof)
      (<- files.mapM (fun file : String => IO.FS.readFile file)) (some output) (<- reviewText review)
  | "--prove" :: impl :: spec :: bind :: proof :: rest =>
    let some (review, files) := options rest
      | IO.eprintln "expected optional --against FILE followed by --import FILE for each library"; return 2
    proveStreams (<- IO.FS.readFile impl) (<- IO.FS.readFile spec)
      (<- IO.FS.readFile bind) (<- IO.FS.readFile proof) (<- files.mapM (fun file : String => IO.FS.readFile file))
      none (<- reviewText review)
  | ["--replay-streams", impl, inputs, replies, "--writer", wi, ws, wb, wp] =>
    match replayLinked (<- IO.FS.readFile impl) (<- IO.FS.readFile inputs) (<- IO.FS.readFile replies)
        (<- IO.FS.readFile wi) (<- IO.FS.readFile ws) (<- IO.FS.readFile wb) (<- IO.FS.readFile wp) with
    | .error msg => failWith msg
    | .ok n => IO.println s!"PASS {n} linked stream replay tests"; return 0
  | ["--replay-streams", implementation, inputs, replies] =>
    match Stream.Replay.verify (<- IO.FS.readFile implementation)
        (<- IO.FS.readFile inputs) (<- IO.FS.readFile replies) with
    | .error message =>
      IO.eprintln s!"gnosis-workflow: {message}"
      return 1
    | .ok result =>
      IO.println s!"PASS {result.spec.cases.length} stream replay tests"
      return 0
  | [implementation, specification, binding, proof] =>
    proveStreams (<- IO.FS.readFile implementation) (<- IO.FS.readFile specification)
      (<- IO.FS.readFile binding) (<- IO.FS.readFile proof)
  | _ =>
    IO.eprintln "usage: gnosis-workflow --interface SPEC BIND [--import FILE]..."
    IO.eprintln "       gnosis-workflow --prove IMPL SPEC BIND PROOF [--against FILE] [--import FILE]..."
    IO.eprintln "       gnosis-workflow --build IMPL SPEC BIND PROOF OUTPUT.ll [--against FILE] [--import FILE]..."
    IO.eprintln "       --interface and --check-caller IMPL SPEC BIND PROOF accept --writer SPEC BIND"
    IO.eprintln "       --prove and --build accept --writer IMPL SPEC BIND PROOF before --against and --import"
    IO.eprintln "       gnosis-workflow --check-cli IMPL SPEC BIND PROOF"
    IO.eprintln "       --prove and --build accept --cli IMPL SPEC BIND PROOF before --against and --import"
    IO.eprintln "       append -- [ARG ...] to --prove with --cli to check one copy invocation"
    IO.eprintln "       gnosis-workflow --check-writer IMPL SPEC BIND PROOF"
    IO.eprintln "       gnosis-workflow (--emit-caller | --emit-writer) IMPL WRITER.spec WRITER.bind OUTPUT.ll"
    IO.eprintln "       gnosis-workflow --check-link IMPL SPEC BIND PROOF CLIENT.ll WRITER.ll --writer IMPL SPEC BIND PROOF [--against FILE] [--import FILE]..."
    IO.eprintln "       gnosis-workflow IMPL SPEC BIND PROOF"
    IO.eprintln "       gnosis-workflow --check-selector IMPL --cli IMPL SPEC BIND PROOF -- [ARG ...]"
    IO.eprintln "       gnosis-workflow --replay-streams IMPL INPUTS REPLIES [--writer IMPL SPEC BIND PROOF | --cli IMPL SPEC BIND PROOF]"
    pure 2
