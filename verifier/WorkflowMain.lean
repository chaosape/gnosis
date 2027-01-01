import Verifier.HeapBuild
import Verifier.Effects
import Verifier.ApiProduct
import Verifier.Review
import Verifier.CommandWorkflow
import Verifier.ExecutionWorkflow
import Verifier.FileInclusion
import Logic.Reasoning.Higher.Format
import Verifier.BufferWorkflow
import Verifier.StreamUnits
import Verifier.ScanWorkflow
import Verifier.SelectorTrace
import Verifier.StreamGuarantee
import Verifier.StreamReplay
import Compiler
import Compiler.Publish

open Gnosis.Verifier Gnosis.Verifier.Review

open Gnosis.Compiler (publish separateOutput)

private def failWith (message : String) (code : UInt32 := 1) : IO UInt32 := do
  IO.eprintln s!"gnosis-workflow: {message}"
  return if code == 1 then Limits.status message else code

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

open Gnosis.Prover.Reasoning

private def conclusion (names : List String) : Form -> String
  | .atom n => names[n]?.getD s!"slot{n}"
  | .bottom => "bottom"
  | .both a b => "(" ++ conclusion names a ++ " and " ++ conclusion names b ++ ")"
  | .either a b => "(" ++ conclusion names a ++ " or " ++ conclusion names b ++ ")"
  | .arrow a b => "(" ++ conclusion names a ++ " -> " ++ conclusion names b ++ ")"

private def reportTheory {A : Type} (kind : String) (t : Ground.Theory A) : IO Unit := do
  for (name,goal) in t.claims do
    IO.println s!"  R checked {kind} {name} = {conclusion (t.atoms.map Prod.fst) goal}"

private def reportExits (t : Stream.Exits.Contract) : IO Unit := do
  reportTheory "CLI exit claim" t
  IO.println "  exit atoms use in-range arguments and independent byte replies"
  IO.println "  covers requests and status. Excludes delivery and native conformance."

private def reportClaims (t : Stream.EntryCase.Theory) : IO Unit := do
  if !t.claims.isEmpty then
    reportTheory "execution claim" t
    IO.println "  execution atoms use the stated argument patterns and schedules in SL and both compiler models"
    IO.println "  schedules require legal modeled resources. Actual service choices and native conformance remain external."

private def reportExamples (rows : List Stream.EntryCase) : IO Unit := do
  if !rows.isEmpty then
    IO.println s!"  checked {rows.length} reviewed entry executions in SL and both compiler models"
    IO.println "  replay uses the supplied replies with checked buffer and descriptor transitions"

private def proveStreams (implementation specification binding proof : String)
    (dependencies : List String := []) (output : Option String := none)
    (review : Option String := none) (provider : Option Gnosis.Language.Cli.Library := none)
    (lemmas : Gnosis.Prover.Reasoning.Library := []) : IO UInt32 := do
  if Stream.Executions.recognizes specification then
    if !dependencies.isEmpty || provider.isSome then return <- failWith "unexpected execution dependency" 2
    if let some text := review then
      match Stream.Executions.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok contract =>
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (executionSnapshot specification binding contract) text then return <- failWith msg
    match Stream.Executions.verify implementation specification binding proof lemmas with
    | .error msg => return <- failWith msg
    | .ok v =>
      if let some file := output then
        match v.emit with
        | .error msg => return <- failWith msg
        | .ok ir => publish file ir
      reportClaims v.contract.theory
      for helper in v.contract.helpers do
        IO.println s!"  R checked helper {helper.name} for {helper.branches.length} cases with retained caller resources"
      if let some d := v.contract.loops then
        reportTheory "loop induction" d
        IO.println "  loop atoms quantify over finite paths to the declared exit for in-range argv"
        IO.println "  reply coverage is relative to each declared policy. Excludes unconditional termination and native conformance."
        let selected := v.inductionProof.map (fun o => o.proof.selected) |>.getD []
        for (name,atom) in d.atoms do
          unless selected.contains name do continue
          if let some (.countAny events) := atom.progress then
            let labels := events.map fun (op,r) =>
              match r with
              | none => op.signature.name
              | some (.i64 v) => s!"{op.signature.name} = {v}"
              | some (.i32 v) => s!"{op.signature.name} = {v}"
              | some _ => s!"{op.signature.name} = unit"
            IO.println s!"  {name} excludes infinite paths with finitely many [{String.intercalate ", " labels}] events"

        if output.isSome && d.atoms.all (fun e => Stream.ProtocolLoop.Inclusion.eligible e.2) then
          IO.println "  for in-range argv and sufficient capacity in the file interpreter,"
          IO.println "  every completed file trace with modeled buffer and byte services follows a checked protocol"
          IO.println "  success requires input EOF and equality of received and accepted bytes"
          IO.println "  every legal prefix between calls admits a completion from the same buffer state"
      return 0
  else if Stream.BufferSource.recognizes specification then
    if !dependencies.isEmpty || provider.isSome then
      IO.eprintln "gnosis-workflow: unexpected dependency in buffer workflow"
      return 2
    if let some text := review then
      match Stream.BufferSource.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok contract =>
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (bufferSnapshot specification binding contract) text then return <- failWith msg
    match Stream.BufferSource.verify implementation specification binding proof lemmas with
    | .error msg => return <- failWith msg
    | .ok v =>
      if let some file := output then
        match v.emit with
        | .error msg => return <- failWith msg
        | .ok ir => publish file ir
      IO.println s!"proved {v.policy.ns}.{v.policy.name} for gnosis_main on all i32 arguments"
      IO.println s!"  safety and exact return pairs under every allocator limit >= {v.policy.limit}"
      IO.println s!"  replayed {v.policy.cases.length} required executions. Excludes termination and native code."
      return 0
  if Stream.Scan.isScan specification then
    if !dependencies.isEmpty then
      IO.eprintln "gnosis-workflow: scans do not support external imports"
      return 2
    if let some text := review then
      match Stream.Scan.resolve specification binding with
      | .error msg => return <- failWith msg
      | .ok contract =>
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (scanSnapshot specification binding contract) text then return <- failWith msg
    match Stream.Scan.verify implementation specification binding proof provider lemmas with
    | .error msg => return <- failWith msg
    | .ok v =>
      if let some file := output then
        match v.emit with
        | .error msg => return <- failWith msg
        | .ok artifact => publish file artifact.ir
      if provider.isSome then IO.println "  checked the reference argument grammar against the specification"
      if !v.proofs.terms.isEmpty then
        IO.println "  R checked parsing for every successful leaf invocation within argv bounds"
        IO.println "  covers the option loop exit, cursor and slots. Later use of flags is outside this claim."
      reportExamples v.examples.rows
      reportClaims v.examples.theory
      IO.println s!"proved {v.contract.ns}.{v.contract.key} for the {v.contract.spec.names.active} loop of gnosis_main"
      IO.println "  all read partitions below 2^63 bytes, including EOF and read failure"
      if let some plan := v.contract.paths then
        reportTheory "entry path claim" plan.theory
        IO.println "  only the formulas above are certified. Each path atom has its own operand and reply domain."
        IO.println "  excludes unlisted service behavior, external delivery and native conformance"
      else
        IO.println "  this loop proof assumes the entry frame and byte service. Excludes driver and native code."
      if let some d := v.contract.exits then reportExits d
      if let some d := v.contract.fold then
        reportTheory "operand induction" d.theory
        IO.println "  operand atoms use their declared failures and modular i64 totals"
        IO.println "  assumes allocation success and bounded inputs. Excludes native conformance."
      return 0
  if !lemmas.isEmpty then return <- failWith "this workflow has no R proof section" 2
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
  | some file => return some (<- Limits.read file)
  | none => return none

open Gnosis.Prover.Reasoning in
private def withLemmas (args : List String)
    (act : Library -> List String -> IO UInt32) (lib : Library := []) : IO UInt32 := do
  match args with
  | "--lemmas" :: spec :: proof :: rest =>
    match ReasoningProof.load (<- Limits.read spec) (<- Limits.read proof) lib with
    | .error msg => failWith s!"{spec}, {proof}: {msg}"
    | .ok next => withLemmas rest act next
  | _ => act lib args

-- The expected claim is exported from the spec alone. Proof export
-- uses the independent wire envelope accepted by logic-check.
open Logic.Reasoning.Higher.Wire Gnosis.Prover.Reasoning in
private def reason (spec : String) (proof key : Option String)
    (args : List String) : IO UInt32 := do
  match ReasoningProof.readTheory (<- Limits.read spec) with
  | .error msg => failWith s!"{spec}: {msg}"
  | .ok t =>
    withLemmas args fun lib rest => do
      if !rest.isEmpty then return <- failWith "expected --lemmas SPEC PROOF" 2
      let mut db := []
      if let some file := proof then
        match t.check (<- Limits.read file) lib with
        | .error msg => return <- failWith s!"{file}: {msg}"
        | .ok results => db := results
      if let some name := key then
        let some p := t.statements.lookup name | return <- failWith s!"unknown theorem '{name}'"
        let raw <- if proof.isNone then pure (claim [] p.body).encode else do
          let some l := db.lookup (t.ns ++ "." ++ name) | return <- failWith "missing proof"
          pure (direct (l.build slot))
        IO.println (render (emit raw []))
      else
        for (name,_) in db do IO.println s!"R checked {name}"
      return 0

open Stream.Copy.Writer.Imported in
private def withReview (spec bind ws wb : String) (args : List String)
    (act : {a : Inputs} -> Review a -> IO UInt32) : IO UInt32 := do
  let some (snapshot, files) := options args
    | return <- failWith "expected optional --against FILE followed by --import FILE for each library" 2
  let inputs : Inputs := .mk (.mk (<- Limits.read spec) (<- Limits.read bind)
    (<- files.mapM (fun file : String => Limits.read file)))
    (<- Limits.read ws) (<- Limits.read wb)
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
    match r.verify (<- Limits.read impl) (<- Limits.read proof)
        (<- Limits.read wi) (<- Limits.read wp) with
    | .error msg => failWith msg
    | .ok checked =>
      if let some (left, right) := units then
        match Stream.Copy.Writer.Imported.checkUnits checked.closed
            (<- Limits.read left) (<- Limits.read right) with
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
  let spec <- Limits.read ws
  let bind <- Limits.read wb
  match Stream.Copy.Writer.Imported.resolve spec bind with
  | .error msg => failWith msg
  | .ok w =>
    let build := if caller then Stream.Copy.Writer.Imported.emitCaller w
                 else Stream.Copy.Writer.Imported.emitWriter w
    match build (<- Limits.read impl) with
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
  match Cli.verify (<- Limits.read impl) (<- Limits.read spec)
      (<- Limits.read bind) (<- Limits.read proof) with
  | .error msg => failWith msg
  | .ok checked =>
    IO.println "proved Gnosis.Cli.Advance for every event and lookahead (controller only)"
    act checked

private def cliBuild (impl spec bind proof li ls lb lp : String)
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

private def replayInputs (lib : Gnosis.Language.Cli.Library) (src cases replies : String) :
    Except String Nat := do
  let inputs <- Gnosis.Language.Cli.splitInputs lib src
  let core <- Gnosis.Language.Source.parseProgram inputs.implementation
  discard (Cli.Driver.check (inputs.attach core))
  let batch <- Stream.Replay.checkBatch (inputs.attach core) cases replies
  return batch.spec.cases.length

/-- Export the generated presentation without executing the user's program. -/
private def pages (impl provider : String) : Except String String := do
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

-- This is only the R composition rule. Program verification supplies
-- the meanings of its premises and proves the program-specific facts.
open Logic.Reasoning.Higher.Wire Gnosis.Prover.Reasoning in
private def loopEvidence (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.println (render (emit (claim LoopRule.obligation.rules LoopRule.obligation.goal).encode []))
    return 0
  | impl :: spec :: binding :: proof :: more =>
    withLemmas more fun lib rest => do
      if !rest.isEmpty then return <- failWith "expected --lemmas SPEC PROOF" 2
      match Stream.Executions.verify (<- Limits.read impl) (<- Limits.read spec)
          (<- Limits.read binding) (<- Limits.read proof) lib with
      | .error msg => failWith msg
      | .ok v =>
        let some tree := v.loops.composition | return <- failWith "no protocol induction"
        IO.println (render tree.val)
        return 0
  | _ => failWith "expected IMPL SPEC BIND PROOF" 2

private def devices : List String -> IO (Except String (List ApiTheory.Product.Device))
  | [] => return .ok []
  | spec :: binding :: proof :: rest => do
    match ApiTheory.Product.device (<- Limits.read spec) (<- Limits.read binding) (<- Limits.read proof) with
    | .error msg => return .error s!"{spec}: {msg}"
    | .ok d =>
      match rest with
      | [] => return .ok [d]
      | "--api" :: s :: xs => return ((<- devices (s :: xs)).map (d :: .))
      | _ => return .error "expected another --api SPEC BIND PROOF"
  | _ => return .error "incomplete API arguments"

private def checkDevices {i s b p : String} (program : Stream.Executions.Verified i s b p)
    (ds : List ApiTheory.Product.Device) (ir : String) : Except String Unit := do
  match h : program.emit with
  | .error msg => throw msg
  | .ok text =>
    if same : text = ir then
      have exactFile := h.trans (congrArg Except.ok same)
      match ds with
      | [d] => discard <| ApiTheory.checkProgramLink program d.link ir exactFile
      | _ => discard <| ApiTheory.Product.check program ds ir exactFile
    else throw "supplied IR differs from checked program"

private def programApis (args : List String) : IO UInt32 := do
  let fields := args.takeWhile (fun x => x != "--program")
  let ["--program",impl,claims,mapping,derivation,file] := args.drop fields.length
    | return <- failWith "expected --program IMPL SPEC BIND PROOF FILE.ll" 2
  match <- devices fields with
  | .error msg => failWith msg
  | .ok ds =>
    match Stream.Executions.verify (<- Limits.read impl) (<- Limits.read claims)
        (<- Limits.read mapping) (<- Limits.read derivation) with
    | .error msg => failWith msg
    | .ok program =>
      match checkDevices program ds (<- Limits.read file) with
      | .error msg => failWith msg
      | .ok _ =>
        for d in ds do reportTheory s!"{d.checked.contract.ns} API claim" d.checked.contract.theory
        reportTheory "execution claim" program.contract.theory
        let names := String.intercalate ", " (ds.map fun d => d.checked.contract.ns)
        IO.println s!"  {program.contract.ns} matches {names} on established execution schedules and exact emitted IR"
        if let some plan := program.contract.loops then
          reportTheory "loop claim" plan
          IO.println "  includes every finite path to exit under established loop protocols"
        IO.println "  initial argument probes are separate. Excludes other replies, liveness and native conformance."
        return 0

private def runWorkflow (args : List String) : IO UInt32 := do
  if let "--api" :: rest := args then
    if rest.contains "--program" then return <- programApis rest
  match args with
  | ["--loop-claim"] => loopEvidence []
  | "--loop-proof" :: impl :: rest => loopEvidence (impl :: rest)
  | ["--memory",impl,spec,binding,proof,mode,file] =>
    if mode != "--check" && mode != "--emit" then return <- failWith "expected --check or --emit" 2
    if mode == "--emit" && !(<- separateOutput file [impl,spec,binding,proof]) then
      return <- failWith "expected a separate output file" 2
    let existing <- if mode == "--check" then some <$> Limits.read file else pure none
    match MemoryWorkflow.Build.build (<- Limits.read impl) (<- Limits.read spec)
        (<- Limits.read binding) (<- Limits.read proof) existing with
    | .error msg => failWith msg
    | .ok (.mk ir a) =>
      if mode == "--emit" then publish file ir
      reportTheory "memory claim" a.input.contract.theory
      IO.println s!"  {a.input.source.moduleName}.{a.input.name}, checked ML and decoded heap IR"
      IO.println "  Same ordered effects, result and cleanup for proved cases. Excludes native execution."
      return 0
  | ["--memory",impl,spec,binding,proof] =>
    let source <- Limits.read impl
    let text <- Limits.read spec
    let mapping <- Limits.read binding
    let evidence <- Limits.read proof
    match h : MemoryWorkflow.parseSpec text with
    | .error msg => failWith msg
    | .ok c =>
      if c.theory.atoms.any (fun a => a.2.calls.isSome) then
        match MemoryWorkflow.Mixed.verify source text mapping evidence c h with
        | .error msg => failWith msg
        | .ok v =>
          reportTheory "memory claim" v.contract.theory
          IO.println s!"  {v.source.moduleName}.{v.name}, checked ML control, ordered heap and service paths, cleanup"
          IO.println "  declared inputs and replies only. Excludes native execution."
          return 0
      else
        match MemoryWorkflow.verify source text mapping evidence with
        | .error msg => failWith msg
        | .ok v =>
          reportTheory "memory claim" v.contract.theory
          IO.println s!"  {v.source.fn.name}, checked ML, allocator limit {v.contract.limit}, modeled cases only"
          return 0
  | ["--api",spec,binding,proof,"--provider",model,evidence] =>
    match ApiTheory.verify (<- Limits.read spec) (<- Limits.read proof) with
    | .error msg => failWith msg
    | .ok api =>
      match ApiTheory.verify (<- Limits.read model) (<- Limits.read evidence) with
      | .error msg => failWith s!"provider: {msg}"
      | .ok provider =>
        match ApiTheory.link api.contract provider.contract (<- Limits.read binding) with
        | .error msg => failWith msg
        | .ok _ =>
          reportTheory "API claim" api.contract.theory
          reportTheory "provider claim" provider.contract.theory
          IO.println s!"  {provider.contract.ns} refines {api.contract.ns} for finite modeled traces"
          IO.println "  excludes progress, availability and native conformance"
          return 0
  | ["--api",spec,binding,proof] =>
    match ApiTheory.verify (<- Limits.read spec) (<- Limits.read proof) with
    | .error msg => failWith msg
    | .ok api =>
      match ApiTheory.external api.contract (<- Limits.read binding) with
      | .error msg => failWith msg
      | .ok link =>
        reportTheory "API claim" api.contract.theory
        for (key,target) in link.table do
          IO.println s!"  {key} = {target.signature.name} ({target.signature.symbol})"
        IO.println "  checked stream signatures only. External behavior is assumed."
        return 0
  | ["--api",spec,proof] =>
    match ApiTheory.verify (<- Limits.read spec) (<- Limits.read proof) with
    | .error msg => failWith msg
    | .ok v =>
      reportTheory "API claim" v.contract.theory
      IO.println "  covers the declared transition relation. Runtime conformance is external."
      return 0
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
  | ["--check-writer", wi, ws, wb, wp] =>
    let spec <- Limits.read ws
    let bind <- Limits.read wb
    match Stream.Copy.Writer.Imported.resolve spec bind with
    | .error msg => failWith msg
    | .ok w =>
      match Stream.Copy.Writer.Imported.provide w (<- Limits.read wi) (<- Limits.read wp) with
      | .error msg => failWith msg
      | .ok _ => IO.println s!"proved {w.name} for {w.symbol}"; return 0
  | "--check-caller" :: impl :: spec :: bind :: proof :: "--writer" :: ws :: wb :: rest =>
    withReview spec bind ws wb rest fun r => do
      match Stream.Copy.Writer.Imported.checkCaller r.caller r.writer
          (<- Limits.read impl) (<- Limits.read proof) with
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
    let specification <- Limits.read spec
    let mapping <- Limits.read bind
    if Stream.Commands.recognizes specification then
      if !files.isEmpty then return <- failWith "unexpected command dependency" 2
      match Stream.Commands.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok c =>
        if let .error msg := Stream.Commands.parseBind c mapping then return <- failWith msg
        IO.print (commandSnapshot specification mapping c)
        return 0
    if Stream.Executions.recognizes specification then
      if !files.isEmpty then return <- failWith "unexpected execution dependency" 2
      match Stream.Executions.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok c =>
        if let .error msg := Stream.Executions.parseBind c mapping then return <- failWith msg
        IO.print (executionSnapshot specification mapping c)
        return 0
    if Stream.BufferSource.recognizes specification then
      if !files.isEmpty then return <- failWith "buffer specifications use the built-in service" 2
      match Stream.BufferSource.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok c =>
        if let .error msg := Stream.BufferSource.parseBind c mapping then return <- failWith msg
        IO.print (bufferSnapshot specification mapping c)
        return 0
    if Stream.Scan.isScan specification then
      if !files.isEmpty then return <- failWith "scans do not support external imports" 2
      match Stream.Scan.resolve specification mapping with
      | .error msg => return <- failWith msg
      | .ok c =>
        IO.print (scanSnapshot specification mapping c)
        return 0
    match Stream.Copy.Interface.resolve specification mapping
        (<- files.mapM (fun file : String => Limits.read file)) with
    | .ok checked => IO.print checked.render; return 0
    | .error message => IO.eprintln s!"gnosis-workflow: {message}"; return 1
  | "--build" :: impl :: spec :: bind :: proof :: output :: rest =>
    if !(<- separateOutput output ([impl,spec,bind,proof] ++ rest)) then
      return <- failWith "expected a separate output file" 2
    withLemmas rest fun lemmas flags => do
      let some (review, files) := options flags
        | return <- failWith "expected optional --against FILE and --import FILE entries" 2
      proveStreams (<- Limits.read impl) (<- Limits.read spec)
        (<- Limits.read bind) (<- Limits.read proof)
        (<- files.mapM (fun file : String => Limits.read file)) (some output) (<- reviewText review) none lemmas
  | "--prove" :: impl :: spec :: bind :: proof :: rest =>
    withLemmas rest fun lemmas flags => do
      let some (review, files) := options flags
        | return <- failWith "expected optional --against FILE and --import FILE entries" 2
      proveStreams (<- Limits.read impl) (<- Limits.read spec)
        (<- Limits.read bind) (<- Limits.read proof)
        (<- files.mapM (fun file : String => Limits.read file)) none (<- reviewText review) none lemmas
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
  | [implementation, specification, binding, proof] =>
    proveStreams (<- Limits.read implementation) (<- Limits.read specification)
      (<- Limits.read binding) (<- Limits.read proof)
  | _ =>
    IO.eprintln "usage: gnosis-workflow --reason SPEC PROOF [--lemmas SPEC PROOF]..."
    IO.eprintln "       gnosis-workflow --r-claim SPEC NAME"
    IO.eprintln "       gnosis-workflow --loop-claim"
    IO.eprintln "       gnosis-workflow --loop-proof IMPL SPEC BIND PROOF [--lemmas SPEC PROOF]..."
    IO.eprintln "       gnosis-workflow --api SPEC PROOF"
    IO.eprintln "       gnosis-workflow --api SPEC BIND PROOF [--api SPEC BIND PROOF]... --program IMPL SPEC BIND PROOF FILE.ll"
    IO.eprintln "       gnosis-workflow --api SPEC BIND PROOF [--provider SPEC PROOF]"
    IO.eprintln "       gnosis-workflow --memory IMPL SPEC BIND PROOF [--emit FILE.ll | --check FILE.ll]"
    IO.eprintln "       gnosis-workflow --pages IMPL --cli CLI.impl"
    IO.eprintln "       gnosis-workflow --r-proof SPEC PROOF NAME [--lemmas SPEC PROOF]..."
    IO.eprintln "       --prove and --build accept --lemmas SPEC PROOF after --cli and before --against"
    IO.eprintln "       gnosis-workflow --interface SPEC BIND [--import FILE]..."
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

def main (args : List String) : IO UInt32 := do
  try
    if args == ["--limits"] then IO.println Limits.describe; return 0
    runWorkflow args
  catch e =>
    IO.eprintln s!"gnosis-workflow: {e}"
    return Limits.status e.toString
