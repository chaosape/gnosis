import Verifier.FoldObservation

/-! Expose ordered per-operand folds through the same R fact and
conclusion interface as finite execution claims. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning
open Gnosis.Verifier.Cli.OptionCode (options Sized)
open Gnosis.Verifier.Cli.OptionCode.Paths (keys Populated candidate)
open Symbolic (Every checkAll)

structure Contract where
  flags : Symbolic.Keys
  theory : Ground.Theory Policy

structure Outline where
  invariant : Invariant
  proof : Ground.Outline

private def octet : Parser UInt8 := do
  let some n := (<- nextToken).toNat? | throw "expected byte"
  if n > 255 then throw "invalid byte"
  return .ofNat n

private def fieldName (names : Names) : Parser String := do
  let v <- identifier
  if ![names.x,names.y,names.z].contains v then throw s!"unknown counter '{v}'"
  return v

def parse (key : String) (names : Names) (paths : Option Paths.Plan) : Parser (Option Contract) := do
  if !(<- accept "fold") then return none
  let some d := paths | throw "declare the stream block and flags before the fold"
  if d.channel.handle != 1 || d.channel.fd != 0 then throw "expected initial buffer 1 and stdin 0"
  let mut scope := d.switches.map fun x => (x, Symbolic.Guard.test x)
  while <- accept "let" do
    let x <- identifier
    if (scope.lookup x).isSome || x == "not" then throw "duplicate fold condition"
    expect "="
    scope := (x, <- Symbolic.condition scope) :: scope
  let defs <- declarations "def" (do
    let name <- ReasoningProof.ident
    expectWords "= foreach operands nonempty using"
    expect key
    expectWords "with buffer success and output any"
    expectWords "sum i64 fields"
    let fields <- EntryCase.items (do
      let x <- fieldName names
      let g <- if <- accept "when" then Symbolic.condition scope else pure Symbolic.Guard.yes
      return (g,x))
    if fields.isEmpty then throw "expected output columns"
    expect "to"
    let fd := Int32.ofInt (<- EntryCase.number 32)
    expect "separator"
    let space <- octet
    expect "newline"
    let ending <- octet
    expectWords "label operand totals"
    let text := (<- Cli.literal).toUTF8.data.toList
    expectWords "on input error report and continue on output error report and stop"
    return (name, Policy.mk (.mk fields fd space ending text) d.channel))
  let claims <- declarations "ensures" (do
    let name <- identifier
    expect ":"
    return (name, <- ReasoningProof.formula (defs.map Prod.fst)))
  expect "end"
  let theory : Ground.Theory Policy := .mk defs claims
  if !theory.positiveClaim then throw "expected positive fold conclusion"
  return some (.mk d.switches theory)

def parseProof (names : Names) (c : Option Contract) : Parser (Option Outline) := do
  let some d := c | return none
  expectWords "fold induction operands loop"
  let loop <- identifier
  expectWords "invariant"
  let scope := d.flags.map fun x => (x, Symbolic.Guard.test x)
  let cells <- EntryCase.items (do
    let name <- identifier
    expect "="
    let source <- match <- nextToken with
      | "running" => pure Field.running
      | "cursor" => pure Field.cursor
      | "remaining" => pure Field.remaining
      | "many" => pure Field.many
      | "status" => pure Field.status
      | "capacity" => pure Field.capacity
      | "handle" => pure Field.handle
      | "sum" => do pure (.total (<- fieldName names))
      | "flag" => do pure (.flag (<- Symbolic.condition scope))
      | key => throw s!"unknown invariant field '{key}'"
    return (name,source))
  if !(cells.map Prod.fst).Nodup then throw "duplicate loop variable"
  expectWords "induction label"
  let idx <- identifier
  let status <- identifier
  let off <- identifier
  let byte <- identifier
  expect "to"
  let fd := Int32.ofInt (<- EntryCase.number 32)
  expect "separator"
  let gap <- octet
  if ok : [byte,off,status,idx].Nodup then
    let echo := Echo.Layout.mk idx status off byte fd gap ok
    let proof <- EntryCase.proofSection (d.theory.atoms.map Prod.fst) "cases"
    expect "end"
    return some (.mk (.mk loop cells echo) proof)
  throw "aliased label loop variables"

def Covered (spec : String) (cmd : Cli.Command) :=
  Every [1,2] fun n => Every (Symbolic.subsets (keys (options cmd))) fun bits =>
    Populated spec cmd (.mk (some n) none []) bits

def HoldsUsing (run : EntryCase -> Prop) (s : Spec) (spec : String) (provider : Cli.Library) (cmd : Cli.Command)
    (k : Policy) :=
  Covered spec cmd /\
  forall i j l m (lib : Gnosis.Verifier.Cli.Verified i j l m), provider = lib.lib ->
  forall argv path r, Sized argv ->
    Gnosis.Verifier.Cli.Grammar.Admits spec argv.words (path,r) -> 0 < r.operands.length ->
    (exists vs : List (Visit k), matchesArgs vs r.operands) /\
    (forall rs : List Response, rs.map Response.arg = r.operands -> Every rs Response.allowed ->
      exists vs : List (Visit k), vs.map response = rs /\ matchesArgs vs r.operands /\ Every vs canonical) /\
    forall fin vs, matchesArgs vs r.operands ->
      let active := Gnosis.Verifier.Cli.OptionCode.Paths.flags (options cmd) r
      run (expected s k cmd argv r fin vs) /\
      Services argv k (expected s k cmd argv r fin vs).calls (attempted active vs) /\
      Accounting s active (decide (1 < r.operands.length)) fin vs (schedule s k cmd argv r fin vs).2

def Holds (p : Program) := HoldsUsing (EntryCase.Realized p)

variable {p : Program} {s : Spec} {a : Strategy} {spec proof : String}
  {provider : Cli.Library} {cmd : Cli.Command} {rows : Table}

def oracle (ctx : Paths.Context p s a spec proof provider cmd) (inv : Invariant) :
    Ground.Oracle (Holds p s spec provider cmd) := fun k => do
  let some body := Symbolic.findLoop inv.loop ctx.entry.tail | throw "unknown loop guard"
  let .up populated <- checkAll (q := fun n => Every (Symbolic.subsets (keys (options cmd)))
      (Populated spec cmd (.mk (some n) none []))) (fun n =>
      checkAll (candidate spec cmd ctx.reviewed (.mk (some n) none []))
        (Symbolic.subsets (keys (options cmd)))) [1,2]
  if shape : (inv.cells.head?.map Prod.fst = some inv.loop) /\
      (match inv.cells.head? with | some (_, .running) => true | _ => false) = true then
    if labelOK : inv.echo.out = k.print.out /\ inv.echo.gap = k.print.space /\ k.channel.handle = 1 then
      let .up checked <- checkEach p cmd ctx.entry.tail inv s a k body
      return .up (by
        refine .intro populated ?_
        intro i j l m lib same argv path r size ok nonempty
        subst provider
        have admitted := (Gnosis.Verifier.Cli.Grammar.reviewed_iff ctx.reviewed lib ..).mp ok
        have parsed := ctx.rules.parsingRule _ _ _ (Gnosis.Verifier.Cli.Grammar.reviewed_iff
          ctx.reviewed lib ..).mp (ctx.entry.parse lib ctx.leaf size) ok
        let .intro _ steps := ctx.steps
        have guard : Guarded inv := by
          unfold Guarded
          generalize inv.cells = xs at shape |-
          cases xs with
          | nil => simp at shape
          | cons x xs =>
            cases x with | mk name field =>
              cases field <;> simp at shape
              exact .intro xs (by rw [shape])
        have clean (x) (hit : List.Mem x r.operands) : Not (List.Mem 0 x) := by
          let .intro _ (.intro _ (.intro _ (.intro eq _))) := admitted.accounting
          exact argv.clean x (by rw [eq]; exact List.mem_append_right _ hit)
        refine .intro (visitsExist _ _ clean) (.intro ?_ ?_)
        . intro rs eq valid
          have h := cover k rs valid (by rw [eq]; exact clean)
          rw [eq] at h
          exact h
        intro fin vs matchArgs
        rw [<- expected_eq _ _ _ _ _ _ matchArgs]
        exact .intro (entry ctx.typed ctx.covered ctx.safe steps (.intro labelOK.1 labelOK.2.1)
          guard checked size admitted parsed nonempty fin vs matchArgs)
          (.intro (services s size admitted labelOK.2.2 fin vs matchArgs)
            (accounting s cmd argv r fin matchArgs)))
    throw "expected matching label format and the first buffer handle"
  throw "invariant must start with the active loop guard"

inductive Checked (p : Program) (s : Spec) (spec : String) :
    Option Cli.Library -> Option Cli.Command -> Option Contract -> Option Outline -> Type where
  | empty {lib cmd} : Checked p s spec lib cmd none none
  | proved {lib cmd c o} : c.flags = keys (options cmd) ->
    Ground.Certified c.theory (Holds p s spec lib cmd) o.proof ->
    Checked p s spec (some lib) (some cmd) (some c) (some o)

def check (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (safe : s.names.safe) (steps : validates s a rows)
    (lib : Library) (o : Option Outline) (plan : Option Contract)
    (service : Option Cli.Library) (command : Option Cli.Command)
    (reviewed : Gnosis.Verifier.Cli.Grammar.Reviewed spec command)
    (rules : LinkProof.Checked (Gnosis.Verifier.Cli.Grammar.claims spec) proof
      (LinkProof.required [LinkProof.parsing] command)) :
    Except String (Checked p s spec service command plan o) :=
  match plan, o with
  | none, none => .ok .empty
  | some d, some outline =>
    match service, command, reviewed, rules with
    | some provider, some cmd, review, rs => do
      if leaf : cmd.children = [] then
        if same : d.flags = keys (options cmd) then
          let e <- Gnosis.Verifier.Cli.OptionCode.link provider p p.entry cmd
          let ctx : Paths.Context p s a spec proof provider cmd :=
            .mk typed covered safe (.intro rows steps) review
              (by simpa [LinkProof.required, leaf] using rs) leaf e
          let cert <- Ground.check d.theory (oracle ctx outline.invariant) outline.proof lib
          return .proved same cert
        throw "fold flags do not match"
      throw "expected leaf command"
    | _, _, _, _ => .error "expected a linked parser"
  | _,_ => .error "missing fold evidence"

end Gnosis.Verifier.Stream.Scan.Fold
