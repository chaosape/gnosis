import Verifier.CliExitSoundness

/-! A reusable R fact for reviewed CLI clients. The application
selects the expected interface and proves its claims in Gnosis. -/
namespace Gnosis.Verifier.Stream.Exits
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning
open Gnosis.Verifier.Cli.OptionCode (Sized)

abbrev Contract := Ground.Theory Gnosis.Verifier.Cli.OptionCode.Exit.Policy

private def i32 : Parser Int32 := do return Int32.ofInt (<- EntryCase.number 32)

def parse : Parser (Option Contract) := do
  if !(<- accept "exits") then return none
  let defs <- declarations "def" (do
    let name <- ReasoningProof.ident
    expectWords "= forall argv on cli exit display to"
    let fd <- i32
    expectWords "returns"
    let ok <- i32
    expectWords "on failure"
    let err <- i32
    expectWords "diagnostic to"
    let stderr <- i32
    expectWords "returns"
    let status <- i32
    return (name, Gnosis.Verifier.Cli.OptionCode.Exit.Policy.mk fd ok err stderr status))
  let claims <- declarations "ensures" (do
    let name <- identifier
    expect ":"
    return (name, <- ReasoningProof.formula (defs.map Prod.fst)))
  expect "end"
  let theory : Contract := .mk defs claims
  if !theory.positiveClaim then throw "expected positive CLI exit conclusion"
  return some theory

def parseProof (c : Option Contract) : Parser (Option Ground.Outline) := do
  let some d := c | return none
  return some (<- EntryCase.proofSection (d.atoms.map Prod.fst) "exits")

open Gnosis.Verifier.Cli.OptionCode

def HoldsUsing (run : EntryCase -> Prop) (spec : String) (provider : Cli.Library) (cmd : Cli.Command)
    (k : Exit.Policy) :=
  forall i j l m (lib : Gnosis.Verifier.Cli.Verified i j l m), provider = lib.lib ->
    Exit.GuaranteeUsing run cmd k /\
    forall argv, Sized argv ->
      (exists r, Gnosis.Verifier.Cli.Grammar.Admits spec argv.words ([],r)) \/
      (exists cursor z, Exit.ExecutesUsing run cmd k argv cursor z)

def Holds (p : Program) := HoldsUsing (EntryCase.Realized p)

variable {p : Program} {spec : String} {provider : Cli.Library} {cmd : Cli.Command}

def oracle (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (review : Gnosis.Verifier.Cli.Grammar.Reviewed spec (some cmd))
    (leaf : cmd.children = []) (e : Linked provider p p.entry cmd) :
    Ground.Oracle (Holds p spec provider cmd) := fun k => do
  if k.diagnostic != 2 then throw "the quoted argument must go to stderr"
  let .up checked <- Exit.check p e.tail cmd k
  return .up (by
    intro i j l m lib same
    subst provider
    have h := Exit.sound lib e typed covered checked
    refine .intro h ?_
    intro argv size
    rcases h.total leaf size with ok | exit
    . let .intro r admitted := ok
      exact .inl (.intro r ((Gnosis.Verifier.Cli.Grammar.reviewed_iff review lib ..).mpr admitted))
    exact .inr exit)

inductive Checked (p : Program) (spec : String) :
    Option Cli.Library -> Option Cli.Command -> Option Contract -> Option Ground.Outline -> Type where
  | empty {lib cmd} : Checked p spec lib cmd none none
  | proved {lib cmd c o} : Ground.Certified c (Holds p spec lib cmd) o ->
    Checked p spec (some lib) (some cmd) (some c) (some o)

def check (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (lib : Library) (o : Option Ground.Outline) (plan : Option Contract)
    (service : Option Cli.Library) (command : Option Cli.Command)
    (reviewed : Gnosis.Verifier.Cli.Grammar.Reviewed spec command) :
    Except String (Checked p spec service command plan o) :=
  match plan, o with
  | none, none => .ok .empty
  | some d, some outline =>
    match service, command, reviewed with
    | some provider, some cmd, review => do
      if leaf : cmd.children = [] then
        let e <- link provider p p.entry cmd
        let cert <- Ground.check d (oracle typed covered review leaf e) outline lib
        return .proved cert
      throw "exit proof requires a leaf command"
    | _, _, _ => .error "expected a linked parser"
  | _,_ => .error "missing CLI exit evidence"

end Gnosis.Verifier.Stream.Exits
