import Verifier.CliTreeProof
import Verifier.StreamInterface
import Compiler.Render

/-! Direct CLI entries may combine universal exit claims and selected
execution families without committing to a particular application loop. -/
namespace Gnosis.Verifier.Stream.Commands
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning
open Gnosis.Verifier.Cli (Grammar)

structure Contract where
  ns : String
  examples : EntryCase.Theory
  exits : Exits.Contract

def recognizes (text : String) :=
  match splitHeader text with
  | .ok (h,_) => h.imports == [Cli.moduleName]
  | .error _ => false

private def namespaceName : Parser String := do
  let h <- header
  if h.ns.isEmpty || h.imports != [Cli.moduleName] then throw "expected namespace and import Gnosis.Cli"
  return h.ns

def parseSpec := parseAll (do
  let ns <- namespaceName
  let (some _,[],[]) <- Grammar.contract | throw "expected just the command grammar"
  let examples <- EntryCase.statements
  let some plan <- Exits.parse | throw "expected CLI exit obligations"
  if !(examples.claims.map Prod.fst ++ plan.claims.map Prod.fst).Nodup then
    throw "repeated command claim"
  return Contract.mk ns examples plan)

def parseBind (c : Contract) (text : String) : Except String Unit := do
  let bs <- parseBindings text
  let names := (c.examples.claims ++ c.exits.claims).map (fun e => qualify c.ns e.1)
  if !decide ((bs.map Binding.contract).Perm names) ||
      !bs.all (fun b => b.moduleName == c.ns && b.entry == "gnosis_main") then
    throw "bind each command claim to gnosis_main once"

def parseProof (c : Contract) := parseAll (do
  if (<- namespaceName) != c.ns then throw "command proof namespace differs"
  let examples <- EntryCase.proofSection (c.examples.atoms.map Prod.fst)
  let exits <- EntryCase.proofSection (c.exits.atoms.map Prod.fst) "exits"
  return (examples,exits))

variable {li ls lb lp : String} {v : Gnosis.Verifier.Cli.Verified li ls lb lp}
  {impl spec mapping proof : String}

structure Verified (lib : Gnosis.Verifier.Cli.Verified li ls lb lp)
    (impl spec mapping proof : String) where
  source : Program
  command : Cli.Command
  contract : Contract
  examples : Ground.Outline
  outline : Ground.Outline
  parsed : Cli.detailed (some lib.lib) impl = .ok (source,some command)
  reviewed : Grammar.Reviewed spec (some command)
  audited : parseSpec spec = .ok contract
  bound : parseBind contract mapping = .ok ()
  submitted : parseProof contract proof = .ok (examples,outline)
  named : source.moduleName = contract.ns /\ source.entry = "gnosis_main"
  typed : checkProgram source = .ok ()
  covered : Statement.covers source
  required : contract.exits.positiveClaim = true
  cases : Ground.Certified contract.examples (EntryCase.Family.Holds source) examples
  registry : Ground.Supported (contract.examples.meaning fun f =>
    EntryCase.Family.Holds source f /\ EntryCase.recovered f) cases.ctx
  exits : Ground.Certified contract.exits (Exits.Outcomes source source spec command id) outline

def verify (v : Gnosis.Verifier.Cli.Verified li ls lb lp)
    (impl spec mapping proof : String) (lib : Library := [])
    (depth : Nat := Limits.depth) :
    Except String (Verified v impl spec mapping proof) := do
  let .mk c audit <- Copy.Interface.parse "spec" (parseSpec spec)
  let .mk () bound <- Copy.Interface.parse "bind" (parseBind c mapping)
  let .mk (examples,outline) submitted <- Copy.Interface.parse "proof" (parseProof c proof)
  let .mk (p,some cmd) parsed <- Copy.Interface.parse "impl" (Cli.detailed (some v.lib) impl)
    | throw "expected a command declaration"
  let .up reviewed <- Grammar.check spec (some cmd)
  let .mk () typed <- Copy.Interface.parse "types" (checkProgram p)
  let .up covered <- Statement.checkCoverage p
  if named : p.moduleName = c.ns /\ p.entry = "gnosis_main" then
    let .mk cases registry <- Ground.checkPair c.examples (EntryCase.validate typed depth) examples lib
    let exits <- Ground.check c.exits (Exits.direct v typed covered reviewed) outline lib
    if required : c.exits.positiveClaim then
      return .mk p cmd c examples outline parsed reviewed audit bound submitted named typed covered required cases registry exits
    throw "expected a positive command exit claim"
  throw "expected the bound entry in the declared namespace"

variable (w : Verified v impl spec mapping proof)

def Verified.emit := Compiler.Machine.checked w.source

/-- Every admitted selection reaches a real parser exit in the linked
entry. This needs no concrete execution example or terminating tail. -/
theorem Verified.arrival {argv : Gnosis.Libraries.Arguments.View} {out : Gnosis.Verifier.Cli.Selection}
    (size : Gnosis.Verifier.Cli.OptionCode.Sized argv) (ok : Grammar.Admits spec argv.words out) :
    Gnosis.Verifier.Cli.OptionCode.Tree.EntryAt w.source argv w.command out := by
  let .intro _ (.intro _ checked) := w.exits.witness w.required
  exact checked.admitted v w.reviewed size ok

theorem Verified.emitted {ir : String} (out : w.emit = .ok ir) :
    Compiler.compileProgram w.source = .ok ir /\
    Compiler.Machine.render (Compiler.Machine.lower w.source) = .ok ir /\
    Ground.Supported (w.contract.examples.meaning (EntryCase.Family.Holds w.source))
      w.contract.examples.claims /\
    Ground.Supported (w.contract.exits.meaning (Exits.Outcomes w.source w.source spec w.command id))
      w.contract.exits.claims :=
  let ok := Compiler.Machine.checked_ok out
  .intro ok.1 (.intro ok.2 (.intro w.cases.sound w.exits.sound))

end Gnosis.Verifier.Stream.Commands
