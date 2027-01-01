import Verifier.ReasoningProof
import Prover.Contracts
import Language.Cli

/-! Contracts linking CLI clients. Claims are read from .spec, terms
from .proof. The two workflows fix the required exports. Rule names
are local to a claim and expose only its discharged premises. -/
namespace Gnosis.Verifier.LinkProof
open Gnosis.Language.Tokens ReasoningProof
open Gnosis.Prover.Reasoning

def symbols := ["admitted", "accepted", "parsed", "selected", "handoff",
  "selectorRun", "viewChange", "session", "transfers", "mainRun", "ordered"]

def admitted := Form.atom 0
def accepted := Form.atom 1
def parsed := Form.atom 2
def selected := Form.atom 3
def handoff := Form.atom 4
def selectorRun := Form.atom 5
def viewChange := Form.atom 6
def session := Form.atom 7
def transfers := Form.atom 8
def mainRun := Form.atom 9
def ordered := Form.atom 10

def parsingRules : Context :=
  [("Cli.review", .arrow admitted accepted),
   ("Cli.parse", .arrow accepted parsed)]

def parsing : Export := .mk "parsing" (.arrow admitted parsed) parsingRules

def selection : Export :=
  .mk "selection" (.arrow admitted (.both selected handoff))
    (parsingRules ++ [("Cli.project", .arrow parsed selected),
      ("Cli.view", .arrow accepted handoff)])

def runs : Export :=
  .mk "run" (.arrow (.both selectorRun viewChange)
    (.arrow session (.both transfers (.both mainRun ordered))))
    [("Stream.copy", .arrow session transfers),
     ("Cli.resume", .arrow (.both selectorRun (.both viewChange transfers)) mainRun),
     ("Stream.order", .arrow (.both viewChange session) ordered)]

def claims : Parser Context := do
  let defs <- definitions symbols
  let mut items := []
  while <- accept "ensures" do
    let key <- identifier
    expect ":"
    items := (key, <- formula symbols defs) :: items
  return items.reverse

def block : Parser Submission := do
  if !(<- accept "cli") then return .mk [] []
  let lib <- helpers
  let mut items := []
  repeat
    expect "show"
    let key <- identifier
    expect "by"
    items := (key, <- term symbols) :: items
    if <- accept "end" then break
  return .mk lib items.reverse

def submitted (proof : String) : Except String Submission := do
  let (_, ts) <- splitHeader proof
  return (<- block.run ts).1

abbrev Checked (expected : Except String Context) (proof : String) (es : List Export) :=
  Gnosis.Prover.Reasoning.Checked expected (submitted proof) es

def check (expected : Except String Context) (proof : String) (es : List Export)
    (lib : Library := []) : Except String (Checked expected proof es) :=
  Gnosis.Prover.Reasoning.check "CLI" expected (submitted proof) es lib

def required (es : List Export) : Option Gnosis.Language.Cli.Command -> List Export
  | some cmd => if cmd.children.isEmpty then es else []
  | none => []

-- Interpret each exported R theorem at arbitrary propositions. These
-- lemmas take the submitted derivation as an input. No implication in
-- the interface has a default proof.
variable {expected : Except String Context} {proof : String}

def before (a b c d e : Prop) : Nat -> Prop
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => False

def after (s h t c m o : Prop) : Nat -> Prop
  | 5 => s
  | 6 => h
  | 7 => t
  | 8 => c
  | 9 => m
  | 10 => o
  | _ => False

theorem Checked.parsingRule (h : Checked expected proof [parsing]) (a b c : Prop) :
    (a -> b) -> (b -> c) -> a -> c :=
  h.use parsing (.head _) (before a b c False False)

theorem Checked.selectionRule (h : Checked expected proof [selection,runs]) (a b c d e : Prop) :
    (a -> b) -> (b -> c) -> (c -> d) -> (b -> e) -> a -> d /\ e :=
  h.use selection (.head _) (before a b c d e)

theorem Checked.runRule (h : Checked expected proof [selection,runs]) (s v t c m o : Prop) :
    (t -> c) -> (s /\ v /\ c -> m) -> (v /\ t -> o) -> s /\ v -> t -> c /\ m /\ o :=
  h.use runs (.tail _ (.head _)) (after s v t c m o)

end Gnosis.Verifier.LinkProof
