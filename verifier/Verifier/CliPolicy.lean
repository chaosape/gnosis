import Verifier.LinkProof
import Verifier.EntryCase
import Verifier.CliArguments

/-! A CLI contract describes successful invocations over byte strings.
The application supplies its command tree, documentation and parser.
The binding associates functions with contracts and has no CLI grammar. -/
namespace Gnosis.Verifier.Cli
open Gnosis.Language.Tokens
open Gnosis.Language.Cli (Command Switch OptionDecl literal)

/-- Only the spellings and kinds of options, operand bounds and names
used for dispatch can affect the reference parser. -/
inductive Grammar where
  | leaf (opts : Options) (lower : Nat) (upper : Option Nat)
  | branch (name : String) (child rest : Grammar)
  | empty
  deriving Inhabited, DecidableEq

namespace Grammar

mutual
def project (c : Command) : Grammar :=
  if c.children.isEmpty then
    .leaf (c.switches.map Switch.option) c.minimum
      (if c.unlimited then none else some c.operands.length)
  else branches c.children
termination_by sizeOf c
decreasing_by cases c; simp; omega

def branches : List Command -> Grammar
  | [] => .empty
  | d :: ds => .branch d.name (project d) (branches ds)
termination_by cs => sizeOf cs
decreasing_by all_goals simp; omega
end

def find (word : Arg) : Grammar -> Option (Prod String Grammar)
  | .branch key d rest =>
    if key.toUTF8.data.toList == word then some (key,d) else find word rest
  | _ => none

theorem lookup (word : Arg) (cs : List Command) :
    find word (branches cs) =
      (cs.find? (named word)).map (fun d => (d.name, project d)) := by
  induction cs with
  | nil => simp [branches, find]
  | cons d ds ih =>
    simp only [branches, find, List.find?_cons, named]
    cases h : d.name.toUTF8.data.toList == word <;> first | rfl | exact ih

def run (choose : Controller) (g : Grammar) (args : List Arg) : Option Selection :=
  match g with
  | .leaf opts lo hi =>
    ((walk choose opts args []).filter (fun r =>
      !(r.hits.any (fun h => Command.isDisplay h.1)) &&
      (decide (lo <= r.operands.length) && hi.all (fun n => decide (r.operands.length <= n))))).map
        (fun r => ([], r))
  | _ => match args with
    | [] => none
    | word :: rest => do
      let (name,d) <- find word g
      let (path,r) <- run choose d rest
      return (name :: path,r)

/-- Erasing presentation preserves both acceptance and rejection,
including the complete ordered option hits and operand bytes. -/
theorem agreement (choose : Controller) (c : Command) (args : List Arg) :
    run choose (project c) args = invoke choose c args := by
  induction args generalizing c with
  | nil =>
    rw [project, invoke]
    cases h : c.children with
    | nil => cases hu : c.unlimited <;> simp [run, Command.accepts, hu]
    | cons => simp [branches, run]
  | cons word args ih =>
    rw [project, invoke]
    cases h : c.children with
    | nil => cases hu : c.unlimited <;> simp [run, Command.accepts, hu]
    | cons d ds =>
      have pick := lookup word (d :: ds)
      rw [branches] at pick
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, branches, run, pick]
      cases sel : (d :: ds).find? (named word) with
      | none => rfl
      | some next => simp [ih]

private def count : Parser Nat := do
  let some n := (<- nextToken).toNat? | throw "expected operand count"
  return n

private def flag (opts : Options) (required : Bool) : Parser OptionDecl := do
  let ['-',c] := (<- literal).toList | throw "expected a short spelling such as '-c'"
  expect "="
  let '-' :: '-' :: cs := (<- literal).toList | throw "expected a long spelling such as '--bytes'"
  let key := String.ofList cs
  if !c.isAlphanum || !cs.head?.any Char.isAlphanum ||
      !cs.all (fun x => x.isAlphanum || x == '-') then throw "invalid option spelling"
  if c == 'h' || Command.isDisplay key then throw "reserved display option"
  if opts.any (fun d => d.short == some c || d.long == key) then throw "duplicate option spelling"
  return .mk (some c) key required (opts.length+1)

-- The standard terminal options cannot be reassigned by an implementation.
private def leafBody : Parser Grammar := do
  let mut opts : Options := []
  while ["flag","value"].contains (<- peek) do
    let required := (<- nextToken) == "value"
    opts := (<- flag opts required) :: opts
  expect "operands"
  let lo <- count
  let hi <- if <- accept "or" then do
      expect "more"
      pure none
    else if <- accept "to" then do
      let n <- count
      if n < lo then throw "empty operand range"
      pure (some n)
    else pure (some lo)
  let n := opts.length
  return .leaf (opts.reverse ++ [.mk (some 'h') "help" false (n+1),
    .mk none "usage" false (n+2)]) lo hi

private partial def body : Parser Grammar := do
  if (<- peek) != "case" then return <- leafBody
  let mut children := []
  while <- accept "case" do
    let key <- literal
    if key.isEmpty || children.any (fun p : Prod String Grammar => p.1 == key) then
      throw "empty or duplicate subcommand"
    let child <- body
    expect "end"
    children := (key,child) :: children
  return children.foldl (fun g pair => .branch pair.1 pair.2 g) .empty

def contract : Parser (Prod (Option Grammar) (Prod (List Stream.EntryCase) Gnosis.Prover.Reasoning.Context)) := do
  if !(<- accept "cli") then return (none, [], [])
  let g <- body
  let post <- LinkProof.claims
  let mut rows := []
  while <- accept "witness" do rows := (<- Stream.EntryCase.parse) :: rows
  expect "end"
  return (some g, rows.reverse, post)

private def preamble : Parser (Prod (Option Grammar) Stream.EntryCase.Theory) := do
  let (cmd,_) <- contract
  if cmd.isNone then
    if (<- peek) == "executions" then throw "CLI behavior differs from execution declaration"
    return (none,.mk [] [])
  return (cmd, <- Stream.EntryCase.statements)

def parse : Parser (Option Grammar) := do return (<- preamble).1

def executions (spec : String) : Except String Stream.EntryCase.Theory := do
  let (_, ts) <- splitHeader spec
  return (<- preamble.run ts).1.2

def executionNames (spec : String) :=
  (((executions spec).toOption.map (fun t => t.atoms)).getD []).map Prod.fst

def submission (proof : String) (names : List String) :
    Except String Gnosis.Prover.Reasoning.Ground.Outline := do
  let (_, ts) <- splitHeader proof
  return (<- (do
    discard LinkProof.block
    Stream.EntryCase.proofSection names).run ts).1

def witnesses (spec : String) : Except String (List Stream.EntryCase) := do
  let (_, ts) <- splitHeader spec
  return (<- contract.run ts).1.2.1

def claims (spec : String) : Except String Gnosis.Prover.Reasoning.Context := do
  let (_, ts) <- splitHeader spec
  return (<- contract.run ts).1.2.2

def policyOf (spec : String) : Except String (Option Grammar) := do
  let (_, ts) <- splitHeader spec
  return (<- parse.run ts).1

def Reviewed (spec : String) (cmd : Option Command) :=
  policyOf spec = .ok (cmd.map project)

def check (spec : String) (cmd : Option Command) : Except String (PLift (Reviewed spec cmd)) := do
  match h : policyOf spec with
  | .error msg => throw s!"spec: {msg}"
  | .ok g =>
    if eq : g = cmd.map project then return .up (by unfold Reviewed; rw [h, eq])
    throw "CLI behavior differs from the specification"

def Admits (spec : String) (args : List Arg) (out : Selection) :=
  exists g, policyOf spec = .ok (some g) /\ run policy g args = some out

theorem reviewed_iff {spec : String} {cmd : Command} (ok : Reviewed spec (some cmd))
    {i s b p : String} (v : Verified i s b p) (args : List Arg) (out : Selection) :
    Admits spec args out <-> Invocation cmd args out := by
  unfold Admits
  rw [ok]
  simp only [Option.map_some, Except.ok.injEq, Option.some.injEq, exists_eq_left']
  rw [agreement, <- v.policy_eq, v.invoke_iff]

end Grammar
end Gnosis.Verifier.Cli
