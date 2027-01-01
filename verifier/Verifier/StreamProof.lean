import Verifier.CliExitProof
import Verifier.LinkProof
import Language.Tokens
import Verifier.WriteCertificate
import Verifier.StreamSequent
import Verifier.StreamInduction

/-! Parse proof trees without inspecting the audited definitions. The
linker resolves lemma names and targets after parsing all four files. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language.Tokens
open Gnosis.Verifier.Reason

inductive Argument where
  | linear (left right : Tree)
  | descriptors
  | drainAccounting
  | execution (peel : Bool)
  | copyWith (contract : String)
  | writeLoop (certificate : WriteCertificate.Proof) (peel : Bool)
  | induction (cases : Induction)
  | deduction (evidence : Evidence)

structure Discharge where
  name : String
  argument : Argument

structure Lemma where
  target : String
  proof : Discharge

structure Proof where
  name : String
  lemmas : List Lemma
  claims : List Discharge

namespace ProofParser

private def key : Parser String := do
  let x <- identifier
  if ["pair","first","second","mp","reverse","rewriteIn","intro","absurd",
      "refl","left","right","symm","rewrite","assoc","appendNil","nilAppend",
      "induction","apply","bufferedCopy"].contains x then throw s!"reserved proof name '{x}'"
  return x

mutual
private partial def reference : Parser Reference := do
  if <- accept "(" then
    let x <- reference
    expect ")"
    return x
  if <- accept "first" then return .first (<- reference)
  if <- accept "second" then return .second (<- reference)
  if <- accept "reverse" then return .reverse (<- reference)
  if <- accept "mp" then return .mp (<- reference) (<- evidence)
  if <- accept "rewriteIn" then return .reduce (<- reference) (<- steps)
  return .name (<- key)

private partial def evidence : Parser Evidence := do
  if <- accept "(" then
    let x <- evidence
    expect ")"
    return x
  if <- accept "intro" then return .intro (<- key) (<- evidence)
  if <- accept "pair" then return .pair (<- evidence) (<- evidence)
  if <- accept "absurd" then return .absurd (<- reference)
  if <- accept "left" then return .left (<- evidence)
  if <- accept "right" then return .right (<- evidence)
  if <- accept "symm" then return .symm (<- evidence)
  if <- accept "refl" then return .refl
  if <- accept "rewrite" then return .rewrite (<- steps)
  return .exact (<- reference)

private partial def steps : Parser Steps := do
  expect "["
  let result <- stepList
  expect "]"
  return result

private partial def stepList : Parser Steps := do
  let op <- if <- accept "assoc" then pure Steps.assoc
    else if <- accept "appendNil" then pure Steps.appendNil
    else if <- accept "nilAppend" then pure Steps.nilAppend
    else pure (Steps.use (<- reference))
  if <- accept "," then return op (<- stepList)
  return op .done
end

private def branch (name : String) : Parser Evidence := do
  expect "case"
  expect name
  expect "="
  expect ">"
  evidence

private def inductionProof : Parser Induction := do
  expect "io"
  let empty <- branch "empty"
  let blocked <- branch "blocked"
  let emit <- branch "emit"
  let fault <- branch "fault"
  let join <- branch "join"
  expect "end"
  return {empty, blocked, emit, fault, join}

private def side : Parser Side := do
  match <- nextToken with
  | "G" => return .before
  | "H" => return .after
  | "[" => expect "]"; return .empty
  | t => throw s!"invalid context '{t}'"

private partial def tree : Parser Tree := do
  match <- nextToken with
  | "action" => return .action
  | "collect" => return .collect (<- side)
  | "tensorR" =>
    let allocation <- side
    expect "("
    let first <- tree
    expect ")"
    expect "("
    let second <- tree
    expect ")"
    return .tensorR allocation first second
  | t => throw s!"unknown SL proof rule '{t}'"

namespace Loop
open Arithmetic WriteCertificate

private def index : Parser Index := do
  match <- nextToken with
  | "sent" => return .sent
  | "pending" => return .pending
  | "offset" => return .offset
  | t => throw s!"unknown loop index '{t}'"

private def input : Parser Local := do
  match <- nextToken with
  | "n" => return .n
  | "pending" => return .pending
  | "offset" => return .offset
  | t => throw s!"unknown write input '{t}'"

private def response : Parser Response := do
  if <- accept "k" then return none
  return some (<- input)

mutual
private partial def atom {V : Type} (var : Parser V) : Parser (Term V) := do
  if <- accept "(" then
    let e <- sum var
    expect ")"
    return e
  if let some n := (<- peek).toNat? then
    if n >= 2^63 then throw "write certificate literal exceeds i64"
    discard nextToken
    return .num (Int64.ofNat n)
  return .var (<- var)

private partial def sum {V : Type} (var : Parser V) : Parser (Term V) := do
  let mut e <- atom var
  while (<- peek) == "+" || (<- peek) == "-" do
    let op <- nextToken
    let rhs <- atom var
    e := if op == "+" then .add e rhs else .sub e rhs
  return e
end

private def branchAt (key : String) : Parser Unit := do
  expect "case"
  expect key
  expect "="
  expect ">"

def certificate : Parser WriteCertificate.Proof := do
  expect "invariant"
  expect "n"
  expect "="
  let total <- sum index
  expect "submit"
  expect "offset"
  expect "="
  let start <- sum input
  expect "length"
  expect "="
  let length <- sum input
  branchAt "positive"
  let advance <- if <- accept "offset" then do
    expect ":="
    pure (some (<- sum response))
    else pure none
  expect "pending"
  expect ":="
  let next <- sum response
  branchAt "blocked"
  expect "pending"
  expect ":="
  let stop <- sum response
  expect "end"
  return {total, start, length, advance, next, stop}

end Loop

private def discharge (h : Header) (name : String) : Parser Discharge := do
  expect "by"
  if <- accept "apply" then
    let ref <- qualified
    let legacy := h.ns.isEmpty && h.imports.isEmpty
    let rule := if legacy && (namespaceOf ref).isEmpty then qualify streamModule ref else ref
    if !legacy && !h.imports.contains streamModule then throw s!"missing import '{streamModule}'"
    if rule == "Gnosis.Stream.drainAccounting" then return .mk name .drainAccounting
    if rule == "Gnosis.Stream.descriptors" then return .mk name .descriptors
    if rule == "Gnosis.Stream.bufferedCopy" then return .mk name (.execution (<- accept "peel"))
    if rule == "Gnosis.Stream.copyWith" then
      let (ns, key) <- h.reference
      if ns == h.ns || ns.isEmpty then throw "copyWith requires an imported contract"
      return .mk name (.copyWith (qualify ns key))
    if rule == "Gnosis.Stream.writeLoop" then
      let peel <- accept "peel"
      return .mk name (.writeLoop (<- Loop.certificate) peel)
    if rule != "Gnosis.Stream.memorySteps" then throw s!"unknown stream theorem '{ref}'"
    expect "split"
    let first <- tree
    let last <- tree
    expect "end"
    return .mk name (.linear first last)
  if h.ns.isEmpty && h.imports.isEmpty then
    if <- accept "bufferedCopy" then return .mk name (.execution false)
  if <- accept "induction" then return .mk name (.induction (<- inductionProof))
  return .mk name (.deduction (<- evidence))

private def proof (h : Header) : Parser Proof := do
  let name <- h.contractName
  let mut lemmas := []
  while <- accept "lemma" do
    let label <- key
    expect ":"
    let target <- qualified
    expect "io"
    lemmas := Lemma.mk target (<- discharge h label) :: lemmas
  let mut claims := []
  while <- accept "show" do
    claims := (<- discharge h (<- key)) :: claims
  expect "end"
  return {name, lemmas := lemmas.reverse, claims := claims.reverse}

end ProofParser

def parseProofs (text : String) (linked : Bool := false) (symbols : List String := [])
    (exits : Option Exits.Contract := none) := parseAll (do
  let h <- header
  if linked then discard LinkProof.block
  discard (EntryCase.proofSection symbols)
  discard (Exits.parseProof exits)
  let ps <- declarations "proof" (ProofParser.proof h)
  let used := ps.flatMap fun p => p.claims.filterMap fun d =>
    match d.argument with
    | .copyWith name => some (namespaceOf name)
    | _ => none
  h.checkUses (streamModule :: used ++ ps.map (fun p => namespaceOf p.name))
  return ps) text

def parseProof (text : String) : Except String Proof := do
  let [p] <- parseProofs text | throw "expected one proof"
  return p

end Gnosis.Verifier.Stream.Copy
