import Prover.Ground
import Prover.Portable
import Logic.Certificate.BoundedInput

/-! Carry the selected premises and all the R trees for one ground
theory. Replaying the section against a new interpretation requires
fresh evidence for its premises. -/
namespace Gnosis.Prover.Reasoning.Ground
open Logic.Reasoning.Higher.Wire (Raw render emit checkTokens)

inductive Trees (ctx : Context) : Context -> Type where
  | nil : Trees ctx []
  | cons {name goal rest} (raw : Raw) (valid : Replayed ctx goal raw)
      (tail : Trees ctx rest) : Trees ctx ((name,goal) :: rest)

variable {ctx goals : Context}

theorem Trees.transfer (trees : Trees ctx goals) {facts : Nat -> Prop}
    (established : Supported facts ctx) : Supported facts goals := by
  induction trees with
  | nil => exact fun _ hit => nomatch hit
  | cons raw valid tail ih =>
    intro e hit
    cases hit with
    | head => exact discharge established (valid.sound facts)
    | tail _ mem => exact ih _ mem

structure Item (ctx : Context) where
  name : String
  goal : Form
  raw : Raw
  valid : Replayed ctx goal raw

def Item.expected (e : Item ctx) := emit (claim ctx e.goal).encode []
def Item.evidence (e : Item ctx) := portable e.raw

theorem Item.standalone (e : Item ctx) :
    checkTokens e.expected e.evidence = true := e.valid.portable

def Trees.items : {gs : Context} -> Trees ctx gs -> List (Item ctx)
  | [],.nil => []
  | (x,g) :: _,.cons raw valid tail => .mk x g raw valid :: tail.items

theorem Trees.exactClaims (ts : Trees ctx goals) :
    ts.items.map (fun e => (e.name,e.goal)) = goals := by
  induction ts with
  | nil => rfl
  | cons _ _ _ ih => simp [items,ih]

def extract (lib : Library) (s : Submission) (ctx : Context) :
    (gs : Context) -> Except String (Trees ctx gs)
  | [] => .ok .nil
  | (name,goal) :: rest => do
    let d <- replay "claim" (.mk name goal ctx) lib s
    return .cons d.raw d.replay (<- extract lib s ctx rest)

def Certified.trees {A : Type} {t : Theory A} {p : A -> Prop} {o : Outline}
    (c : Certified t p o) : Except String (Trees c.ctx t.claims) :=
  extract c.lib o.proof c.ctx t.claims

def bounded (tokens : List Nat) : Except String String := do
  let text := render tokens
  if text.utf8ByteSize + 1 > Logic.Certificate.Input.maxBytes then throw "file size limit exceeded"
  Logic.Certificate.Input.checkBudget text
  return text

/-- A replacement proof section does not import the original local helpers.
The trees already contain every use of a lemma. -/
def Trees.sectionText (ts : Trees ctx goals) (sectionName : String) : Except String String := do
  if goals.isEmpty then throw "no established claims in this section"
  let rows <- ts.items.mapM fun e => do
    let tree <- bounded e.evidence
    return "  show " ++ e.name ++ " by replay \"" ++ tree ++ "\""
  let names := String.intercalate ", " (ctx.map Prod.fst)
  let text := String.intercalate "\n"
    ([sectionName,"  establish [" ++ names ++ "]"] ++ rows ++ ["end"])
  if text.utf8ByteSize + 1 > Logic.Certificate.Input.maxBytes then throw "file size limit exceeded"
  return text

inductive Output where
  | sectionText
  | expected (name : String)
  | evidence (name : String)

def Certified.output {A : Type} {t : Theory A} {p : A -> Prop} {o : Outline}
    (c : Certified t p o) (sectionName : String) (request : Output) : Except String String := do
  let ts <- c.trees
  match request with
  | .sectionText => ts.sectionText sectionName
  | .expected key | .evidence key =>
    let some e := ts.items.find? (fun x => x.name == key) | throw s!"unknown claim '{key}'"
    match request with
    | .expected _ => bounded e.expected
    | _ => bounded e.evidence

end Gnosis.Prover.Reasoning.Ground
