import Prover.Reasoning

/-! Goal-directed application under arbitrary term binders. Matching
binds whole formulas, so a captured term cannot escape its scope.
The result is always checked against the original goal. -/
namespace Gnosis.Prover.Reasoning
open Logic.Reasoning.Higher
open Logic.Reasoning.BinderTrial (Ty)
variable {V : List Ty}

private abbrev Slots (V : List Ty) := List (Prod Nat (Formula V))

private def matchForm (xs : Slots V) : Form -> Formula V -> Option (Slots V)
  | .atom i, a => match xs.lookup i with
    | none => some ((i,a) :: xs)
    | some b => if a = b then some xs else none
  | .bottom, .bot => some xs
  | .both a b, .conj p q | .either a b, .disj p q | .arrow a b, .imp p q =>
    do matchForm (<- matchForm xs a p) b q
  | _, _ => none

def Lemma.applyAt (goal : Formula V) (l : Lemma) : Option (Tree V) := do
  let xs <- matchForm [] l.body goal
  return l.build (fun n => (xs.lookup n).getD .bot)

-- Try the submitted lemmas in order, introducing only universal
-- binders and conjunctions when no lemma solves the entire goal.
def each {V : List Ty} (lemmas : List Lemma) (goal : Formula V) : Option (Tree V) := do
  if let some d := lemmas.findSome? (Lemma.applyAt goal) then return d
  match goal with
  | .all s body => return .allI s body (<- each lemmas body)
  | .conj a b => return .pair a b (<- each lemmas a) (<- each lemmas b)
  | _ => none

def solve (lib : Library) (names : List String) (goal : Formula V) :
    Except String Wire.Raw := do
  let lemmas <- names.mapM fun name => do
    let some l := lib.lookup name | throw s!"unknown lemma '{name}'"
    pure l
  let some d := each lemmas goal | throw "no supplied lemma matches an obligation"
  let raw := Wire.tree d
  if Wire.replay (.mk .free V [] goal) raw then return raw
  throw "R rejected the proposed proof"

theorem solve_sound {lib : Library} {names : List String} {goal : Formula V} {raw : Wire.Raw}
    (ok : solve lib names goal = .ok raw) : Derives .free [] goal := by
  unfold solve at ok
  simp only [bind, Except.bind] at ok
  split at ok
  . contradiction
  . split at ok
    . split at ok
      . rename_i valid
        exact Wire.replay_sound valid
      . cases ok
    . cases ok

end Gnosis.Prover.Reasoning
