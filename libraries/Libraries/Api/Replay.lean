import Libraries.Api.Adequacy

/-! Untrusted finite witnesses for relational clauses. Read the clause,
variable scope, called slot and call argument from the expected query.
Recursive calls consume a smaller piece of evidence. -/
namespace Gnosis.Libraries.Api
open Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

inductive Evidence where
  | yes
  | equal
  | both (a b : Evidence)
  | left (a : Evidence)
  | right (b : Evidence)
  | witness (d : Data) (body : Evidence)
  | call (body : Evidence)

namespace Evidence
variable {R : Slots} {G : Scope} (p : Program R)

def check : Evidence -> {G : Scope} -> Inputs G -> Body R G -> Bool
  | .yes, _, _, .yes => true
  | .equal, _, r, .equal x y => decide (x.get r = y.get r)
  | .both u v, _, r, .both a b => check u r a && check v r b
  | .left u, _, r, .either a _ => check u r a
  | .right v, _, r, .either _ b => check v r b
  | .witness d u, _, r, .someValue a => check u (bind r d) a
  | .call u, _, r, .call i x => check u (single (x.get r)) (p.body i)
  | _, _, _, _ => false

theorem sound {r : Inputs G} {b : Body R G} {e : Evidence}
    (ok : check p e r b = true) : Run p r b := by
  induction e generalizing G with
  | yes => cases b <;> first | exact .yes | contradiction
  | equal =>
    cases b <;> try contradiction
    exact .equal (of_decide_eq_true ok)
  | both u v left right =>
    cases b <;> try contradiction
    rw [check, Bool.and_eq_true] at ok
    exact .both (left ok.1) (right ok.2)
  | left e ih =>
    cases b <;> try contradiction
    exact .left (ih ok)
  | right e ih =>
    cases b <;> try contradiction
    exact .right (ih ok)
  | witness d e ih =>
    cases b <;> try contradiction
    exact .witness d (ih ok)
  | call e ih =>
    cases b <;> try contradiction
    exact .call (ih ok)

theorem complete {r : Inputs G} {b : Body R G} (run : Run p r b) :
    exists e, check p e r b = true := by
  induction run with
  | yes => exact .intro .yes rfl
  | equal h => exact .intro .equal (decide_eq_true h)
  | both _ _ l r =>
    let .intro a x := l
    let .intro b y := r
    exact .intro (.both a b) (Bool.and_eq_true_iff.mpr (.intro x y))
  | left _ ih =>
    let .intro a x := ih
    exact .intro (.left a) x
  | right _ ih =>
    let .intro a x := ih
    exact .intro (.right a) x
  | witness d _ ih =>
    let .intro a x := ih
    exact .intro (.witness d a) x
  | call _ ih =>
    let .intro a x := ih
    exact .intro (.call a) x

def replay (i : Slot R [U]) (d : Data) (e : Evidence) :=
  check p e (single d) (p.body i)

theorem replay_iff (i : Slot R [U]) (d : Data) :
    (exists e, replay p i d e = true) <-> Provable p i d := by
  rw [adequate]
  exact .intro (fun h => Exists.elim h (fun _ ok => sound p ok)) (complete p)

end Evidence
end Gnosis.Libraries.Api
