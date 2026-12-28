import Libraries.Api.Clauses

/-! One level of evaluation, without recursively unfolding calls. -/
namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

variable {G : Scope} {R : Slots} {p : Program R} {r : Inputs G}
  {a b : Body R G} {x y : Expr G}

theorem Run.test : Run p r (.equal x y) <-> x.get r = y.get r :=
  Iff.intro (fun h => by cases h; assumption) Run.equal

theorem Run.pair : Run p r (.both a b) <-> Run p r a /\ Run p r b := by
  constructor
  . intro h; cases h; constructor <;> assumption
  . exact fun h => .both h.1 h.2

theorem Run.choice : Run p r (.either a b) <-> Run p r a \/ Run p r b := by
  constructor
  . intro h
    cases h with
    | left ha => exact Or.inl ha
    | right hb => exact Or.inr hb
  . exact fun h => h.elim Run.left Run.right

theorem Run.existsValue {c : Body R (U :: G)} :
    Run p r (.someValue c) <-> exists d, Run p (bind r d) c := by
  constructor
  . intro h; cases h with
    | witness d h => exact .intro d h
  . exact fun h => h.elim Run.witness

theorem Run.invoke {i : Slot R [U]} :
    Run p r (.call i x) <-> Holds p i (x.get r) :=
  Iff.intro (fun h => by cases h; assumption) Run.call

theorem Run.unit : Run p r .yes <-> True := Iff.intro (fun _ => trivial) (fun _ => .yes)

theorem Expr.getLit (r : Inputs G) (d : Data) : (lit d).get r = d := by
  induction d with
  | leaf => rfl
  | fork l h il ih => simp only [lit, get, il, ih]

end Gnosis.Libraries.Api
