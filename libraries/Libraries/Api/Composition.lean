import Libraries.Api.Adequacy
import Libraries.Api.Inversion

/-! Link two independently defined API families without changing the
behavior of any exported query. Slots distinguish even identical arities. -/
namespace Gnosis.Libraries.Api

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries.Object

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots

variable {R T : Slots} {G : Scope}

abbrev Labels (R T : Slots) := {K : Scope} -> Slot R K -> Slot T K

def Body.map (f : Labels R T) : {G : Scope} -> Body R G -> Body T G
  | _, .yes => .yes
  | _, .no => .no
  | _, .equal a b => .equal a b
  | _, .both a b => .both (a.map f) (b.map f)
  | _, .either a b => .either (a.map f) (b.map f)
  | _, .someValue a => .someValue (a.map f)
  | _, .call i x => .call (f i) x

def Preserves (p : Program R) (q : Program T) (f : Labels R T) :=
  forall {K : Scope} (i : Slot R K), q.body (f i) = (p.body i).map f

variable {p : Program R} {q : Program T} {f : Labels R T} {r : Inputs G}

theorem Run.map {a : Body R G} (law : Preserves p q f) (h : Run p r a) :
    Run q r (a.map f) := by
  induction h with
  | yes => exact .yes
  | equal h => exact .equal h
  | both _ _ ia ib => exact .both ia ib
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | witness d _ ih => exact .witness d ih
  | call _ ih => exact .call (by rw [law]; exact ih)

private theorem pull {b : Body T G} (law : Preserves p q f) (h : Run q r b) :
    forall a : Body R G, b = a.map f -> Run p r a := by
  induction h with
  | yes => intro a eq; cases a <;> cases eq; exact .yes
  | equal h => intro a eq; cases a <;> cases eq; exact .equal h
  | both _ _ ia ib =>
    intro a eq; cases a <;> cases eq; exact .both (ia _ rfl) (ib _ rfl)
  | left _ ih => intro a eq; cases a <;> cases eq; exact .left (ih _ rfl)
  | right _ ih => intro a eq; cases a <;> cases eq; exact .right (ih _ rfl)
  | witness d _ ih => intro a eq; cases a <;> cases eq; exact .witness d (ih _ rfl)
  | call _ ih => intro a eq; cases a <;> cases eq; exact .call (ih _ (law _))

theorem transport (law : Preserves p q f) (i : Slot R [U]) (d : Data) :
    Provable q (f i) d <-> Provable p i d := by
  rw [adequate, adequate, Holds, Holds, law]
  exact Iff.intro (fun h => pull law h _ rfl) (Run.map law)

def Program.link (p : Program R) (q : Program T) : Program (R ++ T) where
  body := join (X := Body (R ++ T))
    (fun i => (p.body i).map (left T)) (fun j => (q.body j).map (right R))

theorem linkLeft (p : Program R) (q : Program T) (i : Slot R [U]) (d : Data) :
    Provable (p.link q) (left T i) d <-> Provable p i d :=
  transport (f := left T) (fun j => joinLeft (X := Body (R ++ T))
    (fun k => (p.body k).map (left T)) (fun k => (q.body k).map (right R)) j) i d

theorem linkRight (p : Program R) (q : Program T) (i : Slot T [U]) (d : Data) :
    Provable (p.link q) (right R i) d <-> Provable q i d :=
  transport (f := right R) (fun j => joinRight (X := Body (R ++ T))
    (fun k => (p.body k).map (left T)) (fun k => (q.body k).map (right R)) j) i d

end Gnosis.Libraries.Api
