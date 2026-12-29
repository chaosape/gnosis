import Libraries.Api.Adequacy
import Libraries.Api.ServiceLaws

/-! Structured control as positive SL clauses. A script describes possible
paths. A witness records choices and the exact finite number of loop
iterations, including zero. Labels are abstract instructions. -/
namespace Gnosis.Libraries.Control
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3 v4 event)

inductive Script (A : Type) where
  | atom (op : A)
  | seq (first second : Script A)
  | alt (yes no : Script A)
  | loop (body : Script A)

inductive Path (A : Type) where
  | atom (op : A)
  | pair (first second : Path A)
  | left (branch : Path A)
  | right (branch : Path A)
  | stop

variable {A : Type}

def Script.code (label : A -> Data) : Script A -> Data
  | .atom op => taggedCode 0 (label op)
  | .seq a b => taggedCode 1 (.fork (a.code label) (b.code label))
  | .alt a b => taggedCode 2 (.fork (a.code label) (b.code label))
  | .loop a => taggedCode 3 (a.code label)

def Path.code (label : A -> Data) : Path A -> Data
  | .atom op => taggedCode 0 (label op)
  | .pair a b => taggedCode 1 (.fork (a.code label) (b.code label))
  | .left a => taggedCode 2 (a.code label)
  | .right a => taggedCode 3 (a.code label)
  | .stop => taggedCode 4 .leaf

def Fits (s : Script A) (p : Path A) : Prop :=
  match p, s with
  | .atom i, .atom j => i = j
  | .pair a b, .seq x y => Fits x a /\ Fits y b
  | .left a, .alt x _ => Fits x a
  | .right b, .alt _ y => Fits y b
  | .stop, .loop _ => True
  | .pair a b, .loop x => Fits x a /\ Fits (.loop x) b
  | _, _ => False
termination_by structural p

abbrev slots : Slots := [[U]]
def pathSlot : Slot slots [U] := .here

def equation : Body slots [U] :=
  let atom : Body slots [U] :=
    .someValue (.equal v1 (.fork (event 0 v0) (event 0 v0)))
  let seq : Body slots [U] := .someValue (.someValue (.someValue (.someValue
    (.both (.equal v4 (.fork (event 1 (.fork v3 v2)) (event 1 (.fork v1 v0))))
      (.both (.call pathSlot (.fork v3 v1)) (.call pathSlot (.fork v2 v0)))))))
  let branch (tag : Nat) (which : Expr [U,U,U,U]) : Body slots [U] :=
    .someValue (.someValue (.someValue
      (.both (.equal v3 (.fork (event 2 (.fork v2 v1)) (event tag v0)))
        (.call pathSlot (.fork which v0)))))
  let stop : Body slots [U] :=
    .someValue (.equal v1 (.fork (event 3 v0) (event 4 .leaf)))
  let step : Body slots [U] := .someValue (.someValue (.someValue
    (.both (.equal v3 (.fork (event 3 v2) (event 1 (.fork v1 v0))))
      (.both (.call pathSlot (.fork v2 v1)) (.call pathSlot (.fork (event 3 v2) v0))))))
  .either atom (.either seq (.either (branch 2 v2) (.either (branch 3 v1) (.either stop step))))

def theory : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => equation
    | _, .there j => nomatch j

private def Matches (s p : Data) := Holds theory pathSlot (.fork s p)

private theorem unfoldRule (s p : Data) :
    Matches s p <->
    (exists x, s = taggedCode 0 x /\ p = taggedCode 0 x) \/
    (exists x y a b, s = taggedCode 1 (.fork x y) /\ p = taggedCode 1 (.fork a b) /\
      Matches x a /\ Matches y b) \/
    (exists x y a, s = taggedCode 2 (.fork x y) /\ p = taggedCode 2 a /\ Matches x a) \/
    (exists x y b, s = taggedCode 2 (.fork x y) /\ p = taggedCode 3 b /\ Matches y b) \/
    (exists x, s = taggedCode 3 x /\ p = taggedCode 4 .leaf) \/
    (exists x a b, s = taggedCode 3 x /\ p = taggedCode 1 (.fork a b) /\
      Matches x a /\ Matches (taggedCode 3 x) b) := by
  change Run _ (single _) equation <-> _
  simp [equation, Run.test, Run.pair, Run.choice, Run.invoke, Run.existsValue,
    Expr.get, Expr.getLit, v0, v1, v2, v3, v4, event, Services.pair, Services.fork, Services.tagTerm,
    Services.quote, single, Api.bind, taggedCode, Matches, and_assoc]

def Query (label : A -> Data) (s : Script A) (p : Path A) :=
  Provable theory pathSlot (.fork (s.code label) (p.code label))

theorem separated (x y : A) :
    (forall label : A -> Data, label x = label y) <-> x = y := by
  classical
  constructor
  . intro h
    by_cases eq : x = y
    . exact eq
    . have bad := h (fun a => if x = a then .leaf else .fork .leaf .leaf)
      simp [eq] at bad
  . intro eq label
    exact congrArg label eq

/- Quantifying over labelings prevents two distinct source instructions
from being conflated. A two-valued labeling separates any such pair. -/
set_option maxHeartbeats 1800000 in
theorem exactPath (s : Script A) (p : Path A) :
    (forall label, Query label s p) <-> Fits s p := by
  have peel (label : A -> Data) (x : Script A) (y : Path A) :
      Query label x y <-> Matches (x.code label) (y.code label) := adequate ..
  simp only [peel]
  induction p generalizing s <;> cases s <;>
    conv => lhs; intro label; rw [unfoldRule]
  all_goals
    simp [Script.code, Path.code, Fits, taggedCode, tagCode, and_assoc, forall_and, separated]

  all_goals try exact Exists.intro (fun _ : A => Data.leaf) trivial
  case pair.seq a b ih jh x y => exact and_congr (ih _) (jh _)
  case pair.loop a b ih jh x => exact and_congr (ih x) (jh (.loop x))
  case left.alt a ih x y => exact ih x
  case right.alt a ih x y => exact ih y

end Gnosis.Libraries.Control
