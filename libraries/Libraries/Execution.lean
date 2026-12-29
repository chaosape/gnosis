import Libraries.Control

/-! Structured execution in SL. Each leaf supplies an independently
justified instruction step. No premise connects adjacent steps. The
recursive clauses check the program, all joins and both endpoints. -/
namespace Gnosis.Libraries.Execution
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Services (v0 v1 v2 v3 v4 v5 v6 v7 event pack4)
open Control (Script)

inductive Proof {A X : Type} (step : A -> X -> X -> Prop) where
  | atom (op : A) (start finish : X) (h : step op start finish)
  | pair (middle : X) (first second : Proof step)
  | left (branch : Proof step)
  | right (branch : Proof step)
  | stop

variable {A X : Type} {step : A -> X -> X -> Prop}

def Proof.code (label : A -> Data) (state : X -> Data) : Proof step -> Data
  | .atom op x y _ => taggedCode 0 (.fork (label op) (.fork (state x) (state y)))
  | .pair m a b => taggedCode 1 (.fork (state m) (.fork (a.code label state) (b.code label state)))
  | .left a => taggedCode 2 (a.code label state)
  | .right a => taggedCode 3 (a.code label state)
  | .stop => taggedCode 4 .leaf

def Connects (s : Script A) (p : Proof step) (x y : X) : Prop :=
  match p, s with
  | .atom i a b _, .atom j => i = j /\ x = a /\ y = b
  | .pair m a b, .seq l r => Connects l a x m /\ Connects r b m y
  | .left a, .alt l _ => Connects l a x y
  | .right b, .alt _ r => Connects r b x y
  | .stop, .loop _ => x = y
  | .pair m a b, .loop l => Connects l a x m /\ Connects (.loop l) b m y
  | _, _ => False
termination_by structural p

abbrev slots : Slots := [[U]]
def runSlot : Slot slots [U] := .here

private def ex3 {G : Scope} (b : Body slots (U :: U :: U :: G)) : Body slots G :=
  .someValue (.someValue (.someValue b))

def equation : Body slots [U] :=
  let atom : Body slots [U] :=
    ex3 (.equal v3 (pack4 (event 0 v2) (event 0 (.fork v2 (.fork v1 v0))) v1 v0))
  -- left script, right script, middle, left proof, right proof, start, finish
  let seq : Body slots [U] := .someValue (ex3 (ex3
    (.both (.equal v7 (pack4 (event 1 (.fork v6 v5)) (event 1 (.fork v4 (.fork v3 v2))) v1 v0))
      (.both (.call runSlot (pack4 v6 v3 v1 v4)) (.call runSlot (pack4 v5 v2 v4 v0))))))
  let branch (tag : Nat) (which : Expr [U,U,U,U,U,U]) : Body slots [U] :=
    .someValue (.someValue (ex3
      (.both (.equal v5 (pack4 (event 2 (.fork v4 v3)) (event tag v2) v1 v0))
        (.call runSlot (pack4 which v2 v1 v0)))))
  let stop : Body slots [U] :=
    .someValue (.someValue (.equal v2 (pack4 (event 3 v1) (event 4 .leaf) v0 v0)))
  let more : Body slots [U] := ex3 (ex3
    (.both (.equal v6 (pack4 (event 3 v5) (event 1 (.fork v4 (.fork v3 v2))) v1 v0))
      (.both (.call runSlot (pack4 v5 v3 v1 v4)) (.call runSlot (pack4 (event 3 v5) v2 v4 v0)))))
  .either atom (.either seq (.either (branch 2 v4) (.either (branch 3 v3) (.either stop more))))

def theory : Program slots where
  body := fun {G} i => match G, i with
    | _, .here => equation
    | _, .there j => nomatch j

def query (s p x y : Data) : Data := .fork s (.fork p (.fork x y))

private def Matches (s p x y : Data) := Holds theory runSlot (query s p x y)

private theorem peel (s p x y : Data) :
    Matches s p x y <->
    (exists i, s = taggedCode 0 i /\ p = taggedCode 0 (.fork i (.fork x y))) \/
    (exists l r m a b, s = taggedCode 1 (.fork l r) /\ p = taggedCode 1 (.fork m (.fork a b)) /\
      Matches l a x m /\ Matches r b m y) \/
    (exists l r a, s = taggedCode 2 (.fork l r) /\ p = taggedCode 2 a /\ Matches l a x y) \/
    (exists l r b, s = taggedCode 2 (.fork l r) /\ p = taggedCode 3 b /\ Matches r b x y) \/
    (exists l, s = taggedCode 3 l /\ p = taggedCode 4 .leaf /\ y = x) \/
    (exists l m a b, s = taggedCode 3 l /\ p = taggedCode 1 (.fork m (.fork a b)) /\
      Matches l a x m /\ Matches (taggedCode 3 l) b m y) := by
  change Run _ (single _) equation <-> _
  simp [equation, ex3, Run.test, Run.pair, Run.choice, Run.invoke, Run.existsValue, pack4,
    Expr.get, Expr.getLit, v0, v1, v2, v3, v4, v5, v6, v7, event, Services.pair,
    Services.fork, Services.tagTerm, Services.quote, single, Api.bind, taggedCode,
    query, Matches, and_assoc]

/- Checking all labelings prevents collisions in either the instruction
or state encoding. In particular, two different residual call sequences
cannot be joined by choosing the same label. -/
set_option maxHeartbeats 2000000 in
theorem exact (s : Script A) (p : Proof step) (x y : X) :
    (forall label state, Provable theory runSlot
      (query (s.code label) (p.code label state) (state x) (state y))) <->
    Connects s p x y := by
  have one (a b c d : Data) : Provable theory runSlot (query a b c d) <-> Matches a b c d :=
    adequate ..
  simp only [one]
  letI : Nonempty Data := .intro .leaf
  induction p generalizing s x y <;> cases s <;>
    conv => lhs; intro label state; rw [peel]
  all_goals
    simp [Script.code, Proof.code, Connects, taggedCode, tagCode, and_assoc, forall_and,
      Control.separated]
  case atom.atom => intro _; exact and_congr eq_comm eq_comm
  case stop.loop => exact eq_comm
  case pair.seq m a b ih jh l r => exact and_congr (ih _ _ _) (jh _ _ _)
  case pair.loop m a b ih jh l => exact and_congr (ih l x m) (jh (.loop l) m y)
  case left.alt a ih l r => exact ih l x y
  case right.alt a ih l r => exact ih r x y

/-- A single labeling suffices when every instruction of the selected
script is distinguished from every other possible instruction. -/
def Separates (label : A -> Data) : Script A -> Prop
  | .atom a => forall b, label b = label a -> b = a
  | .seq a b | .alt a b => Separates label a /\ Separates label b
  | .loop a => Separates label a

set_option maxHeartbeats 2000000 in
theorem selected {label : A -> Data} {state : X -> Data}
    (states : Function.Injective state) (s : Script A) (p : Proof step) (x y : X)
    (sep : Separates label s) :
    Holds theory runSlot (query (s.code label) (p.code label state) (state x) (state y)) <->
      Connects s p x y := by
  have eq (a b) : state a = state b <-> a = b := .intro (fun h => states h) (congrArg _)
  change Matches .. <-> _
  induction p generalizing s x y <;> cases s <;> rw [peel]
  all_goals simp [Script.code, Proof.code, Connects, taggedCode, tagCode, and_assoc, eq]
  case atom.atom i _ _ _ j =>
    exact and_congr (.intro (sep i) (congrArg label)) (and_congr eq_comm eq_comm)
  case stop.loop => exact eq_comm
  case pair.seq m a b ih jh l r => exact and_congr (ih _ _ _ sep.1) (jh _ _ _ sep.2)
  case pair.loop m a b ih jh l => exact and_congr (ih l x m sep) (jh (.loop l) m y sep)
  case left.alt a ih l r => exact ih l x y sep.1
  case right.alt a ih l r => exact ih r x y sep.2

end Gnosis.Libraries.Execution
