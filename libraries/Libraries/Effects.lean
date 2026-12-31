import Libraries.Completion
import Libraries.Api.Frame

/-! Link a statement with a caller-selected SL transition family.
The two conjuncts share both ends of the call list. Only its consumed
prefix must be a path, even when an unused reply is invalid. -/
namespace Gnosis.Libraries.Effects
open Api Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots
open Services (pack3 pack4)

variable {R : Slots}

abbrev slots (R : Slots) : Slots := [U] :: [U] :: (Statements.Completion.slots ++ R)
def entry : Slot (slots R) [U] := .here
def path : Slot (slots R) [U] := .there .here
def inject : Labels (Statements.Completion.slots ++ R) (slots R) := fun i => .there (.there i)

private def runBody (R : Slots) : Body (slots R) [U] :=
  ruleFor q with s t a env cs z rest =>
    .both (.equal q (.fork (.fork s t) (.fork a (pack4 env cs z rest))))
      (.both (.call (inject (left R Statements.Completion.entry)) (.fork a (pack4 env cs z rest)))
        (.call path (pack4 s cs rest t)))

private def pathBody (i : Slot R [U]) : Body (slots R) [U] :=
  .either (ruleFor q with s rest => .equal q (pack4 s rest rest s))
    (ruleFor q with s e cs rest t mid =>
      .both (.equal q (pack4 s (.fork e cs) rest t))
        (.both (.call (inject (right Statements.Completion.slots i)) (pack3 s e mid))
          (.call path (pack4 mid cs rest t))))

variable (p : Program R) (i : Slot R [U])

private def extra : {G : Scope} -> Slot [[U],[U]] G -> Body (slots R) G
  | _, .here => runBody R
  | _, .there .here => pathBody i
  | _, .there (.there j) => nomatch j

def theory : Program (slots R) where
  body := join (X := Body (slots R)) (extra i)
    (fun j => ((Statements.Completion.theory.link p).body j).map inject)

def query (s t a env cs z rest : Data) :=
  Data.fork (.fork s t) (Statements.Completion.query a env cs z rest)

def packet (s e t : Data) := Data.fork s (.fork e t)

def Checks (s cs rest t : Data) :=
  Holds (theory p i) path (.fork s (.fork cs (.fork rest t)))

private theorem imported (j : Slot (Statements.Completion.slots ++ R) [U]) (d : Data) :
    Provable (theory p i) (inject j) d <->
      Provable (Statements.Completion.theory.link p) j d := by
  apply transport (f := @inject R)
  intro K k
  exact joinRight (X := Body (slots R)) (extra i)
    (fun l => ((Statements.Completion.theory.link p).body l).map inject) k

private theorem program (d : Data) :
    Holds (theory p i) (inject (left R Statements.Completion.entry)) d <->
    Provable Statements.Completion.theory Statements.Completion.entry d := by
  rw [<- adequate, imported, linkLeft]

private theorem service (d : Data) :
    Holds (theory p i) (inject (right Statements.Completion.slots i)) d <-> Provable p i d := by
  rw [<- adequate, imported, linkRight]

local macro "peelEffects" : tactic => `(tactic|
  simp only [Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
    pack4, pack3, Services.pair, Services.fork, Expr.get, single, Api.bind,
    Data.fork.injEq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left',
    true_and, and_true, and_false, false_and, true_or, or_true, false_or, or_false, program, service])

theorem exact (s t a env cs z rest : Data) :
    Provable (theory p i) entry (query s t a env cs z rest) <->
    Provable Statements.Completion.theory Statements.Completion.entry
      (Statements.Completion.query a env cs z rest) /\ Checks p i s cs rest t := by
  rw [adequate]
  change Run _ (single _) (runBody R) <-> _
  unfold runBody Checks query Statements.Completion.query
  peelEffects

theorem peel (s cs rest t : Data) :
    Checks p i s cs rest t <->
    (cs = rest /\ t = s) \/ exists e tail mid, cs = .fork e tail /\
      Provable p i (packet s e mid) /\ Checks p i mid tail rest t := by
  change Run _ (single _) (pathBody i) <-> _
  unfold pathBody Checks packet
  peelEffects
  simp [eq_comm]

end Gnosis.Libraries.Effects
