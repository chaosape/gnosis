import Lucifer.HigherOrder.Linear.Semantics
import Lucifer.HigherOrder.Linear.Metatheory
import Lucifer.HigherOrder.Examples
import Lucifer.Countermodels
import Lucifer.Labelled.Countermodels

namespace Lucifer.HigherOrder.Linear

theorem noDuplication {S G p} (t : Term S G p) :
    Not (Derives .full [atom t] (.tensor (atom t) (atom t))) := Labelled.noDuplication _

theorem noDiscard {S G p} (t : Term S G p) : Not (Derives .full [atom t] .one) := Labelled.noDiscard _

theorem noPromotion {S G p} (t : Term S G p) :
    Not (Derives .full [atom t] (.bang (atom t))) := Labelled.noPromotion _

theorem consistency {S G p} (t : Term S G p) : Not (Derives .full [] (atom t)) := Labelled.consistency _

theorem zeroConsistency {S G p} : Not (Derives (S := S) (G := G) (p := p) .full [] .zero) :=
  Labelled.zeroConsistency


/-- Every observation requires exactly one strict token. This concrete model
    inhabits the class independently of whether its term values are equal. -/
def tokenInterpretation : ResourceInterpretation Examples.signature Examples.nat where
  terms := Examples.model
  resources := Lucifer.tokens.toPartial.asResource
  observe := fun _ => Lucifer.tokens.toPartial.asResource.asAlgebra.val 0

theorem tokenAtom {G} (t : Term Examples.signature G Examples.nat)
    (env : Environment Examples.model G) (r : Nat) :
    (tokenInterpretation.interp (atom t) env).val r <-> r = 1 := Iff.rfl

theorem tokenNoDiscard {G} (t : Term Examples.signature G Examples.nat)
    (env : Environment Examples.model G) : Not (tokenInterpretation.Valid [atom t] .one) := by
  intro valid
  have input : (tokenInterpretation.context [atom t] env).val (1 : Nat) := by
    change Exists fun x : Nat => Exists fun y : Nat => 1 = x + y /\ x = 1 /\ y = 0
    exact .intro 1 (.intro 0 (.intro rfl (.intro rfl rfl)))
  have impossible : (1 : Nat) = 0 := valid env (1 : Nat) input
  cases impossible

theorem tokenNoDuplication {G} (t : Term Examples.signature G Examples.nat)
    (env : Environment Examples.model G) :
    Not (tokenInterpretation.Valid [atom t] (.tensor (atom t) (atom t))) := by
  intro valid
  have input : (tokenInterpretation.context [atom t] env).val (1 : Nat) := by
    change Exists fun x : Nat => Exists fun y : Nat => 1 = x + y /\ x = 1 /\ y = 0
    exact .intro 1 (.intro 0 (.intro rfl (.intro rfl rfl)))
  have output := valid env (1 : Nat) input
  change Exists fun x : Nat => Exists fun y : Nat => 1 = x + y /\ x = 1 /\ y = 1 at output
  let .intro x (.intro y (.intro total (.intro hx hy))) := output
  rw [hx, hy] at total
  contradiction

end Lucifer.HigherOrder.Linear
