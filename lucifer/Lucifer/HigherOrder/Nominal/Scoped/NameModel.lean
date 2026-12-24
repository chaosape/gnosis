import Lucifer.HigherOrder.Nominal.Scoped.Countermodels
import Lucifer.HigherOrder.Nominal.Scoped.Semantics
import Lucifer.Countermodels

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets

theorem nameValueInjective {S} (A : Ty S.arity) (a b : Lucifer.Nominal.Name)
    (equal : nameValue (S := S) a A = nameValue b A) : a = b := by
  induction A with
  | param i => nomatch i
  | base s | con c args ih => exact equal
  | arrow A B ih jh =>
    exact jh (congrArg (fun f => f.toFun (nameValue 0 A)) equal)

theorem nameValueEquivariant {S} (A : Ty S.arity) (p : Permutation) (a : Lucifer.Nominal.Name) :
    nameValue (S := S) (p.apply a) A = ((nameTypes S).interp A).action.act p (nameValue a A) := by
  induction A with
  | param i => nomatch i
  | base s | con c args ih => rfl
  | arrow A B ih jh =>
    apply Map.ext
    funext x
    exact jh

/-- A concrete name injection exists for every selected simple type. At an
    arrow type it selects constant functions; generic names need not exhaust
    the entire universally quantified carrier. -/
def nameDomainAt (S : Signature) (A : Ty S.arity) : NameDomain ((nameTypes S).interp A) where
  atom := fun a => nameValue a A
  injective := nameValueInjective A _ _
  equivariant := nameValueEquivariant A

def allNameScoped (S : Signature) (N : List (Ty S.arity)) : ScopedModel S N where
  toParameterModel := nameParameters S 0
  domain := fun A _ => nameDomainAt S A

def tokenModel (S : Signature) (N : List (Ty S.arity)) : Scoped.Model S N where
  toScopedModel := allNameScoped S N
  resources := Lucifer.tokens.toPartial.asResource
  predicate := fun _ _ r => r = (1 : Nat)
  predicateStable := by
    intro p args x y r join discard own
    change x = (0 : Nat) at discard
    subst x
    have eq := (Lucifer.tokens.toPartial.leftId y r).mp join
    exact eq.trans own

theorem tokenHistoryInhabited {S N G} (hist : Scoped.History S N G) :
    Exists fun env : Environment (tokenModel S N).toModel G =>
      Scoped.History.Legal (tokenModel S N).toScopedModel hist env := by
  induction hist with
  | empty => exact .intro PUnit.unit True.intro
  | ordinary s g ih =>
    let .intro env legal := ih
    exact .intro (nameValue 0 s,env) legal
  | fresh s allowed g ih =>
    let .intro env legal := ih
    let .intro E hE := Scoped.History.cofiniteLegal (tokenModel S N).toScopedModel allowed legal
    let .intro a ha := Lucifer.Nominal.existsFresh E
    exact .intro (_,env) (hE a ha)

end Lucifer.HigherOrder.Nominal
