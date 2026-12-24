import Lucifer.HigherOrder.Nominal.Scoped.Environment

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets
universe u

theorem NameDomain.atomFresh {X : Space.{u}} (D : NameDomain X) (a b : Lucifer.Nominal.Name) :
    Fresh X a (D.atom b) <-> Not (a = b) := by
  constructor
  . intro h
    let .intro E (.intro hs ha) := h
    apply (freshName a b).mp
    refine .intro E (.intro ?_ ha)
    intro p hp
    apply D.injective
    exact (D.equivariant p b).trans (hs p hp)
  . intro h
    refine .intro [b] (.intro ?_ ?_)
    . intro p hp
      rw [<- D.equivariant, hp b (.head _)]
    . intro mem
      exact h (List.mem_singleton.mp mem)

def nameDomain (S : Signature) (s : Nat) : NameDomain ((nameTypes S).interp (.base s)) where
  atom := id
  injective := fun h => h
  equivariant := fun _ _ => rfl

/-- A concrete scoped model with a general-purpose nominal base type. -/
def nameScoped (S : Signature) (n : Lucifer.Nominal.Name) : ScopedModel S [.base 0] where
  toParameterModel := nameParameters S n
  domain := by
    intro s allowed
    have same := List.mem_singleton.mp allowed
    subst s
    exact nameDomain S 0

namespace Scoped
variable {S : Signature} {N : List (Ty S.arity)}

theorem noSelfApartInModel {G s} {g : History S N G} {allowed : List.Mem s N}
    (t : Term S G s) (M : ScopedModel.{u} S N) (env : Environment M.toModel G)
    (legal : History.Legal M g env) : Not (Apart g allowed t t) := by
  intro proof
  let .intro a (.intro equal fresh) := proof.sound M env legal
  rw [equal] at fresh
  exact ((M.domain s allowed).atomFresh a a).mp fresh rfl

theorem nameHistoryInhabited {G} (g : History S [.base 0] G) :
    Exists fun env : Environment (nameScoped S 0).toModel G => History.Legal (nameScoped S 0) g env := by
  induction g with
  | empty => exact .intro PUnit.unit True.intro
  | ordinary s g ih =>
    let .intro env legal := ih
    exact .intro (nameValue 0 s,env) legal
  | fresh s allowed g ih =>
    let .intro env legal := ih
    let .intro E hE := History.cofiniteLegal (nameScoped S 0) allowed legal
    let .intro a ha := Lucifer.Nominal.existsFresh E
    exact .intro (_,env) (hE a ha)

theorem noSelfApart {G s} (g : History S [.base 0] G) (allowed : List.Mem s [.base 0])
    (t : Term S G s) : Not (Apart g allowed t t) := by
  let .intro env legal := nameHistoryInhabited g
  exact noSelfApartInModel t (nameScoped S 0) env legal

end Scoped
end Lucifer.HigherOrder.Nominal
