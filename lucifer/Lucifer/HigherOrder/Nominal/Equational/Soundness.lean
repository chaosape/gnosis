import Lucifer.HigherOrder.Nominal.Equational.Theory
import Lucifer.HigherOrder.Nominal.Scoped.Countermodels
import Lucifer.HigherOrder.Nominal.Conversion

namespace Lucifer.HigherOrder.Nominal.Equational
open Lucifer.Nominal.Sets
universe u
variable {S : Signature} {N : List (Ty S.arity)}

def Fact.Holds {G} (M : ScopedModel.{u} S N) (env : Environment M.toModel G) : Fact S N G -> Prop
  | .equal t u => eval M.toModel t env = eval M.toModel u env
  | .fresh (s := s) (t := t) allowed n value => Exists fun a =>
      eval M.toModel n env = (M.domain s allowed).atom a /\
        Fresh (M.types.interp t) a (eval M.toModel value env)

theorem Fact.holdsSubstitute {G H} (M : ScopedModel.{u} S N) (env : Environment M.toModel H)
    (sigma : Substitution S G H) (f : Fact S N G) :
    (f.substitute sigma).Holds M env <-> f.Holds M (substituteEnvironment M.toModel sigma env) := by
  cases f <;> simp only [Fact.substitute, Fact.Holds, evalSubst]

theorem Entails.sound {G} {hist : Scoped.History S N G} {E : List (Fact S N G)} {f : Fact S N G}
    (proof : Entails hist E f) (M : ScopedModel.{u} S N) (env : Environment M.toModel G)
    (legal : Scoped.History.Legal M hist env) (facts : forall a, List.Mem a E -> a.Holds M env) :
    f.Holds M env := by
  induction proof with
  | hyp mem => exact facts _ mem
  | convert eq => exact conversionSound eq M.toModel env
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | congr body _ ih =>
    change eval M.toModel (instantiate body _) env = eval M.toModel (instantiate body _) env
    rw [evalInstantiate, evalInstantiate, ih]
  | history p => exact p.sound M env legal
  | freshCongr _ _ _ ih jh kh =>
    let .intro a (.intro named fresh) := kh
    exact .intro a (.intro (ih.symm.trans named) (jh.subst fresh))

theorem Inconsistent.refutes {G} {hist : Scoped.History S N G} {E : List (Fact S N G)}
    (proof : Inconsistent hist E) (M : ScopedModel.{u} S N) (env : Environment M.toModel G)
    (legal : Scoped.History.Legal M hist env) (facts : forall a, List.Mem a E -> a.Holds M env) : False := by
  let .intro s (.intro allowed (.intro t proof)) := proof
  let .intro a (.intro named fresh) := proof.sound M env legal facts
  rw [named] at fresh
  exact ((M.domain s allowed).atomFresh a a).mp fresh rfl

theorem emptyConsistent {G} (hist : Scoped.History S [.base 0] G) : Not (Inconsistent hist []) := by
  intro proof
  let .intro env legal := Scoped.nameHistoryInhabited hist
  exact proof.refutes (nameScoped S 0) env legal (fun _ mem => nomatch mem)

end Lucifer.HigherOrder.Nominal.Equational
