import Lucifer.HigherOrder.Nominal.Equational.World
import Lucifer.HigherOrder.Nominal.Equational.Soundness

namespace Lucifer.HigherOrder.Nominal.Equational.World
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
universe u
variable {S : Signature} {N : List (Ty S.arity)}

def Legal {G} (M : ScopedModel.{u} S N) (w : World S N G) (env : Environment M.toModel G) : Prop :=
  Scoped.History.Legal M w.history env /\ forall a, List.Mem a w.facts -> a.Holds M env

theorem legalOrdinary {G} (M : ScopedModel.{u} S N) (w : World S N G) (env : Environment M.toModel G)
    (legal : Legal M w env) (s : Ty S.arity) (v : (M.types.interp s).Carrier) :
    Legal M (ordinary s w) (v,env) := by
  refine .intro legal.1 ?_
  intro f mem
  let .intro a (.intro member eq) := List.mem_map.mp mem
  subst f
  rw [Fact.holdsSubstitute]
  change a.Holds M (substituteEnvironment M.toModel (fun v => Term.var (.there v)) (v,env))
  rw [substitutionDrop]
  exact legal.2 a member

theorem cofiniteLegal {G s} (M : ScopedModel.{u} S N) {w : World S N G} (allowed : List.Mem s N)
    {env : Environment M.toModel G} (legal : Legal M w env) :
    Lucifer.Nominal.Cofinite (fun a => Legal M (fresh s allowed w) ((M.domain s allowed).atom a,env)) := by
  let .intro E he := Scoped.History.cofiniteLegal M allowed legal.1
  exact .intro E (fun a outside => .intro (he a outside) (legalOrdinary M w env legal s _).2)

theorem legalMap {G H} (M : ScopedModel.{u} S N) {g : World S N G} {h : World S N H}
    (map : Map g h) (env : Environment M.toModel H) (legal : Legal M h env) :
    Legal M g (substituteEnvironment M.toModel map.terms env) := by
  refine .intro (Scoped.History.legalSubstitution M map.scope env legal.1) ?_
  intro f mem
  exact (f.holdsSubstitute M env map.terms).mp ((map.facts f mem).sound M env legal.1 legal.2)

theorem legalAssume {G} (M : ScopedModel.{u} S N) (w : World S N G) (f : Fact S N G)
    (env : Environment M.toModel G) (legal : Legal M w env) (fact : f.Holds M env) : Legal M (w.assume f) env := by
  refine .intro legal.1 ?_
  intro a mem
  cases mem with
  | head => exact fact
  | tail _ mem => exact legal.2 a mem

end Lucifer.HigherOrder.Nominal.Equational.World
