import Lucifer.Nominal.Equational.World
import Lucifer.Nominal.Constraints.TheorySoundness

namespace Lucifer.Nominal.Equational
open FirstOrder Constraints.Theory
variable {N : List Ty}

namespace World

def Legal {G} (M : Scoped.Model N) (w : World N G) (env : Environment M.base G) : Prop :=
  Scoped.History.Legal M w.history env /\ Satisfies M env w.facts

theorem legalOrdinary {G} (M : Scoped.Model N) (w : World N G) (env : Environment M.base G)
    (legal : Legal M w env) (s : Ty) (v : M.base.Carrier s) :
    Legal M (ordinary s w) (extendEnvironment s v env) := by
  refine .intro legal.1 ?_
  intro f mem
  let .intro a (.intro member eq) := List.mem_map.mp mem
  subst f
  rw [holdsSubstitution]
  have same : substituteEnvironment (weakeningSubstitution s) (extendEnvironment s v env) = env := by
    funext i
    rfl
  rw [same]
  exact legal.2 a member

theorem cofiniteLegal {G s} (M : Scoped.Model N) {w : World N G} (allowed : List.Mem s N)
    {env : Environment M.base G} (legal : Legal M w env) :
    Cofinite (fun a => Legal M (fresh s allowed w)
      (extendEnvironment s ((M.domains s allowed).atom a) env)) := by
  let .intro E he := Scoped.History.cofiniteLegal M allowed legal.1
  exact .intro E (fun a outside => .intro (he a outside) (legalOrdinary M w env legal s _).2)

theorem legalMap {G H} (M : Scoped.Model N) {g : World N G} {h : World N H}
    (map : Map g h) (env : Environment M.base H) (legal : Legal M h env) :
    Legal M g (substituteEnvironment map.terms env) := by
  refine .intro (Scoped.History.legalSubstitution M map.scope env legal.1) ?_
  intro f mem
  exact (holdsSubstitution M env map.terms f).mp ((map.facts f mem).sound M env legal.1 legal.2)

theorem legalAssume {G} (M : Scoped.Model N) (w : World N G) (f : Fact N G)
    (env : Environment M.base G) (legal : Legal M w env) (fact : Holds M env f) : Legal M (w.assume f) env := by
  refine .intro legal.1 ?_
  intro a mem
  cases mem with
  | head => exact fact
  | tail _ mem => exact legal.2 a mem

end World
end Lucifer.Nominal.Equational
