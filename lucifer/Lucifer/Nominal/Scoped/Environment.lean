import Lucifer.Nominal.Scoped.History
import Lucifer.Nominal.Linear.Semantics
import Lucifer.Nominal.PrefixSemantics

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

namespace History

def Legal (M : Linear.Model N) : {G : List Ty} -> History N G -> Environment M.base G -> Prop
  | _, .empty, _ => True
  | _, .ordinary _ g, env => Legal M g (NameDomain.tailEnv env)
  | _, .fresh s allowed g, env =>
      Legal M g (NameDomain.tailEnv env) /\ Exists fun a =>
        env 0 = (M.domains s allowed).atom a /\ Outside a (M.domains s allowed).parameters /\
          (M.domains s allowed).Avoids (NameDomain.tailEnv env) a

theorem cofiniteLegal {G s} (M : Linear.Model N) {g : History N G}
    (allowed : List.Mem s N) {env : Environment M.base G} (h : Legal M g env) :
    Cofinite (fun a => Legal M (.fresh s allowed g)
      (extendEnvironment s ((M.domains s allowed).atom a) env)) := by
  let .intro E he := (M.domains s allowed).finiteAvoids env
  refine .intro ((M.domains s allowed).parameters ++ E) (fun a fresh => ?_)
  have both := outsideAppend.mp fresh
  exact .intro h (.intro a (.intro rfl (.intro both.1 (he a both.2))))

theorem legalSubstitution {G H} (M : Linear.Model N) {g : History N G} {h : History N H}
    (m : Map g h) (env : Environment M.base H) (legal : Legal M h env) :
    Legal M g (substituteEnvironment m.terms env) := by
  induction m with
  | id => exact legal
  | assignVar t m ih => exact ih env legal
  | dropOrdinary => exact legal
  | dropFresh => exact legal.1
  | liftOrdinary s m ih =>
    have eq : NameDomain.tailEnv (substituteEnvironment (Map.liftOrdinary s m).terms env) =
        substituteEnvironment m.terms (NameDomain.tailEnv env) := by
      funext i
      exact evaluateWeaken M.base s env (m.terms _ i rfl)
    exact eq.symm.subst (ih _ legal)
  | liftFresh s allowed m ih =>
    let .intro prev (.intro a (.intro same (.intro hp ha))) := legal
    have eq : NameDomain.tailEnv (substituteEnvironment (Map.liftFresh s allowed m).terms env) =
        substituteEnvironment m.terms (NameDomain.tailEnv env) := by
      funext i
      exact evaluateWeaken M.base s env (m.terms _ i rfl)
    simp only [Legal]
    constructor
    . rw [eq]
      exact ih _ prev
    . refine .intro a (.intro same (.intro hp ?_))
      rw [eq]
      exact (M.domains s allowed).avoidsSubstitution m.terms _ hp ha
  | comp m n ihm ihn =>
    have eq : substituteEnvironment (Map.comp m n).terms env =
        substituteEnvironment m.terms (substituteEnvironment n.terms env) := by
      funext i
      exact evaluateSubstitution n.terms env (m.terms _ i rfl)
    rw [eq]
    exact ihm _ (ihn env legal)

end History

theorem Apart.sound {G s t} {g : History N G} {allowed : List.Mem s N}
    {name : Term G s} {value : Term G t} (proof : Apart g allowed name value)
    (M : Linear.Model N) (env : Environment M.base G) (legal : History.Legal M g env) :
    Exists fun a => evaluate name env = (M.domains s allowed).atom a /\
      Outside a ((M.domains s allowed).names t (evaluate value env)) := by
  induction proof with
  | newest allowed g value =>
    let .intro _ (.intro a (.intro same (.intro hp he))) := legal
    refine .intro a (.intro same ?_)
    rw [evaluateWeaken]
    exact (M.domains _ allowed).avoidsEvaluate _ value hp he
  | transport m _ ih =>
    rw [evaluateSubstitution, evaluateSubstitution]
    exact ih _ (History.legalSubstitution M m env legal)

end Lucifer.Nominal.Scoped
