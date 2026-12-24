import Lucifer.HigherOrder.Nominal.Scoped.History
import Lucifer.HigherOrder.Nominal.Parameters

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets
universe u

structure NameDomain (X : Space.{u}) where
  atom : Lucifer.Nominal.Name -> X.Carrier
  injective : forall {a b}, atom a = atom b -> a = b
  equivariant : forall p a, atom (p.apply a) = X.action.act p (atom a)

structure ScopedModel (S : Signature) (N : List (Ty S.arity)) extends ParameterModel.{u} S where
  domain : forall s, List.Mem s N -> NameDomain (types.interp s)

theorem packFresh {S G} (M : Model.{u} S) (a : Lucifer.Nominal.Name)
    (values : {A : Ty S.arity} -> Var G A -> (M.types.interp A).Carrier)
    (fresh : forall {A} (v : Var G A), Fresh (M.types.interp A) a (values v)) :
    Fresh (M.envSpace G) a (pack M values) := by
  induction G with
  | nil => exact .intro [] (.intro (fun _ _ => rfl) (fun h => nomatch h))
  | cons A G ih =>
    apply freshProduct.mpr
    exact .intro (fresh .here) (ih (fun v => values (.there v)) (fun v => fresh (.there v)))

theorem substitutionFresh {S G H} (M : ParameterModel.{u} S) (sigma : Substitution S G H)
    (env : Environment M.toModel H) (a : Lucifer.Nominal.Name)
    (outside : Lucifer.Nominal.Outside a M.parameters) (fresh : Fresh (M.toModel.envSpace H) a env) :
    Fresh (M.toModel.envSpace G) a (substituteEnvironment M.toModel sigma env) :=
  packFresh M.toModel a _ (fun v => evalFresh M (sigma v) env a outside fresh)

theorem substitutionIdentity {S G} (M : Model.{u} S) (env : Environment M G) :
    substituteEnvironment M Term.var env = env := by
  apply environmentExt M
  intro A v
  exact lookupPack M v _

theorem substitutionLift {S G H A} (M : Model.{u} S) (sigma : Substitution S G H)
    (env : Environment M H) (x : (M.types.interp A).Carrier) :
    substituteEnvironment M (sigma.lift A) (x,env) = (x,substituteEnvironment M sigma env) := by
  apply environmentExt M
  intro B v
  unfold substituteEnvironment
  rw [lookupPack]
  cases v with
  | here => rfl
  | there v => exact (evalWeaken M (sigma v) env x).trans (lookupPack M v (fun v => eval M (sigma v) env)).symm

theorem substitutionCompose {S G H K} (M : Model.{u} S)
    (sigma : Substitution S G H) (tau : Substitution S H K) (env : Environment M K) :
    substituteEnvironment M (fun v => subst tau (sigma v)) env =
      substituteEnvironment M sigma (substituteEnvironment M tau env) := by
  apply environmentExt M
  intro A v
  unfold substituteEnvironment
  rw [lookupPack, lookupPack]
  exact evalSubst M (sigma v) tau env

theorem substitutionDrop {S G A} (M : Model.{u} S) (env : Environment M (A :: G)) :
    substituteEnvironment M (fun v => Term.var (.there v)) env = env.2 := by
  apply environmentExt M
  intro B v
  exact lookupPack M v _

namespace Scoped.History
variable {S : Signature} {N : List (Ty S.arity)}

def Legal (M : ScopedModel.{u} S N) : {G : List (Ty S.arity)} ->
    History S N G -> Environment M.toModel G -> Prop
  | _, .empty, _ => True
  | _, .ordinary _ g, env => Legal M g env.2
  | _, .fresh s allowed g, env => Legal M g env.2 /\ Exists fun a =>
      env.1 = (M.domain s allowed).atom a /\ Lucifer.Nominal.Outside a M.parameters /\
        Fresh (M.toModel.envSpace _) a env.2

theorem cofiniteLegal {G s} (M : ScopedModel.{u} S N) {g : History S N G}
    (allowed : List.Mem s N) {env : Environment M.toModel G} (h : Legal M g env) :
    Lucifer.Nominal.Cofinite (fun a => Legal M (.fresh s allowed g) ((M.domain s allowed).atom a,env)) := by
  let .intro E he := freshCofinite (M.toModel.envSpace G) env
  refine .intro (M.parameters ++ E) (fun a ha => ?_)
  have both := Lucifer.Nominal.outsideAppend.mp ha
  exact .intro h (.intro a (.intro rfl (.intro both.1 (he a both.2))))

theorem legalSubstitution {G H} (M : ScopedModel.{u} S N) {g : History S N G} {h : History S N H}
    (m : Map g h) (env : Environment M.toModel H) (legal : Legal M h env) :
    Legal M g (substituteEnvironment M.toModel m.terms env) := by
  induction m with
  | id => simpa only [Map.terms, substitutionIdentity] using legal
  | assignVar t m ih => exact ih env legal
  | dropOrdinary => simpa only [Map.terms, substitutionDrop, Legal] using legal
  | dropFresh => simpa only [Map.terms, substitutionDrop] using legal.1
  | liftOrdinary s m ih =>
    change Legal M (.ordinary s _) (substituteEnvironment M.toModel (Substitution.lift s m.terms) env)
    rw [show env = (env.1,env.2) from rfl, substitutionLift]
    exact ih env.2 legal
  | liftFresh s allowed m ih =>
    change Legal M (.fresh s allowed _) (substituteEnvironment M.toModel (Substitution.lift s m.terms) env)
    rw [show env = (env.1,env.2) from rfl, substitutionLift]
    let .intro prev (.intro a (.intro same (.intro outside hfresh))) := legal
    exact .intro (ih env.2 prev) (.intro a (.intro same (.intro outside
      (substitutionFresh M.toParameterModel m.terms env.2 a outside hfresh))))
  | comp m n ih jh =>
    change Legal M _ (substituteEnvironment M.toModel (fun v => subst n.terms (m.terms v)) env)
    rw [substitutionCompose]
    exact ih _ (jh env legal)

end Scoped.History

namespace Scoped
variable {S : Signature} {N : List (Ty S.arity)}

theorem Apart.sound {G s t} {g : History S N G} {allowed : List.Mem s N}
    {name : Term S G s} {value : Term S G t} (proof : Apart g allowed name value)
    (M : ScopedModel.{u} S N) (env : Environment M.toModel G) (legal : History.Legal M g env) :
    Exists fun a => eval M.toModel name env = (M.domain s allowed).atom a /\
      Fresh (M.types.interp t) a (eval M.toModel value env) := by
  induction proof with
  | newest allowed g value =>
    let .intro _ (.intro a (.intro same (.intro outside hfresh))) := legal
    refine .intro a (.intro same ?_)
    rw [show env = (env.1,env.2) from rfl, evalWeaken]
    exact evalFresh M.toParameterModel value env.2 a outside hfresh
  | transport m _ ih =>
    rw [evalSubst, evalSubst]
    exact ih _ (History.legalSubstitution M m env legal)

end Scoped
end Lucifer.HigherOrder.Nominal
