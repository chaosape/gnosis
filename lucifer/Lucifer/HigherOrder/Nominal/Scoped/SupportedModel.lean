import Lucifer.HigherOrder.Nominal.Scoped.Semantics
import Lucifer.Nominal.Sets.FiniteProduct
import Lucifer.Nominal.Sets.Connectives

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets

/-- A named injection into a nominal type is an equivariant map. -/
def NameDomain.asMap {X : Space} (D : NameDomain X) : Map Space.names X where
  toFun := D.atom
  finite := .intro [] (functionSupport.mpr (fun p _ n => D.equivariant p n))

/-- Freshness of a typed nominal value is existential over the name it
    denotes. Ordinary values of a nominal type need not all be name atoms. -/
def NameDomain.freshness {X Y : Space} (D : NameDomain X) : Map (X.product Y) Truth where
  toFun := fun xy => Exists fun a => xy.1 = D.atom a /\ Fresh Y a xy.2
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ xy
    apply propext
    constructor
    . intro h
      let .intro a (.intro equal fresh) := h
      refine .intro (p.unapply a) (.intro ?_ ?_)
      . apply X.action.injective p
        change X.action.act p xy.1 = D.atom a at equal
        rw [equal, <- D.equivariant, p.rightInv]
      . have h := freshTransport fresh p.inverse
        change Fresh Y (p.unapply a) (Y.action.act p.inverse (Y.action.act p xy.2)) at h
        simpa only [Y.action.cancelLeft] using h
    . intro h
      let .intro a (.intro equal fresh) := h
      exact .intro (p.apply a) (.intro ((congrArg (X.action.act p) equal).trans (D.equivariant p a).symm)
        (freshTransport fresh p))

namespace Scoped
variable {S : Signature} {N : List (Ty S.arity)}

structure SupportedModel (S : Signature) (N : List (Ty S.arity)) extends ScopedModel S N where
  resources : ResourceModel
  action : ResourceAction resources
  predicate : (p : PredicateSymbol S) ->
    Map (Space.finiteProduct p.arity (fun i => types.interp (p.domain i))) action.assertions

abbrev SupportedModel.forget (M : SupportedModel S N) : Scoped.Model S N where
  toScopedModel := M.toScopedModel
  resources := M.resources
  predicate := fun p args => ((M.predicate p).toFun args).predicate.toFun
  predicateStable := fun p args => ((M.predicate p).toFun args).stable

/-- Tests consume only discardable resources; truth by itself does not pay
    for or copy an unrelated linear assumption. -/
def SupportedModel.test (M : SupportedModel S N) : Map Truth M.action.assertions where
  toFun := fun P => M.action.conj.toFun (M.action.one,{
    predicate := Map.constant M.action.space P
    stable := fun _ _ h => h })
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ P
    apply ResourceAction.Assertion.ext M.action
    funext r
    apply propext
    change (M.resources.discard r /\ P) <-> (M.resources.discard (M.action.action.act p.inverse r) /\ P)
    exact and_congr (M.action.discard p.inverse r).symm Iff.rfl

/-- Every combined formula denotes a supported map over a single shared
    environment, including equality, freshness and generic binders. -/
def SupportedModel.formula (M : SupportedModel S N) {G} :
    Formula S N G -> Map (M.toModel.envSpace G) M.action.assertions
  | .atom p args => (M.predicate p).compose
      (Map.tuple (fun i => M.types.interp (p.domain i)) (fun i => denote M.toModel (args i)))
  | .equal (s := s) t u => M.test.compose
      ((equality (M.types.interp s)).compose ((denote M.toModel t).pair (denote M.toModel u)))
  | .fresh s allowed n t => M.test.compose
      ((M.domain s allowed).freshness.compose ((denote M.toModel n).pair (denote M.toModel t)))
  | .one => Map.constant _ M.action.one
  | .top => Map.constant _ M.action.top
  | .zero => Map.constant _ M.action.zero
  | .tensor A B => M.action.tensor.compose ((M.formula A).pair (M.formula B))
  | .lolli A B => M.action.lolli.compose ((M.formula A).pair (M.formula B))
  | .conj A B => M.action.conj.compose ((M.formula A).pair (M.formula B))
  | .plus A B => M.action.plus.compose ((M.formula A).pair (M.formula B))
  | .bang A => M.action.bang.compose (M.formula A)
  | .all s A => (M.action.universal (M.types.interp s)).compose
      (Map.curry ((M.formula A).compose ((Map.second _ _).pair (Map.first _ _))))
  | .ex s A => (M.action.existential (M.types.interp s)).compose
      (Map.curry ((M.formula A).compose ((Map.second _ _).pair (Map.first _ _))))
  | .nabla s allowed A => M.action.generic.compose
      (Map.curry ((M.formula A).compose
        (((M.domain s allowed).asMap.compose (Map.second _ _)).pair (Map.first _ _))))

theorem SupportedModel.agreement (M : SupportedModel S N) {G} (A : Formula S N G)
    (env : Environment M.toModel G) :
    ((M.formula A).toFun env).predicate.toFun = interp M.forget A env := by
  induction A with
  | atom p args | equal t u | fresh s allowed n t | one | top | zero => rfl
  | tensor A B ih jh =>
    change M.resources.pcm.star ((M.formula A).toFun env).predicate.toFun
      ((M.formula B).toFun env).predicate.toFun = _
    rw [ih, jh]
    rfl
  | lolli A B ih jh =>
    change M.resources.pcm.wand ((M.formula A).toFun env).predicate.toFun
      ((M.formula B).toFun env).predicate.toFun = _
    rw [ih, jh]
    rfl
  | conj A B ih jh =>
    change (fun r => ((M.formula A).toFun env).predicate.toFun r /\
      ((M.formula B).toFun env).predicate.toFun r) = _
    rw [ih, jh]
    rfl
  | plus A B ih jh =>
    change (fun r => ((M.formula A).toFun env).predicate.toFun r \/
      ((M.formula B).toFun env).predicate.toFun r) = _
    rw [ih, jh]
    rfl
  | bang A ih => exact congrArg M.resources.bang (ih env)
  | all s A ih =>
    funext r
    apply propext
    change (forall x, ((M.formula A).toFun (x,env)).predicate.toFun r) <-> _
    simp only [ih, interp]
  | ex s A ih =>
    funext r
    apply propext
    change (exists x, ((M.formula A).toFun (x,env)).predicate.toFun r) <-> _
    simp only [ih, interp]
  | nabla s allowed A ih =>
    funext r
    change Lucifer.Nominal.Cofinite
      (fun a => ((M.formula A).toFun ((M.domain s allowed).atom a,env)).predicate.toFun r) = _
    simp only [ih, interp]

theorem SupportedModel.formulaSupported (M : SupportedModel S N) {G} (A : Formula S N G) :
    Exists fun E : List Lucifer.Nominal.Name => forall p, p.Fixes E -> forall env r,
      interp M.forget A ((M.toModel.envSpace G).action.act p env) (M.action.action.act p r) <->
        interp M.forget A env r := by
  let .intro E hE := (M.formula A).finite
  refine .intro E (fun p hp env r => ?_)
  rw [<- M.agreement, <- M.agreement, functionSupport.mp hE p hp env]
  change ((M.formula A).toFun env).predicate.toFun
    (M.action.action.act p.inverse (M.action.action.act p r)) <-> _
  rw [M.action.action.cancelLeft]

/-- The support is chosen after fixing both the environment and resource.
    One fresh witness then decides this generic formula at that resource. -/
theorem SupportedModel.nablaFreshWitness (M : SupportedModel S N) {G s}
    (allowed : List.Mem s N) (A : Formula S N (s :: G))
    (env : Environment M.toModel G) (r : M.resources.pcm.Resource) :
    Exists fun E : List Lucifer.Nominal.Name => forall a, Lucifer.Nominal.Outside a E ->
      (interp M.forget (.nabla s allowed A) env r <->
        interp M.forget A ((M.domain s allowed).atom a,env) r) := by
  let F : Map Space.names M.action.assertions := (M.formula A).compose
    ((M.domain s allowed).asMap.pair (Map.constant _ env))
  let .intro E hE := ((M.action.familyTruth F).toFun r).finite
  refine .intro E (fun a ha => ?_)
  have result := M.action.nablaAtFresh F r hE ha
  change Lucifer.Nominal.Cofinite (fun a => ((M.formula A).toFun ((M.domain s allowed).atom a,env)).predicate.toFun r) <->
    ((M.formula A).toFun ((M.domain s allowed).atom a,env)).predicate.toFun r at result
  simpa only [M.agreement, interp] using result

end Scoped
end Lucifer.HigherOrder.Nominal
