import Lucifer.HigherOrder.Nominal.Quantified.Soundness
import Lucifer.Nominal.Sets.Connectives

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets

/-- Supported observations tie term values to nominal resource assertions.
    Resources and functions share one coherent permutation of name identities. -/
structure SupportedInterpretation (S : Signature) (p : Ty S.arity) where
  terms : Model S
  resources : ResourceModel
  action : ResourceAction resources
  observe : Map (terms.types.interp p) action.assertions

namespace SupportedInterpretation
variable {S : Signature} {p : Ty S.arity}

abbrev forget (M : SupportedInterpretation S p) : ResourceInterpretation S p where
  terms := M.terms
  resources := M.resources
  observe := fun x => .mk (M.observe.toFun x).predicate.toFun (M.observe.toFun x).stable

def atomMap (M : SupportedInterpretation S p) {G} (a : Linear.Atom S p G) :
    Map (M.terms.envSpace G) M.action.assertions :=
  Quotient.lift (fun t => M.observe.compose (denote M.terms t)) (by
    intro t u conv
    apply Map.ext
    funext env
    exact congrArg M.observe.toFun (conversionSound conv M.terms env)) a

/-- Interpretation yields a supported map from the entire environment,
    rather than separate name identities for individual linear formulas. -/
def formula (M : SupportedInterpretation S p) {G} :
    Lucifer.HigherOrder.Quantified.Formula S p G -> Map (M.terms.envSpace G) M.action.assertions
  | .atom a => M.atomMap a
  | .one => Map.constant _ M.action.one
  | .top => Map.constant _ M.action.top
  | .zero => Map.constant _ M.action.zero
  | .tensor A B => M.action.tensor.compose ((M.formula A).pair (M.formula B))
  | .lolli A B => M.action.lolli.compose ((M.formula A).pair (M.formula B))
  | .conj A B => M.action.conj.compose ((M.formula A).pair (M.formula B))
  | .plus A B => M.action.plus.compose ((M.formula A).pair (M.formula B))
  | .bang A => M.action.bang.compose (M.formula A)
  | .all s A => (M.action.universal (M.terms.types.interp s)).compose
      (Map.curry ((M.formula A).compose ((Map.second _ _).pair (Map.first _ _))))
  | .ex s A => (M.action.existential (M.terms.types.interp s)).compose
      (Map.curry ((M.formula A).compose ((Map.second _ _).pair (Map.first _ _))))

theorem agreement (M : SupportedInterpretation S p) {G}
    (A : Lucifer.HigherOrder.Quantified.Formula S p G) (env : Environment M.terms G) :
    ((M.formula A).toFun env).predicate.toFun = Quantified.interp M.forget A env := by
  induction A with
  | atom a =>
    induction a using Quotient.inductionOn with
    | _ t => rfl
  | one | top | zero => rfl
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
    simp only [ih, Quantified.interp]
  | ex s A ih =>
    funext r
    apply propext
    change (exists x, ((M.formula A).toFun (x,env)).predicate.toFun r) <-> _
    simp only [ih, Quantified.interp]

theorem formulaSupported (M : SupportedInterpretation S p) {G}
    (A : Lucifer.HigherOrder.Quantified.Formula S p G) :
    Exists fun E : List Lucifer.Nominal.Name => forall pi, pi.Fixes E -> forall env r,
      Quantified.interp M.forget A ((M.terms.envSpace G).action.act pi env)
        (M.action.action.act pi r) <-> Quantified.interp M.forget A env r := by
  let .intro E hE := (M.formula A).finite
  refine .intro E (fun pi hp env r => ?_)
  rw [<- M.agreement, <- M.agreement, functionSupport.mp hE pi hp env]
  change ((M.formula A).toFun env).predicate.toFun
    (M.action.action.act pi.inverse (M.action.action.act pi r)) <-> _
  rw [M.action.action.cancelLeft]

theorem freshObservation (M : SupportedInterpretation S p) {G}
    (A : Lucifer.HigherOrder.Quantified.Formula S p G) (env : Environment M.terms G)
    (r : M.resources.pcm.Resource) :
    Exists fun E : List Lucifer.Nominal.Name => forall pi, pi.Fixes E ->
      (Quantified.interp M.forget A env (M.action.action.act pi r) <->
        Quantified.interp M.forget A env r) := by
  let P := (M.formula A).toFun env
  let .intro E hE := P.predicate.finite
  refine .intro E (fun pi hp => ?_)
  rw [<- M.agreement]
  exact iff_of_eq (functionSupport.mp hE pi hp r)

theorem soundness (M : SupportedInterpretation S p) {G m Gamma C}
    (proof : Lucifer.HigherOrder.Quantified.Derives m (G := G) Gamma C)
    (env : Environment M.terms G) (r : M.resources.pcm.Resource)
    (premise : Quantified.interpContext M.forget Gamma env r) :
    ((M.formula C).toFun env).predicate.toFun r := by
  rw [M.agreement]
  exact Quantified.resourceSoundness proof M.forget env r premise

end SupportedInterpretation
end Lucifer.HigherOrder.Nominal
