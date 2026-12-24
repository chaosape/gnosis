import Lucifer.HigherOrder.Nominal.Inductive.Semantics
import Lucifer.HigherOrder.Nominal.Scoped.SupportedModel
import Lucifer.Nominal.Sets.RelationFixedPoint

namespace Lucifer.HigherOrder.Nominal.Inductive
open Lucifer.Nominal.Sets
variable {S : Signature} {N K G : List (Ty S.arity)}

abbrev predicateSpace (M : Scoped.SupportedModel S N) (K : List (Ty S.arity)) : Space :=
  M.action.relations (M.toModel.envSpace K)

def argumentEnvironment (M : Scoped.SupportedModel S N) {G} : {K : List (Ty S.arity)} -> Substitution S K G ->
    Map (M.toModel.envSpace G) (M.toModel.envSpace K)
  | [], _ => Map.constant _ PUnit.unit
  | _ :: _, sigma => (denote M.toModel (sigma .here)).pair (argumentEnvironment M (fun v => sigma (.there v)))

theorem argumentEnvironmentAgreement (M : Scoped.SupportedModel S N) (sigma : Substitution S K G)
    (env : Environment M.toModel G) : (argumentEnvironment M sigma).toFun env = substituteEnvironment M.toModel sigma env := by
  induction K with
  | nil => rfl
  | cons s K ih => exact congrArg (Prod.mk (eval M.toModel (sigma .here) env)) (ih (fun v => sigma (.there v)))

private def extendArguments (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity)) (s : Ty S.arity) :
    Map (((M.toModel.envSpace G).product (predicateSpace M K)).product (M.types.interp s))
      ((M.toModel.envSpace (s :: G)).product (predicateSpace M K)) :=
  ((Map.second _ _).pair ((Map.first _ _).compose (Map.first _ _))).pair ((Map.second _ _).compose (Map.first _ _))

private def extendNames (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity)) (s : Ty S.arity) (allowed : List.Mem s N) :
    Map (((M.toModel.envSpace G).product (predicateSpace M K)).product Space.names)
      ((M.toModel.envSpace (s :: G)).product (predicateSpace M K)) :=
  (((M.domain s allowed).asMap.compose (Map.second _ _)).pair ((Map.first _ _).compose (Map.first _ _))).pair
    ((Map.second _ _).compose (Map.first _ _))

namespace Body

/-- Open recursive bodies have supported joint dependence on the local
    environment, the interpreted predicate and the resource. -/
def supported (M : Scoped.SupportedModel S N) : {G : List (Ty S.arity)} -> Body S N K G ->
    Map ((M.toModel.envSpace G).product (predicateSpace M K)) M.action.assertions
  | _, .recur args => (Map.application _ _).compose
      ((Map.second _ _).pair ((argumentEnvironment M args).compose (Map.first _ _)))
  | _, .fixed A => (M.formula A).compose (Map.first _ _)
  | _, .tensor A B => M.action.tensor.compose ((A.supported M).pair (B.supported M))
  | _, .conj A B => M.action.conj.compose ((A.supported M).pair (B.supported M))
  | _, .plus A B => M.action.plus.compose ((A.supported M).pair (B.supported M))
  | _, .lolli A B => M.action.lolli.compose (((M.formula A).compose (Map.first _ _)).pair (B.supported M))
  | _, .bang A => M.action.bang.compose (A.supported M)
  | _, .all s A => (M.action.universal (M.types.interp s)).compose
      (Map.curry ((A.supported M).compose (extendArguments M K _ s)))
  | _, .ex s A => (M.action.existential (M.types.interp s)).compose
      (Map.curry ((A.supported M).compose (extendArguments M K _ s)))
  | _, .nabla s allowed A => M.action.generic.compose
      (Map.curry ((A.supported M).compose (extendNames M K _ s allowed)))

theorem supportedAgreement (M : Scoped.SupportedModel S N) (A : Body S N K G)
    (P : (predicateSpace M K).Carrier) (env : Environment M.toModel G) :
    ((A.supported M).toFun (env,P)).predicate.toFun =
      A.interp M.forget (fun env => (P.toFun env).predicate.toFun) env := by
  induction A with
  | recur args =>
    change (P.toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
  | fixed A => exact M.agreement A env
  | tensor A B ih jh =>
    change M.resources.pcm.star ((A.supported M).toFun (env,P)).predicate.toFun
      ((B.supported M).toFun (env,P)).predicate.toFun = _
    rw [ih,jh]
    rfl
  | conj A B ih jh =>
    change (fun r => ((A.supported M).toFun (env,P)).predicate.toFun r /\
      ((B.supported M).toFun (env,P)).predicate.toFun r) = _
    rw [ih,jh]
    rfl
  | plus A B ih jh =>
    change (fun r => ((A.supported M).toFun (env,P)).predicate.toFun r \/
      ((B.supported M).toFun (env,P)).predicate.toFun r) = _
    rw [ih,jh]
    rfl
  | lolli A B ih =>
    change M.resources.pcm.wand ((M.formula A).toFun env).predicate.toFun
      ((B.supported M).toFun (env,P)).predicate.toFun = _
    rw [M.agreement,ih]
    rfl
  | bang A ih => exact congrArg M.resources.bang (ih env)
  | all s A ih =>
    funext r
    change (forall x, ((A.supported M).toFun ((x,env),P)).predicate.toFun r) = _
    simp only [ih,interp]
  | ex s A ih =>
    funext r
    change (exists x, ((A.supported M).toFun ((x,env),P)).predicate.toFun r) = _
    simp only [ih,interp]
  | nabla s allowed A ih =>
    funext r
    change Lucifer.Nominal.Cofinite (fun a => ((A.supported M).toFun (((M.domain s allowed).atom a,env),P)).predicate.toFun r) = _
    simp only [ih,interp]

def operator (M : Scoped.SupportedModel S N) (A : Body S N K K) : Map (predicateSpace M K) (predicateSpace M K) :=
  Map.curry ((A.supported M).compose ((Map.second _ _).pair (Map.first _ _)))

theorem operatorAgreement (M : Scoped.SupportedModel S N) (A : Body S N K K) (P : (predicateSpace M K).Carrier)
    (env : Environment M.toModel K) :
    (((A.operator M).toFun P).toFun env).predicate.toFun = A.interp M.forget (fun env => (P.toFun env).predicate.toFun) env :=
  A.supportedAgreement M P env

theorem operatorMonotone (M : Scoped.SupportedModel S N) (A : Body S N K K) :
    M.action.RelationMonotone (M.toModel.envSpace K) (A.operator M) := by
  intro P Q below env r h
  rw [A.operatorAgreement M P env] at h
  rw [A.operatorAgreement M Q env]
  exact A.interpMonotone M.forget below env r h

def least (M : Scoped.SupportedModel S N) (A : Body S N K K) : (predicateSpace M K).Carrier :=
  M.action.relationLeast (M.toModel.envSpace K) (A.operator M)

theorem leastFixed (M : Scoped.SupportedModel S N) (A : Body S N K K) :
    (A.operator M).toFun (A.least M) = A.least M :=
  M.action.relationLeastFixed _ _ (A.operatorMonotone M)

theorem leastInduction (M : Scoped.SupportedModel S N) (A : Body S N K K)
    (I : (predicateSpace M K).Carrier)
    (step : Included M.forget (A.interp M.forget (fun env => (I.toFun env).predicate.toFun)) (fun env => (I.toFun env).predicate.toFun)) :
    Included M.forget (fun env => ((A.least M).toFun env).predicate.toFun) (fun env => (I.toFun env).predicate.toFun) := by
  apply M.action.relationLeastInduction
  intro env r h
  rw [A.operatorAgreement] at h
  exact step env r h

end Body
end Lucifer.HigherOrder.Nominal.Inductive
