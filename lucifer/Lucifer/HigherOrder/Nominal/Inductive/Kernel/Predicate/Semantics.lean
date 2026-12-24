import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Predicate parameters range over supported resource relations, not just
    atomic observations or syntactically definable formula meanings. -/
abbrev Valuation (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Map (M.toModel.envSpace K) M.action.assertions

private def extendArguments (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity)) (s : Ty S.arity) :
    Map (((M.toModel.envSpace G).product (predicateSpace M K)).product (M.types.interp s))
      ((M.toModel.envSpace (s :: G)).product (predicateSpace M K)) :=
  ((Map.second _ _).pair ((Map.first _ _).compose (Map.first _ _))).pair ((Map.second _ _).compose (Map.first _ _))

private def extendNames (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity)) (s : Ty S.arity) (allowed : List.Mem s N) :
    Map (((M.toModel.envSpace G).product (predicateSpace M K)).product Space.names)
      ((M.toModel.envSpace (s :: G)).product (predicateSpace M K)) :=
  (((M.domain s allowed).asMap.compose (Map.second _ _)).pair ((Map.first _ _).compose (Map.first _ _))).pair
    ((Map.second _ _).compose (Map.first _ _))

mutual
  def Template.meaning (M : Scoped.SupportedModel S N) (rho : Valuation M P) {G} :
      Template S N P G -> Map (M.toModel.envSpace G) M.action.assertions
    | .hole i args => (rho i).compose (argumentEnvironment M args)
    | .fixed a => Formula.meaning M a
    | .tensor A B => M.action.tensor.compose ((Template.meaning M rho A).pair (Template.meaning M rho B))
    | .lolli A B => M.action.lolli.compose ((Template.meaning M rho A).pair (Template.meaning M rho B))
    | .conj A B => M.action.conj.compose ((Template.meaning M rho A).pair (Template.meaning M rho B))
    | .plus A B => M.action.plus.compose ((Template.meaning M rho A).pair (Template.meaning M rho B))
    | .bang A => M.action.bang.compose (Template.meaning M rho A)
    | .all s A => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((Template.meaning M rho A).compose ((Map.second _ _).pair (Map.first _ _))))
    | .ex s A => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((Template.meaning M rho A).compose ((Map.second _ _).pair (Map.first _ _))))
    | .nabla s allowed A => M.action.generic.compose
        (Map.curry ((Template.meaning M rho A).compose
          (((M.domain s allowed).asMap.compose (Map.second _ _)).pair (Map.first _ _))))

    | .mu b args => (M.action.relationLeast (M.toModel.envSpace _) (Definition.operator M rho b)).compose (argumentEnvironment M args)
  def Definition.meaning (M : Scoped.SupportedModel S N) (rho : Valuation M P) : {K G : List (Ty S.arity)} -> Definition S N P K G ->
      Map ((M.toModel.envSpace G).product (predicateSpace M K)) M.action.assertions
    | _, _, .recur args => (Map.application _ _).compose
        ((Map.second _ _).pair ((argumentEnvironment M args).compose (Map.first _ _)))
    | _, _, .fixed A => (Template.meaning M rho A).compose (Map.first _ _)
    | _, _, .tensor A B => M.action.tensor.compose ((Definition.meaning M rho A).pair (Definition.meaning M rho B))
    | _, _, .conj A B => M.action.conj.compose ((Definition.meaning M rho A).pair (Definition.meaning M rho B))
    | _, _, .plus A B => M.action.plus.compose ((Definition.meaning M rho A).pair (Definition.meaning M rho B))
    | _, _, .lolli A B => M.action.lolli.compose (((Template.meaning M rho A).compose (Map.first _ _)).pair (Definition.meaning M rho B))
    | _, _, .bang A => M.action.bang.compose (Definition.meaning M rho A)
    | _, _, .all s A => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((Definition.meaning M rho A).compose (extendArguments M _ _ s)))
    | _, _, .ex s A => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((Definition.meaning M rho A).compose (extendArguments M _ _ s)))
    | _, _, .nabla s allowed A => M.action.generic.compose
        (Map.curry ((Definition.meaning M rho A).compose (extendNames M _ _ s allowed)))

  def Definition.operator (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (a : Definition S N P K K) : Map (predicateSpace M K) (predicateSpace M K) :=
    Map.curry ((Definition.meaning M rho a).compose ((Map.second _ _).pair (Map.first _ _)))
end


def Definition.interp (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K G} (a : Definition S N P K G)
    (p : (predicateSpace M K).Carrier) (env : Environment M.toModel G) : M.resources.pcm.Pred :=
  ((Definition.meaning M rho a).toFun (env,p)).predicate.toFun

def Definition.least (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (a : Definition S N P K K) : (predicateSpace M K).Carrier :=
  M.action.relationLeast (M.toModel.envSpace K) (Definition.operator M rho a)

def Template.interp (M : Scoped.SupportedModel S N) (rho : Valuation M P) {context : List (Ty S.arity)} :
    Template S N P context -> Environment M.toModel context -> M.resources.pcm.Pred
  | .hole i args, env => ((rho i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun
  | .fixed a, env => Kernel.interp M a env
  | .tensor a b, env => M.resources.pcm.star (Template.interp M rho a env) (Template.interp M rho b env)
  | .lolli a b, env => M.resources.pcm.wand (Template.interp M rho a env) (Template.interp M rho b env)
  | .conj a b, env => fun r => And (Template.interp M rho a env r) (Template.interp M rho b env r)
  | .plus a b, env => fun r => Or (Template.interp M rho a env r) (Template.interp M rho b env r)
  | .bang a, env => M.resources.bang (Template.interp M rho a env)
  | .all _ body, env => fun r => forall v, Template.interp M rho body ((fun value env => (value,env)) v env) r
  | .ex _ body, env => fun r => exists v, Template.interp M rho body ((fun value env => (value,env)) v env) r

  | .nabla s allowed body, env => fun r =>
      Lucifer.Nominal.Cofinite (fun a => Template.interp M rho body ((fun value env => (value,env)) ((M.domain s allowed).atom a) env) r)

  | .mu b args, env => ((Definition.least M rho b).toFun (substituteEnvironment M.toModel args env)).predicate.toFun

theorem Template.agreement (M : Scoped.SupportedModel S N) (rho : Valuation M P) {G} (a : Template S N P G) (env : Environment M.toModel G) :
    ((Template.meaning M rho a).toFun env).predicate.toFun = Template.interp M rho a env := by
  match a with
  | .hole i args =>
    rw [Template.meaning]
    change ((rho i).toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
  | .fixed a => rw [Template.meaning]; exact Kernel.agreement M a env
  | .tensor a b =>
    rw [Template.meaning]
    change M.resources.pcm.star ((Template.meaning M rho a).toFun env).predicate.toFun
      ((Template.meaning M rho b).toFun env).predicate.toFun = _
    rw [Template.agreement M rho a env, Template.agreement M rho b env]
    rfl
  | .lolli a b =>
    rw [Template.meaning]
    change M.resources.pcm.wand ((Template.meaning M rho a).toFun env).predicate.toFun
      ((Template.meaning M rho b).toFun env).predicate.toFun = _
    rw [Template.agreement M rho a env, Template.agreement M rho b env]
    rfl
  | .conj a b =>
    rw [Template.meaning]
    change (fun r => ((Template.meaning M rho a).toFun env).predicate.toFun r /\
      ((Template.meaning M rho b).toFun env).predicate.toFun r) = _
    rw [Template.agreement M rho a env, Template.agreement M rho b env]
    rfl
  | .plus a b =>
    rw [Template.meaning]
    change (fun r => ((Template.meaning M rho a).toFun env).predicate.toFun r \/
      ((Template.meaning M rho b).toFun env).predicate.toFun r) = _
    rw [Template.agreement M rho a env, Template.agreement M rho b env]
    rfl
  | .bang a => rw [Template.meaning]; exact congrArg M.resources.bang (Template.agreement M rho a env)
  | .all s a =>
    rw [Template.meaning]
    funext r
    change (forall x, ((Template.meaning M rho a).toFun (x,env)).predicate.toFun r) = _
    simp only [Template.agreement M rho a, Template.interp]
  | .ex s a =>
    rw [Template.meaning]
    funext r
    change (exists x, ((Template.meaning M rho a).toFun (x,env)).predicate.toFun r) = _
    simp only [Template.agreement M rho a, Template.interp]
  | .nabla s allowed a =>
    rw [Template.meaning]
    funext r
    change Lucifer.Nominal.Cofinite (fun n => ((Template.meaning M rho a).toFun ((M.domain s allowed).atom n,env)).predicate.toFun r) = _
    simp only [Template.agreement M rho a, Template.interp]
  | .mu b args =>
    rw [Template.meaning]
    change ((Definition.least M rho b).toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
termination_by structural a

theorem Template.interpStable (M : Scoped.SupportedModel S N) (rho : Valuation M P) {G} (a : Template S N P G) (env : Environment M.toModel G) :
    M.resources.Stable (Template.interp M rho a env) := by
  rw [<- Template.agreement]
  exact ((Template.meaning M rho a).toFun env).stable


def formulaValuation (M : Scoped.SupportedModel S N) (rho : Assignment S N P) : Valuation M P :=
  fun i => Formula.meaning M (rho i)

theorem formulaMeaningSubstitution (M : Scoped.SupportedModel S N) {K G}
    (a : Formula S N K) (args : Substitution S K G) :
    Formula.meaning M (substituteFormula args a) = (Formula.meaning M a).compose (argumentEnvironment M args) := by
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  change ((Formula.meaning M (substituteFormula args a)).toFun env).predicate.toFun =
    ((Formula.meaning M a).toFun ((argumentEnvironment M args).toFun env)).predicate.toFun
  rw [agreement, agreement, interpSubstitution, argumentEnvironmentAgreement]

mutual
  theorem Template.meaningInstantiate (M : Scoped.SupportedModel S N) {G} (a : Template S N P G)
      (rho : Assignment S N P) : a.meaning M (formulaValuation M rho) = Formula.meaning M (a.instantiate rho) := by
    match a with
    | .hole i args =>
      rw [Template.meaning, Template.instantiate]
      exact (formulaMeaningSubstitution M (rho i) args).symm
    | .fixed a => rw [Template.meaning, Template.instantiate]
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      rw [Template.instantiate, Template.meaning, Formula.meaning,
        Template.meaningInstantiate M a rho, Template.meaningInstantiate M b rho]
    | .bang a => rw [Template.instantiate, Template.meaning, Formula.meaning, Template.meaningInstantiate M a rho]
    | .all s a | .ex s a | .nabla s allowed a =>
      rw [Template.instantiate, Template.meaning, Formula.meaning, Template.meaningInstantiate M a rho]
    | .mu b args =>
      rw [Template.instantiate, Template.meaning, Formula.meaning,
        Definition.operator, Body.operator, Definition.meaningInstantiate M b rho]
  theorem Definition.meaningInstantiate (M : Scoped.SupportedModel S N) {K G} (a : Definition S N P K G)
      (rho : Assignment S N P) : a.meaning M (formulaValuation M rho) = Body.meaning M (a.instantiate rho) := by
    match a with
    | .recur args => rw [Definition.instantiate, Definition.meaning, Body.meaning]
    | .fixed a => rw [Definition.instantiate, Definition.meaning, Body.meaning, Template.meaningInstantiate M a rho]
    | .tensor a b | .conj a b | .plus a b =>
      rw [Definition.instantiate, Definition.meaning, Body.meaning,
        Definition.meaningInstantiate M a rho, Definition.meaningInstantiate M b rho]
    | .lolli a b =>
      rw [Definition.instantiate, Definition.meaning, Body.meaning,
        Template.meaningInstantiate M a rho, Definition.meaningInstantiate M b rho]
    | .bang a => rw [Definition.instantiate, Definition.meaning, Body.meaning, Definition.meaningInstantiate M a rho]
    | .all s a | .ex s a | .nabla s allowed a =>
      rw [Definition.instantiate, Definition.meaning, Body.meaning, Definition.meaningInstantiate M a rho]
      rfl
end

theorem Definition.operatorInstantiate (M : Scoped.SupportedModel S N) {K} (b : Definition S N P K K)
    (rho : Assignment S N P) : b.operator M (formulaValuation M rho) = Body.operator M (b.instantiate rho) := by
  rw [Definition.operator, Body.operator, Definition.meaningInstantiate]

theorem Template.interpInstantiate (M : Scoped.SupportedModel S N) (rho : Assignment S N P) {G}
    (a : Template S N P G) (env : Environment M.toModel G) :
    a.interp M (formulaValuation M rho) env = Kernel.interp M (a.instantiate rho) env := by
  rw [<- Template.agreement, Template.meaningInstantiate, Kernel.agreement]

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
