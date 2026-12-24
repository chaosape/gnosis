import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Binding

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.Nominal.Sets
open Lucifer.HigherOrder.Quantified (liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem Template.interpSubstitution (M : Scoped.SupportedModel S N) (rho : Valuation M P) {G H}
    (a : Template S N P G) (sigma : Substitution S G H) (env : Environment M.toModel H) :
    (a.substitute sigma).interp M rho env = a.interp M rho (substituteEnvironment M.toModel sigma env) := by
  match a with
  | .hole i args | .mu b args => simp only [substitute, interp, substitutionCompose]
  | .fixed a => exact Kernel.interpSubstitution M sigma env a
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, interp, interpSubstitution M rho a sigma env, interpSubstitution M rho b sigma env]
  | .bang a => simp only [substitute, interp, interpSubstitution M rho a sigma env]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, interp, interpSubstitution M rho a (liftSubstitution s sigma), substitutionLift]
termination_by structural a

theorem Template.meaningSubstitution (M : Scoped.SupportedModel S N) (rho : Valuation M P) {G H}
    (a : Template S N P G) (sigma : Substitution S G H) :
    (a.substitute sigma).meaning M rho = (a.meaning M rho).compose (argumentEnvironment M sigma) := by
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  change (((a.substitute sigma).meaning M rho).toFun env).predicate.toFun =
    ((a.meaning M rho).toFun ((argumentEnvironment M sigma).toFun env)).predicate.toFun
  rw [agreement, agreement, interpSubstitution, argumentEnvironmentAgreement]

namespace Definition
def evaluate (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (p : Environment M.toModel K -> M.resources.pcm.Pred) :
    {G : List (Ty S.arity)} -> Definition S N P K G -> Environment M.toModel G -> M.resources.pcm.Pred
  | _, .recur args, env => p (substituteEnvironment M.toModel args env)
  | _, .fixed a, env => Template.interp M rho a env
  | _, .tensor a b, env => M.resources.pcm.star (evaluate M rho p a env) (evaluate M rho p b env)
  | _, .lolli a b, env => M.resources.pcm.wand (Template.interp M rho a env) (evaluate M rho p b env)
  | _, .conj a b, env => fun r => evaluate M rho p a env r /\ evaluate M rho p b env r
  | _, .plus a b, env => fun r => evaluate M rho p a env r \/ evaluate M rho p b env r
  | _, .bang a, env => M.resources.bang (evaluate M rho p a env)
  | _, .all _ a, env => fun r => forall x, evaluate M rho p a (x,env) r
  | _, .ex _ a, env => fun r => exists x, evaluate M rho p a (x,env) r
  | _, .nabla s allowed a, env => fun r => Lucifer.Nominal.Cofinite
      (fun n => evaluate M rho p a ((M.domain s allowed).atom n,env) r)

theorem evaluateMonotone (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K G} (a : Definition S N P K G)
    {p q : Environment M.toModel K -> M.resources.pcm.Pred} (below : forall env r, p env r -> q env r) :
    forall env r, evaluate M rho p a env r -> evaluate M rho q a env r := by
  match a with
  | .recur args => exact fun env r h => below _ r h
  | .fixed a => exact fun _ _ h => h
  | .tensor a b =>
    intro env r h
    exact M.resources.pcm.starCases h (fun x y join px py => M.resources.pcm.starIntro join
      (evaluateMonotone M rho a below env x px) (evaluateMonotone M rho b below env y py))
  | .lolli a b => exact fun env r h x result join ax => evaluateMonotone M rho b below env result (h x result join ax)
  | .conj a b => exact fun env r h => .intro (evaluateMonotone M rho a below env r h.1) (evaluateMonotone M rho b below env r h.2)
  | .plus a b =>
    exact fun env r h => h.elim
      (fun h => .inl (evaluateMonotone M rho a below env r h)) (fun h => .inr (evaluateMonotone M rho b below env r h))
  | .bang a =>
    intro env r h
    let .intro t (.intro persistent (.intro sub hr)) := h
    exact .intro t (.intro persistent (.intro (fun x hx => evaluateMonotone M rho a below env x (sub x hx)) hr))
  | .all s a => exact fun env r h x => evaluateMonotone M rho a below (x,env) r (h x)
  | .ex s a => exact fun env r h => h.elim (fun x hx => .intro x (evaluateMonotone M rho a below (x,env) r hx))
  | .nabla s allowed a =>
    intro env r h
    let .intro e he := h
    exact .intro e (fun n hn => evaluateMonotone M rho a below _ r (he n hn))
termination_by structural a

theorem evaluateAgreement (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K G} (a : Definition S N P K G)
    (p : (predicateSpace M K).Carrier) (env : Environment M.toModel G) :
    Definition.interp M rho a p env = evaluate M rho (fun env => (p.toFun env).predicate.toFun) a env := by
  match a with
  | .recur args =>
    unfold Definition.interp
    rw [Definition.meaning]
    change (p.toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
  | .fixed a =>
    unfold Definition.interp
    rw [Definition.meaning]
    exact Template.agreement M rho a env
  | .tensor a b =>
    unfold Definition.interp
    rw [Definition.meaning]
    change M.resources.pcm.star (Definition.interp M rho a p env) (Definition.interp M rho b p env) = _
    rw [evaluateAgreement M rho a p env, evaluateAgreement M rho b p env]
    rfl
  | .lolli a b =>
    unfold Definition.interp
    rw [Definition.meaning]
    change M.resources.pcm.wand ((Template.meaning M rho a).toFun env).predicate.toFun (Definition.interp M rho b p env) = _
    rw [Template.agreement, evaluateAgreement M rho b p env]
    rfl
  | .conj a b =>
    unfold Definition.interp
    rw [Definition.meaning]
    change (fun r => Definition.interp M rho a p env r /\ Definition.interp M rho b p env r) = _
    rw [evaluateAgreement M rho a p env, evaluateAgreement M rho b p env]
    rfl
  | .plus a b =>
    unfold Definition.interp
    rw [Definition.meaning]
    change (fun r => Definition.interp M rho a p env r \/ Definition.interp M rho b p env r) = _
    rw [evaluateAgreement M rho a p env, evaluateAgreement M rho b p env]
    rfl
  | .bang a =>
    unfold Definition.interp
    rw [Definition.meaning]
    change M.resources.bang (Definition.interp M rho a p env) = _
    rw [evaluateAgreement M rho a p env]
    rfl
  | .all s a =>
    unfold Definition.interp
    rw [Definition.meaning]
    change (fun r => forall x, Definition.interp M rho a p (x,env) r) = _
    simp only [evaluateAgreement M rho a, evaluate]
  | .ex s a =>
    unfold Definition.interp
    rw [Definition.meaning]
    change (fun r => exists x, Definition.interp M rho a p (x,env) r) = _
    simp only [evaluateAgreement M rho a, evaluate]
  | .nabla s allowed a =>
    unfold Definition.interp
    rw [Definition.meaning]
    change (fun r => Lucifer.Nominal.Cofinite (fun n => Definition.interp M rho a p ((M.domain s allowed).atom n,env) r)) = _
    simp only [evaluateAgreement M rho a, evaluate]
termination_by structural a

theorem operatorAgreement (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (a : Definition S N P K K)
    (p : (predicateSpace M K).Carrier) (env : Environment M.toModel K) :
    (((Definition.operator M rho a).toFun p).toFun env).predicate.toFun = Definition.evaluate M rho (fun env => (p.toFun env).predicate.toFun) a env := by
  rw [Definition.operator]
  exact evaluateAgreement M rho a p env

theorem operatorMonotone (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (a : Definition S N P K K) :
    M.action.RelationMonotone (M.toModel.envSpace K) (Definition.operator M rho a) := by
  intro p q below env r h
  rw [operatorAgreement] at h
  rw [operatorAgreement]
  exact evaluateMonotone M rho a below env r h

theorem leastFixed (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (a : Definition S N P K K) :
    (Definition.operator M rho a).toFun (Definition.least M rho a) = Definition.least M rho a :=
  M.action.relationLeastFixed _ _ (operatorMonotone M rho a)

theorem leastInduction (M : Scoped.SupportedModel S N) (rho : Valuation M P) {K} (a : Definition S N P K K) (i : (predicateSpace M K).Carrier)
    (step : forall env r, Definition.evaluate M rho (fun env => (i.toFun env).predicate.toFun) a env r -> (i.toFun env).predicate.toFun r) :
    forall env r, ((Definition.least M rho a).toFun env).predicate.toFun r -> (i.toFun env).predicate.toFun r := by
  apply M.action.relationLeastInduction
  intro env r h
  rw [operatorAgreement] at h
  exact step env r h

end Definition

mutual
  theorem Template.meaningBind (M : Scoped.SupportedModel S N) (rho : Valuation M Q) {G}
      (a : Template S N P G) (theta : Replacement S N P Q) :
      (a.bind theta).meaning M rho = a.meaning M (fun i => (theta i).meaning M rho) := by
    match a with
    | .hole i args =>
      rw [Template.bind, Template.meaning]
      exact Template.meaningSubstitution M rho (theta i) args
    | .fixed a => rw [Template.bind, Template.meaning, Template.meaning]
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      rw [Template.bind, Template.meaning, Template.meaning,
        Template.meaningBind M rho a theta, Template.meaningBind M rho b theta]
    | .bang a => rw [Template.bind, Template.meaning, Template.meaning, Template.meaningBind M rho a theta]
    | .all s a | .ex s a | .nabla s allowed a =>
      rw [Template.bind, Template.meaning, Template.meaning, Template.meaningBind M rho a theta]
    | .mu b args =>
      rw [Template.bind, Template.meaning, Template.meaning,
        Definition.operator, Definition.operator, Definition.meaningBind M rho b theta]
  theorem Definition.meaningBind (M : Scoped.SupportedModel S N) (rho : Valuation M Q) {K G}
      (a : Definition S N P K G) (theta : Replacement S N P Q) :
      (a.bind theta).meaning M rho = a.meaning M (fun i => (theta i).meaning M rho) := by
    match a with
    | .recur args => rw [Definition.bind, Definition.meaning, Definition.meaning]
    | .fixed a => rw [Definition.bind, Definition.meaning, Definition.meaning, Template.meaningBind M rho a theta]
    | .tensor a b | .conj a b | .plus a b =>
      rw [Definition.bind, Definition.meaning, Definition.meaning,
        Definition.meaningBind M rho a theta, Definition.meaningBind M rho b theta]
    | .lolli a b =>
      rw [Definition.bind, Definition.meaning, Definition.meaning,
        Template.meaningBind M rho a theta, Definition.meaningBind M rho b theta]
    | .bang a => rw [Definition.bind, Definition.meaning, Definition.meaning, Definition.meaningBind M rho a theta]
    | .all s a | .ex s a | .nabla s allowed a =>
      rw [Definition.bind, Definition.meaning, Definition.meaning, Definition.meaningBind M rho a theta]
end

theorem Template.interpBind (M : Scoped.SupportedModel S N) (rho : Valuation M Q) {G}
    (a : Template S N P G) (theta : Replacement S N P Q) (env : Environment M.toModel G) :
    (a.bind theta).interp M rho env = a.interp M (fun i => (theta i).meaning M rho) env := by
  rw [<- Template.agreement, Template.meaningBind, Template.agreement]

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
