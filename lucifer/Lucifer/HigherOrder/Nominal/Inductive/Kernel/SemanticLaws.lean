import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution weakeningSubstitution instantiateSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

abbrev extendEnvironment {G} (M : Scoped.SupportedModel S N) (s : Ty S.arity)
    (value : (M.types.interp s).Carrier) (env : Environment M.toModel G) : Environment M.toModel (s :: G) := (value,env)

theorem interpSubstitution (M : Scoped.SupportedModel S N) {G H} (sigma : Substitution S G H)
    (env : Environment M.toModel H) (a : Formula S N G) :
    interp M (substituteFormula sigma a) env = interp M a (substituteEnvironment M.toModel sigma env) := by
  match a with
  | .atom p args =>
    simp only [substituteFormula, interp, evalSubst]
  | .equal t u | .fresh s allowed t u => simp only [substituteFormula, interp, evalSubst]
  | .one | .top | .zero => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substituteFormula, interp, interpSubstitution M sigma env a, interpSubstitution M sigma env b]
  | .bang a => simp only [substituteFormula, interp, interpSubstitution M sigma env a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substituteFormula, interp, interpSubstitution M (liftSubstitution s sigma), substitutionLift]
  | .mu b args => simp only [substituteFormula, interp, substitutionCompose]
termination_by structural a

namespace Body

def evaluate (M : Scoped.SupportedModel S N) {K} (p : Environment M.toModel K -> M.resources.pcm.Pred) :
    {G : List (Ty S.arity)} -> Body S N K G -> Environment M.toModel G -> M.resources.pcm.Pred
  | _, .recur args, env => p (substituteEnvironment M.toModel args env)
  | _, .fixed a, env => Kernel.interp M a env
  | _, .tensor a b, env => M.resources.pcm.star (evaluate M p a env) (evaluate M p b env)
  | _, .lolli a b, env => M.resources.pcm.wand (Kernel.interp M a env) (evaluate M p b env)
  | _, .conj a b, env => fun r => evaluate M p a env r /\ evaluate M p b env r
  | _, .plus a b, env => fun r => evaluate M p a env r \/ evaluate M p b env r
  | _, .bang a, env => M.resources.bang (evaluate M p a env)
  | _, .all _ a, env => fun r => forall x, evaluate M p a (x,env) r
  | _, .ex _ a, env => fun r => exists x, evaluate M p a (x,env) r
  | _, .nabla s allowed a, env => fun r => Lucifer.Nominal.Cofinite
      (fun n => evaluate M p a ((M.domain s allowed).atom n,env) r)

theorem evaluateMonotone (M : Scoped.SupportedModel S N) {K G} (a : Body S N K G)
    {p q : Environment M.toModel K -> M.resources.pcm.Pred} (below : forall env r, p env r -> q env r) :
    forall env r, evaluate M p a env r -> evaluate M q a env r := by
  match a with
  | .recur args => exact fun env r h => below _ r h
  | .fixed a => exact fun _ _ h => h
  | .tensor a b =>
    intro env r h
    exact M.resources.pcm.starCases h (fun x y join px py => M.resources.pcm.starIntro join
      (evaluateMonotone M a below env x px) (evaluateMonotone M b below env y py))
  | .lolli a b => exact fun env r h x result join ax => evaluateMonotone M b below env result (h x result join ax)
  | .conj a b => exact fun env r h => .intro (evaluateMonotone M a below env r h.1) (evaluateMonotone M b below env r h.2)
  | .plus a b =>
    exact fun env r h => h.elim
      (fun h => .inl (evaluateMonotone M a below env r h)) (fun h => .inr (evaluateMonotone M b below env r h))
  | .bang a =>
    intro env r h
    let .intro t (.intro persistent (.intro sub hr)) := h
    exact .intro t (.intro persistent (.intro (fun x hx => evaluateMonotone M a below env x (sub x hx)) hr))
  | .all s a => exact fun env r h x => evaluateMonotone M a below (x,env) r (h x)
  | .ex s a => exact fun env r h => h.elim (fun x hx => .intro x (evaluateMonotone M a below (x,env) r hx))
  | .nabla s allowed a =>
    intro env r h
    let .intro e he := h
    exact .intro e (fun n hn => evaluateMonotone M a below _ r (he n hn))
termination_by structural a

theorem evaluateFill (M : Scoped.SupportedModel S N) {K G} (a : Body S N K G) (p : Formula S N K)
    (env : Environment M.toModel G) : Kernel.interp M (a.fill p) env = evaluate M (Kernel.interp M p) a env := by
  match a with
  | .recur args => exact Kernel.interpSubstitution M args env p
  | .fixed a => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [fill, evaluate, Kernel.interp, evaluateFill M a p env, evaluateFill M b p env]
  | .lolli a b | .bang b => simp only [fill, evaluate, Kernel.interp, evaluateFill M b p env]
  | .all s a | .ex s a | .nabla s allowed a => simp only [fill, evaluate, Kernel.interp, evaluateFill M a p]
termination_by structural a

theorem evaluateAgreement (M : Scoped.SupportedModel S N) {K G} (a : Body S N K G)
    (p : (predicateSpace M K).Carrier) (env : Environment M.toModel G) :
    Body.interp M a p env = evaluate M (fun env => (p.toFun env).predicate.toFun) a env := by
  match a with
  | .recur args =>
    unfold Body.interp
    rw [Body.meaning]
    change (p.toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
  | .fixed a =>
    unfold Body.interp
    rw [Body.meaning]
    exact Kernel.agreement M a env
  | .tensor a b =>
    unfold Body.interp
    rw [Body.meaning]
    change M.resources.pcm.star (Body.interp M a p env) (Body.interp M b p env) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .lolli a b =>
    unfold Body.interp
    rw [Body.meaning]
    change M.resources.pcm.wand ((Formula.meaning M a).toFun env).predicate.toFun (Body.interp M b p env) = _
    rw [Kernel.agreement, evaluateAgreement M b p env]
    rfl
  | .conj a b =>
    unfold Body.interp
    rw [Body.meaning]
    change (fun r => Body.interp M a p env r /\ Body.interp M b p env r) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .plus a b =>
    unfold Body.interp
    rw [Body.meaning]
    change (fun r => Body.interp M a p env r \/ Body.interp M b p env r) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .bang a =>
    unfold Body.interp
    rw [Body.meaning]
    change M.resources.bang (Body.interp M a p env) = _
    rw [evaluateAgreement M a p env]
    rfl
  | .all s a =>
    unfold Body.interp
    rw [Body.meaning]
    change (fun r => forall x, Body.interp M a p (x,env) r) = _
    simp only [evaluateAgreement M a, evaluate]
  | .ex s a =>
    unfold Body.interp
    rw [Body.meaning]
    change (fun r => exists x, Body.interp M a p (x,env) r) = _
    simp only [evaluateAgreement M a, evaluate]
  | .nabla s allowed a =>
    unfold Body.interp
    rw [Body.meaning]
    change (fun r => Lucifer.Nominal.Cofinite (fun n => Body.interp M a p ((M.domain s allowed).atom n,env) r)) = _
    simp only [evaluateAgreement M a, evaluate]
termination_by structural a

theorem operatorAgreement (M : Scoped.SupportedModel S N) {K} (a : Body S N K K)
    (p : (predicateSpace M K).Carrier) (env : Environment M.toModel K) :
    (((Body.operator M a).toFun p).toFun env).predicate.toFun = Body.evaluate M (fun env => (p.toFun env).predicate.toFun) a env := by
  rw [Body.operator]
  exact evaluateAgreement M a p env

theorem operatorMonotone (M : Scoped.SupportedModel S N) {K} (a : Body S N K K) :
    M.action.RelationMonotone (M.toModel.envSpace K) (Body.operator M a) := by
  intro p q below env r h
  rw [operatorAgreement] at h
  rw [operatorAgreement]
  exact evaluateMonotone M a below env r h

theorem leastFixed (M : Scoped.SupportedModel S N) {K} (a : Body S N K K) :
    (Body.operator M a).toFun (Body.least M a) = Body.least M a :=
  M.action.relationLeastFixed _ _ (operatorMonotone M a)

theorem leastInduction (M : Scoped.SupportedModel S N) {K} (a : Body S N K K) (i : (predicateSpace M K).Carrier)
    (step : forall env r, Body.evaluate M (fun env => (i.toFun env).predicate.toFun) a env r -> (i.toFun env).predicate.toFun r) :
    forall env r, ((Body.least M a).toFun env).predicate.toFun r -> (i.toFun env).predicate.toFun r := by
  apply M.action.relationLeastInduction
  intro env r h
  rw [operatorAgreement] at h
  exact step env r h

end Body
end Lucifer.HigherOrder.Nominal.Inductive.Kernel
