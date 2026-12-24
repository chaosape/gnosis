import Lucifer.HigherOrder.Nominal.Inductive.Positive.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution weakeningSubstitution instantiateSubstitution)
open Kernel.Predicate (Slot)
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
  | .mu b i args => simp only [substituteFormula, interp, substitutionCompose]
termination_by structural a

namespace Pattern

def evaluate (M : Scoped.SupportedModel S N) {polarity P} (p : {K : List (Ty S.arity)} -> Slot P K -> Environment M.toModel K -> M.resources.pcm.Pred) :
    {G : List (Ty S.arity)} -> Pattern S N P polarity G -> Environment M.toModel G -> M.resources.pcm.Pred
  | _, .recur i args, env => p i (substituteEnvironment M.toModel args env)
  | _, .fixed a, env => Positive.interp M a env
  | _, .tensor a b, env => M.resources.pcm.star (evaluate M p a env) (evaluate M p b env)
  | _, .lolli a b, env => M.resources.pcm.wand (evaluate M p a env) (evaluate M p b env)
  | _, .conj a b, env => fun r => evaluate M p a env r /\ evaluate M p b env r
  | _, .plus a b, env => fun r => evaluate M p a env r \/ evaluate M p b env r
  | _, .bang a, env => M.resources.bang (evaluate M p a env)
  | _, .all _ a, env => fun r => forall x, evaluate M p a (x,env) r
  | _, .ex _ a, env => fun r => exists x, evaluate M p a (x,env) r
  | _, .nabla s allowed a, env => fun r => Lucifer.Nominal.Cofinite
      (fun n => evaluate M p a ((M.domain s allowed).atom n,env) r)

theorem evaluateMonotone (M : Scoped.SupportedModel S N) {polarity P G} (a : Pattern S N P polarity G)
    {p q : {K : List (Ty S.arity)} -> Slot P K -> Environment M.toModel K -> M.resources.pcm.Pred}
    (below : forall {K} (i : Slot P K) env r, if polarity then (p i env r -> q i env r) else (q i env r -> p i env r)) :
    forall env r, evaluate M p a env r -> evaluate M q a env r := by
  match a with
  | .recur i args => exact fun env r h => below i _ r h
  | .fixed a => exact fun _ _ h => h
  | .tensor a b =>
    intro env r h
    exact M.resources.pcm.starCases h (fun x y join px py => M.resources.pcm.starIntro join
      (evaluateMonotone M a below env x px) (evaluateMonotone M b below env y py))
  | .lolli a b =>
    have reverse : forall {K} (i : Slot P K) env r, if !polarity then (q i env r -> p i env r) else (p i env r -> q i env r) := by
      cases polarity <;> exact below
    exact fun env r h x result join ax => evaluateMonotone M b below env result
      (h x result join (evaluateMonotone M a reverse env x ax))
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

theorem evaluateFill (M : Scoped.SupportedModel S N) {polarity P G} (a : Pattern S N P polarity G) (p : Assignment S N P)
    (env : Environment M.toModel G) : Positive.interp M (a.fill p) env = evaluate M (fun j => Positive.interp M (p j)) a env := by
  match a with
  | .recur i args => exact Positive.interpSubstitution M args env (p i)
  | .fixed a => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [fill, evaluate, Positive.interp, evaluateFill M a p env, evaluateFill M b p env]
  | .bang b => simp only [fill, evaluate, Positive.interp, evaluateFill M b p env]
  | .all s a | .ex s a | .nabla s allowed a => simp only [fill, evaluate, Positive.interp, evaluateFill M a p]
termination_by structural a

theorem evaluateAgreement (M : Scoped.SupportedModel S N) {polarity P G} (a : Pattern S N P polarity G)
    (p : ResourceValuation M P) (env : Environment M.toModel G) :
    Pattern.interp M a p env = evaluate M (fun i env => ((p i).toFun env).predicate.toFun) a env := by
  match a with
  | .recur i args =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change ((p i).toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [argumentEnvironmentAgreement]
    rfl
  | .fixed a =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    exact Positive.agreement M a env
  | .tensor a b =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change M.resources.pcm.star (Pattern.interp M a p env) (Pattern.interp M b p env) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .lolli a b =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change M.resources.pcm.wand (Pattern.interp M a p env) (Pattern.interp M b p env) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .conj a b =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change (fun r => Pattern.interp M a p env r /\ Pattern.interp M b p env r) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .plus a b =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change (fun r => Pattern.interp M a p env r \/ Pattern.interp M b p env r) = _
    rw [evaluateAgreement M a p env, evaluateAgreement M b p env]
    rfl
  | .bang a =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change M.resources.bang (Pattern.interp M a p env) = _
    rw [evaluateAgreement M a p env]
    rfl
  | .all s a =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change (fun r => forall x, Pattern.interp M a p (x,env) r) = _
    simp only [evaluateAgreement M a, evaluate]
  | .ex s a =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change (fun r => exists x, Pattern.interp M a p (x,env) r) = _
    simp only [evaluateAgreement M a, evaluate]
  | .nabla s allowed a =>
    unfold Pattern.interp
    rw [Pattern.meaning]
    change (fun r => Lucifer.Nominal.Cofinite (fun n => Pattern.interp M a p ((M.domain s allowed).atom n,env) r)) = _
    simp only [evaluateAgreement M a, evaluate]
termination_by structural a

end Pattern

theorem familyOperatorAgreement (M : Scoped.SupportedModel S N) {P} (b : Family S N P)
    (p : ResourceValuation M P) {K} (i : Slot P K) (env : Environment M.toModel K) :
    ((((familyOperator M b).toFun p i).toFun env).predicate.toFun) =
      Pattern.evaluate M (fun j env => ((p j).toFun env).predicate.toFun) (b i) env :=
  Pattern.evaluateAgreement M (b i) p env

theorem familyOperatorMonotone (M : Scoped.SupportedModel S N) {P} (b : Family S N P) :
    Kernel.Predicate.Family.Monotone M (familyOperator M b) := by
  intro p q below K i env r h
  rw [familyOperatorAgreement] at h
  rw [familyOperatorAgreement]
  exact Pattern.evaluateMonotone M (b i) below env r h

theorem familyLeastFixed (M : Scoped.SupportedModel S N) {P} (b : Family S N P) :
    @Eq (ResourceValuation M P) ((familyOperator M b).toFun (familyLeast M b)) (familyLeast M b) :=
  Kernel.Predicate.Family.leastFixed M _ (familyOperatorMonotone M b)

theorem familyLeastInduction (M : Scoped.SupportedModel S N) {P} (b : Family S N P) (i : ResourceValuation M P)
    (step : forall {K} (j : Slot P K) env r,
      Pattern.evaluate M (fun j env => ((i j).toFun env).predicate.toFun) (b j) env r -> ((i j).toFun env).predicate.toFun r) :
    Kernel.Predicate.Family.Below M (familyLeast M b) i := by
  apply Kernel.Predicate.Family.leastInduction
  intro K j env r h
  rw [familyOperatorAgreement] at h
  exact step j env r h

end Lucifer.HigherOrder.Nominal.Inductive.Positive
