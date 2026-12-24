import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.SemanticRelation

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/- This proof is independent of derivability and cut. The fixed-point case
   uses semantic induction over supported relations. The recursive argument
   stays positive even when an external predicate occurs negatively. -/
mutual
  theorem Template.interpMap (M : Scoped.SupportedModel S N) {G} (a : Template S N P G)
      {rho eta : Valuation M P} (related : a.SemanticallyRelated M rho eta) :
      forall env r, a.interp M rho env r -> a.interp M eta env r := by
    match a with
    | .hole i args => exact fun env r h => related _ r h
    | .fixed a => exact fun _ _ h => h
    | .tensor a b =>
      intro env r h
      exact M.resources.pcm.starCases h (fun x y join hx hy => M.resources.pcm.starIntro join
        (Template.interpMap M a related.left env x hx) (Template.interpMap M b related.right env y hy))
    | .lolli a b =>
      exact fun env r h x result join hx => Template.interpMap M b related.right env result
        (h x result join (Template.interpMap M a related.left env x hx))
    | .conj a b =>
      exact fun env r h => .intro
        (Template.interpMap M a related.left env r h.left) (Template.interpMap M b related.right env r h.right)
    | .plus a b =>
      exact fun env r h => h.elim
        (fun h => .inl (Template.interpMap M a related.left env r h))
        (fun h => .inr (Template.interpMap M b related.right env r h))
    | .bang a =>
      intro env r h
      let .intro t (.intro persistent (.intro sub hr)) := h
      exact .intro t (.intro persistent (.intro (fun x hx => Template.interpMap M a related env x (sub x hx)) hr))
    | .all s a => exact fun env r h x => Template.interpMap M a related (x,env) r (h x)
    | .ex s a => exact fun env r h => h.elim (fun x hx => .intro x (Template.interpMap M a related (x,env) r hx))
    | .nabla s allowed a =>
      intro env r h
      let .intro e he := h
      exact .intro e (fun n hn => Template.interpMap M a related _ r (he n hn))
    | .mu b args =>
      intro env r h
      apply Definition.leastInduction M rho b (Definition.least M eta b) ?_ _ r h
      intro formal resource input
      have output := Definition.evaluateMap M b related
        (p := fun e => ((Definition.least M eta b).toFun e).predicate.toFun)
        (q := fun e => ((Definition.least M eta b).toFun e).predicate.toFun)
        (fun _ _ h => h) formal resource input
      rw [<- Definition.operatorAgreement, Definition.leastFixed] at output
      exact output
  theorem Definition.evaluateMap (M : Scoped.SupportedModel S N) {K G} (a : Definition S N P K G)
      {rho eta : Valuation M P} (related : a.SemanticallyRelated M rho eta)
      {p q : Environment M.toModel K -> M.resources.pcm.Pred}
      (below : forall env r, p env r -> q env r) :
      forall env r, a.evaluate M rho p env r -> a.evaluate M eta q env r := by
    match a with
    | .recur args => exact fun env r h => below _ r h
    | .fixed a => exact Template.interpMap M a related
    | .tensor a b =>
      intro env r h
      exact M.resources.pcm.starCases h (fun x y join hx hy => M.resources.pcm.starIntro join
        (Definition.evaluateMap M a related.left below env x hx) (Definition.evaluateMap M b related.right below env y hy))
    | .lolli a b =>
      exact fun env r h x result join hx => Definition.evaluateMap M b related.right below env result
        (h x result join (Template.interpMap M a related.left env x hx))
    | .conj a b =>
      exact fun env r h => .intro
        (Definition.evaluateMap M a related.left below env r h.left) (Definition.evaluateMap M b related.right below env r h.right)
    | .plus a b =>
      exact fun env r h => h.elim
        (fun h => .inl (Definition.evaluateMap M a related.left below env r h))
        (fun h => .inr (Definition.evaluateMap M b related.right below env r h))
    | .bang a =>
      intro env r h
      let .intro t (.intro persistent (.intro sub hr)) := h
      exact .intro t (.intro persistent (.intro (fun x hx => Definition.evaluateMap M a related below env x (sub x hx)) hr))
    | .all s a => exact fun env r h x => Definition.evaluateMap M a related below (x,env) r (h x)
    | .ex s a => exact fun env r h => h.elim (fun x hx => .intro x (Definition.evaluateMap M a related below (x,env) r hx))
    | .nabla s allowed a =>
      intro env r h
      let .intro e he := h
      exact .intro e (fun n hn => Definition.evaluateMap M a related below _ r (he n hn))
end

theorem Template.semanticVariance (M : Scoped.SupportedModel S N) {G} (a : Template S N P G)
    (signs : Directions P) (checked : a.checkVariance signs true = true)
    {rho eta : Valuation M P} (related : SemanticDirected M signs rho eta) :
    forall env r, a.interp M rho env r -> a.interp M eta env r :=
  a.interpMap M ((a.semanticVarianceRelated M signs related).left checked)

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
