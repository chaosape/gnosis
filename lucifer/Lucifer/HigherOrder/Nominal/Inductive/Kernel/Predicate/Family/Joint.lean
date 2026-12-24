import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Space

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

private def extendJoint (V E T : Space.{0}) : Map ((V.product E).product T) (V.product (T.product E)) where
  toFun := fun x => (x.1.1, (x.2,x.1.2))
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

private def extendBodyJoint (V E T I : Space.{0}) :
    Map ((V.product (E.product I)).product T) (V.product ((T.product E).product I)) where
  toFun := fun x => (x.1.1, ((x.2,x.1.2.1),x.1.2.2))
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

private def formalJoint (V E I : Space.{0}) : Map ((V.product I).product E) (V.product (E.product I)) where
  toFun := fun x => (x.1.1, (x.2,x.1.2))
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

mutual
  /-- Joint finite support in the predicate valuation and ordinary arguments.
      Pointwise support at each valuation alone would not justify recursion. -/
  def Template.jointMeaning (M : Scoped.SupportedModel S N) {G} : Template S N P G ->
      Map ((valuationSpace M P).product (M.toModel.envSpace G)) M.action.assertions
    | .hole i args => (Map.application _ _).compose
        (((Slot.project (predicateSpace M) i).compose (Map.first _ _)).pair
          ((argumentEnvironment M args).compose (Map.second _ _)))
    | .fixed a => (Formula.meaning M a).compose (Map.second _ _)
    | .tensor a b => M.action.tensor.compose ((Template.jointMeaning M a).pair (Template.jointMeaning M b))
    | .lolli a b => M.action.lolli.compose ((Template.jointMeaning M a).pair (Template.jointMeaning M b))
    | .conj a b => M.action.conj.compose ((Template.jointMeaning M a).pair (Template.jointMeaning M b))
    | .plus a b => M.action.plus.compose ((Template.jointMeaning M a).pair (Template.jointMeaning M b))
    | .bang a => M.action.bang.compose (Template.jointMeaning M a)
    | .all s a => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((Template.jointMeaning M a).compose (extendJoint _ _ _)))
    | .ex s a => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((Template.jointMeaning M a).compose (extendJoint _ _ _)))
    | .nabla s allowed a => M.action.generic.compose
        (Map.curry ((Template.jointMeaning M a).compose ((extendJoint _ _ _).compose
          ((Map.first _ _).pair ((M.domain s allowed).asMap.compose (Map.second _ _))))))
    | .mu b args => (Map.application _ _).compose
        ((((M.action.relationLeastOperation _).compose (Definition.jointOperator M b)).compose (Map.first _ _)).pair
          ((argumentEnvironment M args).compose (Map.second _ _)))
  def Definition.jointMeaning (M : Scoped.SupportedModel S N) : {K G : List (Ty S.arity)} -> Definition S N P K G ->
      Map ((valuationSpace M P).product ((M.toModel.envSpace G).product (predicateSpace M K))) M.action.assertions
    | _, _, .recur args => (Map.application _ _).compose
        (((Map.second _ _).compose (Map.second _ _)).pair
          ((argumentEnvironment M args).compose ((Map.first _ _).compose (Map.second _ _))))
    | _, _, .fixed a => (Template.jointMeaning M a).compose
        ((Map.first _ _).pair ((Map.first _ _).compose (Map.second _ _)))
    | _, _, .tensor a b => M.action.tensor.compose ((Definition.jointMeaning M a).pair (Definition.jointMeaning M b))
    | _, _, .lolli a b => M.action.lolli.compose
        (((Template.jointMeaning M a).compose ((Map.first _ _).pair ((Map.first _ _).compose (Map.second _ _)))).pair
          (Definition.jointMeaning M b))
    | _, _, .conj a b => M.action.conj.compose ((Definition.jointMeaning M a).pair (Definition.jointMeaning M b))
    | _, _, .plus a b => M.action.plus.compose ((Definition.jointMeaning M a).pair (Definition.jointMeaning M b))
    | _, _, .bang a => M.action.bang.compose (Definition.jointMeaning M a)
    | _, _, .all s a => (M.action.universal (M.types.interp s)).compose
        (Map.curry ((Definition.jointMeaning M a).compose (extendBodyJoint _ _ _ _)))
    | _, _, .ex s a => (M.action.existential (M.types.interp s)).compose
        (Map.curry ((Definition.jointMeaning M a).compose (extendBodyJoint _ _ _ _)))
    | _, _, .nabla s allowed a => M.action.generic.compose
        (Map.curry ((Definition.jointMeaning M a).compose ((extendBodyJoint _ _ _ _).compose
          ((Map.first _ _).pair ((M.domain s allowed).asMap.compose (Map.second _ _))))))
  def Definition.jointOperator (M : Scoped.SupportedModel S N) {K} (a : Definition S N P K K) :
      Map (valuationSpace M P) ((predicateSpace M K).arrow (predicateSpace M K)) :=
    Map.curry (Map.curry ((Definition.jointMeaning M a).compose (formalJoint _ _ _)))
end

mutual
  theorem Template.jointAgreement (M : Scoped.SupportedModel S N) {G} (a : Template S N P G)
      (rho : Valuation M P) (env : Environment M.toModel G) :
      (Template.jointMeaning M a).toFun (rho,env) = (Template.meaning M rho a).toFun env := by
    match a with
    | .hole i args | .fixed f => rw [Template.jointMeaning, Template.meaning]; rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      rw [Template.jointMeaning, Template.meaning]
      simp only [Map.compose, Map.pair]
      exact congrArg _ (Prod.ext (Template.jointAgreement M a rho env) (Template.jointAgreement M b rho env))
    | .bang a =>
      rw [Template.jointMeaning, Template.meaning]
      simp only [Map.compose]
      exact congrArg _ (Template.jointAgreement M a rho env)
    | .all s a | .ex s a | .nabla s allowed a =>
      rw [Template.jointMeaning, Template.meaning]
      simp only [Map.compose]
      apply congrArg
      apply Map.ext
      funext x
      exact Template.jointAgreement M a rho _
    | .mu b args =>
      have op : (Definition.jointOperator M b).toFun rho = Definition.operator M rho b := by
        rw [Definition.jointOperator, Definition.operator]
        apply Map.ext
        funext p
        apply Map.ext
        funext e
        exact Definition.jointAgreement M b rho e p
      rw [Template.jointMeaning, Template.meaning]
      change ((M.action.relationLeast _ ((Definition.jointOperator M b).toFun rho)).toFun _ : M.action.Assertion) = _
      rw [op]
      rfl
  theorem Definition.jointAgreement (M : Scoped.SupportedModel S N) {K G} (a : Definition S N P K G)
      (rho : Valuation M P) (env : Environment M.toModel G) (p : (predicateSpace M K).Carrier) :
      (Definition.jointMeaning M a).toFun (rho,(env,p)) = (Definition.meaning M rho a).toFun (env,p) := by
    match a with
    | .recur args => rw [Definition.jointMeaning, Definition.meaning]; rfl
    | .fixed a =>
      rw [Definition.jointMeaning, Definition.meaning]
      exact Template.jointAgreement M a rho env
    | .tensor a b | .conj a b | .plus a b =>
      rw [Definition.jointMeaning, Definition.meaning]
      simp only [Map.compose, Map.pair]
      exact congrArg _ (Prod.ext (Definition.jointAgreement M a rho env p) (Definition.jointAgreement M b rho env p))
    | .lolli a b =>
      rw [Definition.jointMeaning, Definition.meaning]
      simp only [Map.compose, Map.pair]
      exact congrArg _ (Prod.ext (Template.jointAgreement M a rho env) (Definition.jointAgreement M b rho env p))
    | .bang a =>
      rw [Definition.jointMeaning, Definition.meaning]
      simp only [Map.compose]
      exact congrArg _ (Definition.jointAgreement M a rho env p)
    | .all s a | .ex s a | .nabla s allowed a =>
      rw [Definition.jointMeaning, Definition.meaning]
      simp only [Map.compose]
      apply congrArg
      apply Map.ext
      funext x
      exact Definition.jointAgreement M a rho _ p
end

theorem Definition.jointOperatorAgreement (M : Scoped.SupportedModel S N) {K} (a : Definition S N P K K)
    (rho : Valuation M P) : (a.jointOperator M).toFun rho = a.operator M rho := by
  rw [jointOperator, operator]
  apply Map.ext
  funext p
  apply Map.ext
  funext env
  exact a.jointAgreement M rho env p

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
